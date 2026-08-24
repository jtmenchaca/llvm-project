//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "IsoDatetimeOutput.h"
#include "DeclNames.h"
#include "RefinedWindows.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/TemplateBase.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// zod's own default ISO date/time grammars, transcribed verbatim from
/// the same vendored core/regexes.ts lines iso_datetime_window.go's own
/// isoDateSource/isoTimeSource cite (dateSource line 96, timeSource line
/// 108) — read once more here rather than imported, the same
/// duplicate-the-small-helper posture StringMethodWindows.cpp already
/// states for its own copy of literalInitializer.
const char *const IsoDateSource =
    R"((?:(?:\d\d[2468][048]|\d\d[13579][26]|\d\d0[48]|[02468][048]00|)"
    R"([13579][26]00)-02-29|\d{4}-(?:(?:0[13578]|1[02])-(?:0[1-9]|[12]\d|)"
    R"(3[01])|(?:0[469]|11)-(?:0[1-9]|[12]\d|30)|(?:02)-(?:0[1-9]|1\d|)"
    R"(2[0-8])))";
const char *const IsoTimeSource =
    R"((?:[01]\d|2[0-3]):[0-5]\d(?::[0-5]\d(?:\.\d+)?)?)";

/// The three [time.format.spec] conversion forms this unit reads, each
/// as EXACTLY the full contents of a std::format literal format string
/// (never embedded in surrounding text — a composed format like
/// "Date: {:%F}" is outside this unit's recognized shape, the same
/// "declines rather than approximates" posture StringSets.cpp's own
/// pattern reader takes for an unsupported regex construct).
enum class ConversionForm { F, T, FT };

std::optional<ConversionForm> recognizedFormatSpec(llvm::StringRef Fmt) {
  if (Fmt == "{:%F}")
    return ConversionForm::F;
  if (Fmt == "{:%T}")
    return ConversionForm::T;
  if (Fmt == "{:%FT%T}")
    return ConversionForm::FT;
  return std::nullopt;
}

/// The compiled pattern source (StringSets.cpp's own ECMAScript-syntax
/// input, never a wire literal -- this unit records the SOURCE text in
/// RefinedWindow's own Sort field, per this file's own header doc) and
/// the exact result length [time.format.spec]'s own fixed-width
/// conversion specifiers make singleton, for each of the three
/// recognized forms.
struct GrammarFact {
  std::string PatternSource;
  int64_t Length;
};

GrammarFact grammarFactFor(ConversionForm Form) {
  switch (Form) {
  case ConversionForm::F:
    // %F: "Equivalent to %Y-%m-%d" (time.tex:10660-10662) -- YYYY-MM-DD,
    // 10 bytes for a year inside [0000,9999] (this unit's own recognized
    // range; %Y's own left-pad-to-4-digits rule does not CAP the width
    // for a year outside that range, so 10 is a floor for years in
    // range rather than an unconditional maximum).
    return {std::string(IsoDateSource), 10};
  case ConversionForm::T:
    // %T: "Equivalent to %H:%M:%S" (time.tex:10746-10748) -- HH:MM:SS,
    // 8 bytes, restricted by this unit's own recognized-argument-type
    // gate (checkIsoDatetimeOutput below) to a SECONDS-precision
    // sys_time, excluding %S's own sub-second variable-width case
    // (time.tex:10734-10738).
    return {std::string(IsoTimeSource), 8};
  case ConversionForm::FT:
    // %FT%T: the two forms above joined by a literal 'T' -- 10 + 1 + 8
    // = 19 bytes, the same Z-less assembly iso_datetime_window.go's own
    // "datetime" pattern takes minus its trailing (?:Z) (this unit
    // reads a SECONDS value with no UTC-offset/zone specifier in the
    // recognized format string, so no Z suffix is stated).
    return {std::string(IsoDateSource) + "T" + IsoTimeSource, 19};
  }
  return {};
}

/// True when Callee names the free function `std::format`
/// ([format.functions]). isInStdNamespace() (not a hand-rolled
/// NamespaceDecl::getName() == "std" check) is required: libc++ declares
/// every std:: entity inside an INLINE namespace (`std::__1`), so
/// Callee->getDeclContext() resolves to the `__1` NamespaceDecl, not
/// `std` directly, and a plain name comparison against that DeclContext
/// silently never matches -- isInStdNamespace() walks out through
/// enclosing inline namespaces to find the spelled std.
bool namesStdFormat(const clang::FunctionDecl *Callee) {
  return Callee && simpleName(Callee) == "format" && Callee->isInStdNamespace();
}

/// Strips every wrapper node this file's own construction arguments sit
/// under, to a fixpoint -- verified against the ACTUAL AST (`pnpm
/// cpp:ast:dump ... format_iso_date`) rather than assumed. Duplicated
/// from StringSets.cpp's own peelToConstructExpr (this file does not
/// depend on that one), EXTENDED with a ConstantExpr strip that unit did
/// not need: `std::format`'s own format_string argument is
/// `ImplicitCastExpr(ConstructorConversion) -> ConstantExpr ->
/// CXXConstructExpr -> StringLiteral` (measured -- no
/// MaterializeTemporaryExpr appears here at all, since this is a
/// PRVALUE construction, not a reference-bound temporary the way
/// std::regex(pattern)'s own construction is). ConstantExpr wraps an
/// expression clang has evaluated as a constant (basic_format_string's
/// own consteval constructor forces this) and is neither a Paren, a
/// CastExpr, a MaterializeTemporaryExpr, nor a CXXBindTemporaryExpr, so
/// none of those strips reach past it on their own.
const clang::Expr *peelToLiteralOrConstruct(const clang::Expr *E) {
  while (true) {
    const clang::Expr *Peeled = E->IgnoreParenCasts();
    if (const auto *Materialized =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Peeled))
      Peeled = Materialized->getSubExpr();
    else if (const auto *Bound =
                 clang::dyn_cast<clang::CXXBindTemporaryExpr>(Peeled))
      Peeled = Bound->getSubExpr();
    else if (const auto *Constant = clang::dyn_cast<clang::ConstantExpr>(Peeled))
      Peeled = Constant->getSubExpr();
    if (Peeled == E)
      return Peeled;
    E = Peeled;
  }
}

/// The literal format string std::format's first argument spells, or
/// nothing for a non-literal (a runtime-built format string is outside
/// this unit's recognized shape).
///
/// `std::format`'s own first parameter is `format_string<Args...>`
/// ([format.functions], text.tex:5779), an ALIAS for
/// `basic_format_string<char, type_identity_t<Args>...>` (text.tex:5772-
/// 5773), constructed from the literal argument through its own
/// templated CONSTEVAL converting constructor, `template<class T>
/// consteval basic_format_string(const T& s);` (text.tex:6697,6706) --
/// so the call-site argument is never a bare StringLiteral: it is a
/// ConstantExpr wrapping a CXXConstructExpr that calls THIS constructor,
/// whose own sole argument is the real StringLiteral (measured; see
/// peelToLiteralOrConstruct's own comment for the exact chain).
std::optional<std::string> literalFormatText(const clang::Expr *Arg) {
  const clang::Expr *Peeled = peelToLiteralOrConstruct(Arg);
  if (const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Peeled))
    return Literal->getString().str();
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Peeled)) {
    if (Construct->getNumArgs() >= 1) {
      const clang::Expr *Inner = peelToLiteralOrConstruct(Construct->getArg(0));
      if (const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Inner))
        return Literal->getString().str();
    }
  }
  return std::nullopt;
}

/// True when Record sits directly inside `std::chrono` -- `time_point`
/// and `duration` both live there ([time.syn]'s own synopsis,
/// `namespace std { namespace chrono { ... class time_point; ...
/// class duration; ... } }`), NOT directly in `std` the way `ratio`
/// does (`<ratio>`'s own synopsis has no nested namespace). MEASURED,
/// not assumed: Record->isInStdNamespace() (Decl::isInStdNamespace(),
/// DeclBase.cpp:453-456) calls DeclContext::isStdNamespace()
/// (DeclBase.cpp:1374-1388), which returns true only for an INLINE
/// enclosing namespace (libc++'s ABI-versioning `std::__1`) recursed
/// through, or a namespace whose OWN parent is the translation unit
/// AND whose identifier is "std" -- `chrono` is a plain (non-inline)
/// namespace whose parent is `std` (or `std::__1`), never the
/// translation unit directly, so isStdNamespace() returns false AT
/// `chrono` itself before ever reaching `std` -- Record->isInStdNamespace()
/// is therefore FALSE for time_point/duration even though both are
/// unambiguously `std::chrono::` types, which is exactly why
/// argumentGranularity misclassified every row until this fix: its own
/// `!Record->isInStdNamespace()` guard rejected every real time_point
/// argument outright, before any Args/DurationArgs read ran. This
/// helper reads Record's own DeclContext directly instead: true when
/// that context is a NamespaceDecl named "chrono" whose OWN
/// isInStdNamespace() holds (chrono's immediate parent walking through
/// std::__1 to std) -- the one-level-outward version of the exact walk
/// isInStdNamespace() already performs for an INLINE namespace, applied
/// to chrono's own non-inline nesting instead.
bool isInStdChronoNamespace(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return false;
  const auto *NS =
      clang::dyn_cast_or_null<clang::NamespaceDecl>(Record->getDeclContext());
  return NS && NS->getName() == "chrono" && NS->isInStdNamespace();
}

/// Whether Arg's own static type is `std::chrono::sys_days`
/// (`time_point<system_clock, days>`) or a `sys_time<Duration>` whose
/// Duration is exactly `std::chrono::seconds` -- read off the
/// CANONICAL RecordType's own template arguments (sys_time/sys_days are
/// alias templates, Time_point.hpp's own `template<class Duration> using
/// sys_time = time_point<system_clock, Duration>`; the canonical type
/// resolves straight through the alias to the underlying
/// ClassTemplateSpecializationDecl, the same resolution
/// asClassTemplateSpecialization takes in DeclaredRefinement.cpp for a
/// different template family), never the as-written spelling.
enum class ArgumentGranularity { Days, Seconds, Other };

ArgumentGranularity argumentGranularity(clang::QualType ArgType) {
  clang::QualType Canonical = ArgType.getCanonicalType();
  const auto *Record = Canonical->getAsCXXRecordDecl();
  if (!Record)
    return ArgumentGranularity::Other;
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization || Record->getName() != "time_point" ||
      !isInStdChronoNamespace(Record))
    return ArgumentGranularity::Other;
  const clang::TemplateArgumentList &Args = Specialization->getTemplateArgs();
  if (Args.size() != 2 || Args[1].getKind() != clang::TemplateArgument::Type)
    return ArgumentGranularity::Other;
  const clang::CXXRecordDecl *DurationRecord =
      Args[1].getAsType().getCanonicalType()->getAsCXXRecordDecl();
  if (!DurationRecord || !isInStdChronoNamespace(DurationRecord) ||
      DurationRecord->getName() != "duration")
    return ArgumentGranularity::Other;
  const auto *DurationSpecialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(DurationRecord);
  if (!DurationSpecialization)
    return ArgumentGranularity::Other;
  const clang::TemplateArgumentList &DurationArgs =
      DurationSpecialization->getTemplateArgs();
  // duration<Rep, Period> -- days is duration<see below, ratio<86400>>,
  // seconds is duration<see below, ratio<1>> ([time.syn]'s own synopsis
  // aliases); reading the Period's own ratio num/den directly (rather
  // than the alias NAME, which the canonical type does not keep) is
  // this unit's own recognizer, distinguishing exactly the two
  // granularities it reads.
  if (DurationArgs.size() != 2 ||
      DurationArgs[1].getKind() != clang::TemplateArgument::Type)
    return ArgumentGranularity::Other;
  const clang::CXXRecordDecl *PeriodRecord =
      DurationArgs[1].getAsType().getCanonicalType()->getAsCXXRecordDecl();
  if (!PeriodRecord)
    return ArgumentGranularity::Other;
  const auto *PeriodSpecialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(PeriodRecord);
  if (!PeriodSpecialization || PeriodRecord->getName() != "ratio")
    return ArgumentGranularity::Other;
  const clang::TemplateArgumentList &RatioArgs =
      PeriodSpecialization->getTemplateArgs();
  if (RatioArgs.size() < 1 ||
      RatioArgs[0].getKind() != clang::TemplateArgument::Integral)
    return ArgumentGranularity::Other;
  int64_t Num = RatioArgs[0].getAsIntegral().getExtValue();
  int64_t Den = 1;
  if (RatioArgs.size() >= 2 &&
      RatioArgs[1].getKind() == clang::TemplateArgument::Integral)
    Den = RatioArgs[1].getAsIntegral().getExtValue();
  if (Num == 86400 && Den == 1)
    return ArgumentGranularity::Days; // days: ratio<86400>
  if (Num == 1 && Den == 1)
    return ArgumentGranularity::Seconds; // seconds: ratio<1>
  return ArgumentGranularity::Other;
}

struct FormatCallFound {
  const clang::CallExpr *Call;
  std::string FormatText;
  clang::QualType ArgumentType;
};

class FormatCallCollector
    : public clang::RecursiveASTVisitor<FormatCallCollector> {
public:
  bool VisitCallExpr(clang::CallExpr *Call) {
    const auto *Callee =
        clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
    if (!namesStdFormat(Callee) || Call->getNumArgs() < 2)
      return true;
    std::optional<std::string> Fmt = literalFormatText(Call->getArg(0));
    if (!Fmt)
      return true;
    Found.push_back({Call, *Fmt, Call->getArg(1)->getType()});
    return true;
  }

  std::vector<FormatCallFound> Found;
};

} // namespace

void checkIsoDatetimeOutput(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  FormatCallCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const FormatCallFound &Found : Collector.Found) {
    clang::SourceLocation Loc = Found.Call->getBeginLoc();

    std::optional<ConversionForm> Form = recognizedFormatSpec(Found.FormatText);
    if (!Form) {
      Report(Loc, "undetermined: iso-format-spec-not-modeled (the format "
                   "string is not exactly one of \"{:%F}\", \"{:%T}\", "
                   "\"{:%FT%T}\")");
      continue;
    }

    ArgumentGranularity Granularity = argumentGranularity(Found.ArgumentType);
    bool ArgumentFits =
        (*Form == ConversionForm::F && Granularity == ArgumentGranularity::Days) ||
        ((*Form == ConversionForm::T || *Form == ConversionForm::FT) &&
         Granularity == ArgumentGranularity::Seconds);
    if (!ArgumentFits) {
      Report(Loc, "undetermined: iso-format-argument-type-not-modeled (the "
                   "chrono argument's own duration granularity is not the "
                   "one this format specifier requires -- sys_days for "
                   "%F, a seconds-precision sys_time for %T/%FT%T)");
      continue;
    }

    // determined: the compiled grammar's exact length, plus the pattern
    // source itself carried in the Sort field for a downstream sink to
    // compile and ask seq-subset against (see this unit's own header
    // doc for why no set-wire sink is written here).
    GrammarFact Fact = grammarFactFor(*Form);
    recordRefinedWindow(Found.Call->getSourceRange(),
                        SignedWindow{Fact.Length, Fact.Length},
                        Fact.PatternSource);
  }
}

} // namespace clang::tidy::refined
