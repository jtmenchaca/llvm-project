#include "IsoDatetimeOutput.h"
#include "DeclNames.h"
#include "DerivationTrace.h"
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

/// The four [time.format.spec] conversion forms this unit reads, each
/// as EXACTLY the full contents of a std::format literal format string
/// (never embedded in surrounding text — a composed format like
/// "Date: {:%F}" is outside this unit's recognized shape, the same
/// "declines rather than approximates" posture StringSets.cpp's own
/// pattern reader takes for an unsupported regex construct). FTZ is
/// %FT%T followed by a LITERAL 'Z' character (never the %Z conversion
/// specifier, which formats a zone ABBREVIATION and is not what this
/// form spells) — every character in a chrono-format-spec outside a
/// %-escape passes through to the result unchanged (time.tex:10574-
/// 10593's own "does not contain time zone ... information" / "%Z ...
/// will format this information" pairing states %Z's role explicitly,
/// and is not the trailing 'Z' this form reads), so a trailing literal
/// 'Z' is the well-known ISO-8601 "Zulu" UTC-designator suffix on a
/// seconds-precision instant with no zone information to format at
/// all — fully decidable the same way %F/%T/%FT%T already are.
enum class ConversionForm { F, T, FT, FTZ };

std::optional<ConversionForm> recognizedFormatSpec(llvm::StringRef Fmt) {
  if (Fmt == "{:%F}")
    return ConversionForm::F;
  if (Fmt == "{:%T}")
    return ConversionForm::T;
  if (Fmt == "{:%FT%T}")
    return ConversionForm::FT;
  if (Fmt == "{:%FT%TZ}")
    return ConversionForm::FTZ;
  return std::nullopt;
}

/// The compiled pattern source (StringSets.cpp's own ECMAScript-syntax
/// input, never a wire literal -- this unit records the SOURCE text in
/// RefinedWindow's own Sort field, per this file's own header doc) and
/// the exact result length [time.format.spec]'s own fixed-width
/// conversion specifiers make singleton, for each of the four
/// recognized forms.
struct GrammarFact {
  std::string PatternSource;
  int64_t Length;
};

/// The bytes %S adds beyond its own two seconds digits for an argument
/// whose Period is sub-second: a localized decimal point plus exactly
/// FractionalWidth digits ([time.format.spec] %S, time.tex:10731-10738).
/// Zero for a seconds- or days-precision argument, which emits no
/// fraction at all.
///
/// The decimal point counts as ONE byte. The clause localizes the
/// character but not its count, and every position this unit reads runs
/// under std::format's own default (non-L) formatting, whose locale is
/// the classic one — a single '.'.
int64_t fractionBytes(int64_t FractionalWidth) {
  return FractionalWidth > 0 ? FractionalWidth + 1 : 0;
}

GrammarFact grammarFactFor(ConversionForm Form, int64_t FractionalWidth) {
  const int64_t Fraction = fractionBytes(FractionalWidth);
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
    // 8 bytes, plus %S's own decimal fraction when the argument's
    // Period is sub-second (time.tex:10734-10738), whose digit count
    // that Period alone determines. IsoTimeSource's own trailing
    // `(?:\.\d+)?` already admits the fraction, so only the exact
    // length moves.
    return {std::string(IsoTimeSource), 8 + Fraction};
  case ConversionForm::FT:
    // %FT%T: the two forms above joined by a literal 'T' -- 10 + 1 + 8
    // = 19 bytes plus %S's own fraction, the same Z-less assembly
    // iso_datetime_window.go's own "datetime" pattern takes minus its
    // trailing (?:Z) (the recognized format string carries no
    // UTC-offset/zone specifier, so no Z suffix is stated).
    return {std::string(IsoDateSource) + "T" + IsoTimeSource, 19 + Fraction};
  case ConversionForm::FTZ:
    // %FT%TZ: FT's own bytes plus the trailing LITERAL 'Z' -- 20 for a
    // seconds-precision argument, plus %S's own fraction otherwise; the
    // same "datetime" pattern iso_datetime_window.go compiles WITH its
    // trailing (?:Z) kept (this form states the Zulu/UTC designator
    // explicitly in the format string itself, unlike FT above).
    return {std::string(IsoDateSource) + "T" + IsoTimeSource + "Z",
            20 + Fraction};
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
/// (`time_point<system_clock, days>`), a `sys_time<Duration>` whose
/// Duration is exactly `std::chrono::seconds`, or `std::chrono::
/// year_month_day` itself -- read off the CANONICAL RecordType's own
/// template arguments for the two time_point cases (sys_time/sys_days
/// are alias templates, Time_point.hpp's own `template<class Duration>
/// using sys_time = time_point<system_clock, Duration>`; the canonical
/// type resolves straight through the alias to the underlying
/// ClassTemplateSpecializationDecl, the same resolution
/// asClassTemplateSpecialization takes in DeclaredRefinement.cpp for a
/// different template family), never the as-written spelling.
/// year_month_day is not a template specialization at all -- a plain
/// CXXRecordDecl in std::chrono -- so it is read by name directly,
/// BEFORE the time_point specialization gate below (a
/// ClassTemplateSpecializationDecl dyn_cast on it would simply fail
/// and fall through, but checking the plain-class shape first keeps
/// the two recognized shapes from interleaving).
/// A SUB-SECOND granularity carries the number of fractional digits
/// [time.format.spec]'s own %S emits for it, so a millisecond or
/// microsecond instant is a determined string rather than a decline.
///
/// %S (time.tex:10731-10738): "If the precision of the input cannot be
/// exactly represented with seconds, then the format is a decimal
/// floating-point number with a fixed format and a precision matching
/// that of the precision of the input (or to a microseconds precision
/// if the conversion to floating-point decimal seconds cannot be made
/// within 18 fractional digits)." That precision is `hh_mm_ss`'s own
/// `fractional_width` (time.tex:8471-8475): "the smallest possible
/// integer in the range [0, 18] such that precision will exactly
/// represent all values of Duration. If no such value of
/// fractional_width exists, then fractional_width is 6."
///
/// Both clauses make the digit count a function of the PERIOD alone,
/// which the argument's own type states exactly — so the output's width
/// is fully determined even though it is not eight characters.
enum class ArgumentGranularity { Days, Seconds, Subsecond, CalendarDate, Other };

/// The fractional digits %S emits for a Period of Num/Den, per the two
/// clauses quoted above, or std::nullopt when the Period is not
/// sub-second at all.
///
/// Computed the way the clause states it rather than from a table of
/// the named aliases: for each width w in [0, 18], the decimal
/// 10^-w exactly represents every value of the duration exactly when
/// Num * 10^w is divisible by Den (one tick, Num/Den seconds, lands on
/// a whole multiple of 10^-w). The first such w is fractional_width;
/// none in range gives 6. Milliseconds reach w = 3, microseconds 6,
/// nanoseconds 9, and ratio<1,3> finds no w and takes the clause's own
/// fallback of 6 — the table at time.tex:8496-8509 exactly.
std::optional<int64_t> fractionalWidthFor(int64_t Num, int64_t Den) {
  if (Num <= 0 || Den <= 0)
    return std::nullopt;
  // A Period of one second or coarser has no fraction to emit.
  if (Num >= Den)
    return std::nullopt;
  __int128 Power = 1;
  for (int64_t Width = 0; Width <= 18; ++Width) {
    if ((static_cast<__int128>(Num) * Power) % Den == 0)
      return Width;
    Power *= 10;
  }
  return 6;
}

/// The granularity an argument's own type states, with the fractional
/// digit count %S emits for it. FractionalWidth is meaningful only for
/// Subsecond and is zero for every other granularity.
struct ArgumentShape {
  ArgumentGranularity Granularity;
  int64_t FractionalWidth;
};

ArgumentShape argumentGranularity(clang::QualType ArgType) {
  const ArgumentShape Unmodeled{ArgumentGranularity::Other, 0};
  clang::QualType Canonical = ArgType.getCanonicalType();
  const auto *Record = Canonical->getAsCXXRecordDecl();
  if (!Record)
    return Unmodeled;
  // `std::chrono::year_month_day` passed to `%F`: [time.cal.ymd]'s own
  // operator<< (time.tex:6758-6774) states its \effects AS
  // `format("{:%F}", ymd)` directly -- the standard's own canonical
  // %F/year_month_day pairing, read here by record name since
  // year_month_day carries no template arguments to classify by.
  if (!clang::isa<clang::ClassTemplateSpecializationDecl>(Record) &&
      Record->getName() == "year_month_day" && isInStdChronoNamespace(Record))
    return {ArgumentGranularity::CalendarDate, 0};
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization || Record->getName() != "time_point" ||
      !isInStdChronoNamespace(Record))
    return Unmodeled;
  const clang::TemplateArgumentList &Args = Specialization->getTemplateArgs();
  if (Args.size() != 2 || Args[1].getKind() != clang::TemplateArgument::Type)
    return Unmodeled;
  const clang::CXXRecordDecl *DurationRecord =
      Args[1].getAsType().getCanonicalType()->getAsCXXRecordDecl();
  if (!DurationRecord || !isInStdChronoNamespace(DurationRecord) ||
      DurationRecord->getName() != "duration")
    return Unmodeled;
  const auto *DurationSpecialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(DurationRecord);
  if (!DurationSpecialization)
    return Unmodeled;
  const clang::TemplateArgumentList &DurationArgs =
      DurationSpecialization->getTemplateArgs();
  // duration<Rep, Period> -- days is duration<see below, ratio<86400>>,
  // seconds is duration<see below, ratio<1>> ([time.syn]'s own synopsis
  // aliases); reading the Period's own ratio num/den directly (rather
  // than the alias NAME, which the canonical type does not keep) is
  // this unit's own recognizer, distinguishing the granularities it
  // reads.
  if (DurationArgs.size() != 2 ||
      DurationArgs[1].getKind() != clang::TemplateArgument::Type)
    return Unmodeled;
  const clang::CXXRecordDecl *PeriodRecord =
      DurationArgs[1].getAsType().getCanonicalType()->getAsCXXRecordDecl();
  if (!PeriodRecord)
    return Unmodeled;
  const auto *PeriodSpecialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(PeriodRecord);
  if (!PeriodSpecialization || PeriodRecord->getName() != "ratio")
    return Unmodeled;
  const clang::TemplateArgumentList &RatioArgs =
      PeriodSpecialization->getTemplateArgs();
  if (RatioArgs.size() < 1 ||
      RatioArgs[0].getKind() != clang::TemplateArgument::Integral)
    return Unmodeled;
  int64_t Num = RatioArgs[0].getAsIntegral().getExtValue();
  int64_t Den = 1;
  if (RatioArgs.size() >= 2 &&
      RatioArgs[1].getKind() == clang::TemplateArgument::Integral)
    Den = RatioArgs[1].getAsIntegral().getExtValue();
  if (Num == 86400 && Den == 1)
    return {ArgumentGranularity::Days, 0}; // days: ratio<86400>
  if (Num == 1 && Den == 1)
    return {ArgumentGranularity::Seconds, 0}; // seconds: ratio<1>
  // A SUB-SECOND Period. %S emits a decimal fraction whose digit count
  // the Period alone determines (the two clauses fractionalWidthFor's
  // own doc quotes), so the output is a determined string of a known
  // width rather than a shape this unit cannot state.
  if (std::optional<int64_t> Width = fractionalWidthFor(Num, Den))
    return {ArgumentGranularity::Subsecond, *Width};
  return Unmodeled;
}

/// True when ArgType's own canonical record sits directly inside
/// std::chrono -- this unit's own SCOPE gate, distinct from
/// argumentGranularity's own FORM-fitting question (a chrono type this
/// unit does not model any form for, e.g. a bare `duration` passed to a
/// non-chrono std::format call, is still IN SCOPE and correctly reaches
/// iso-format-argument-type-not-modeled; a std::string/int/etc. is OUT
/// OF SCOPE entirely and must not be reported on at all -- this helper
/// answers exactly that boundary). Reuses isInStdChronoNamespace's own
/// DeclContext walk (the same "chrono is a plain namespace whose own
/// isInStdNamespace() is false at chrono itself" fact that function's
/// own doc comment already measures), applied to whatever record
/// ArgType's canonical type resolves to -- a plain class (year_month_day)
/// or a ClassTemplateSpecializationDecl (time_point, duration) both
/// have a CXXRecordDecl either way, so no specialization-vs-plain-class
/// branch is needed here the way argumentGranularity's own two-shape
/// read requires.
bool isChronoTypedArgument(clang::QualType ArgType) {
  const clang::CXXRecordDecl *Record =
      ArgType.getCanonicalType()->getAsCXXRecordDecl();
  return isInStdChronoNamespace(Record);
}

/// True when Fmt contains at least one `%` -- a chrono-format-spec's
/// own conversion-spec grammar ([time.format.spec], time.tex:10493-
/// 10507: `conversion-spec ::= '%' [modifier] type`) is the ONLY way a
/// chrono value's own fields reach the output; a format string with no
/// `%` at all (`"{:0>4}"`'s own fill-and-align spec, `"{}-{}"`'s bare
/// replacement fields -- [format.string.std]'s OWN grammar, not
/// [time.format.spec]'s) can never be one of this unit's four
/// recognized forms and is a plain std::format call this unit has
/// nothing to say about, not a decline.
bool containsConversionSpecifier(llvm::StringRef Fmt) {
  return Fmt.contains('%');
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
    // The scope gate: a std::format call with no %-conversion specifier
    // at all, OR whose value argument is not a std::chrono type, is not
    // this unit's concern -- plain string/numeric formatting reports
    // nothing here (StringSets.cpp's own Pattern/Size sink is the one
    // that judges those rows, through DeclaredJudgment, and already
    // runs independently of this unit). Skipping here is scope
    // silence, never a hidden undetermined: the call is simply never
    // recognized as std::format-for-chrono in the first place.
    if (!containsConversionSpecifier(*Fmt) ||
        !isChronoTypedArgument(Call->getArg(1)->getType()))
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

  clang::ASTContext &Context = Function->getASTContext();
  FormatCallCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const FormatCallFound &Found : Collector.Found) {
    clang::SourceLocation Loc = Found.Call->getBeginLoc();

    // The DISPATCH seam for one recognized std::format-for-chrono call.
    // Both refusals below record into this span rather than printing a
    // sentence no trace can localize: without it these positions carried
    // no declined span at all and named no blocking construct.
    SpanScope Span("iso-datetime-output", Found.Call);

    std::optional<ConversionForm> Form = recognizedFormatSpec(Found.FormatText);
    if (!Form) {
      Report(Loc, "undetermined: " +
                      declineSpan(Context,
                                  "iso-format-spec-not-modeled", Found.Call,
                                  Found.Call->getArg(0),
                                  "a format string that is not exactly one of "
                                  "\"{:%F}\", \"{:%T}\", \"{:%FT%T}\", "
                                  "\"{:%FT%TZ}\""));
      continue;
    }

    ArgumentShape Shape = argumentGranularity(Found.ArgumentType);
    ArgumentGranularity Granularity = Shape.Granularity;
    // %T/%FT%T/%FT%TZ's own "time of day" reading (time.tex:10598-10601:
    // "if a flag refers to a 'time of day' ... then a specialization of
    // duration is interpreted as the time of day elapsed since
    // midnight") is defined for EVERY precision, not just seconds -- a
    // sys_days argument's own time-of-day is always exactly midnight
    // ("00:00:00"), which IsoTimeSource's own grammar already matches,
    // so Days satisfies %T-family forms the same way Seconds does; only
    // %F itself is restricted to the two calendar-shaped granularities
    // (sys_days, year_month_day) that carry no time-of-day component at
    // all to mis-state.
    //
    // A SUB-SECOND argument satisfies the %T family too: %S states its
    // own decimal-fraction output for exactly that case
    // (time.tex:10734-10738) and the digit count follows from the
    // Period alone, so the result is a determined string of a known
    // width. %F itself stays restricted to the two calendar-shaped
    // granularities, which carry no time-of-day component to mis-state.
    bool ArgumentFits =
        (*Form == ConversionForm::F &&
         (Granularity == ArgumentGranularity::Days ||
          Granularity == ArgumentGranularity::CalendarDate)) ||
        ((*Form == ConversionForm::T || *Form == ConversionForm::FT ||
          *Form == ConversionForm::FTZ) &&
         (Granularity == ArgumentGranularity::Seconds ||
          Granularity == ArgumentGranularity::Days ||
          Granularity == ArgumentGranularity::Subsecond));
    if (!ArgumentFits) {
      Report(Loc, "undetermined: " +
                      declineSpan(Context,
                                  "iso-format-argument-type-not-modeled",
                                  Found.Call, Found.Call->getArg(1),
                                  "a chrono argument whose own duration "
                                  "granularity is not the one this format "
                                  "specifier requires -- sys_days or "
                                  "year_month_day for %F, and sys_days or a "
                                  "sys_time of seconds or finer for "
                                  "%T/%FT%T/%FT%TZ"));
      continue;
    }

    // determined: the compiled grammar's exact length, plus the pattern
    // source itself carried in the Sort field for a downstream sink to
    // compile and ask seq-subset against (see this unit's own header
    // doc for why no set-wire sink is written here).
    GrammarFact Fact = grammarFactFor(*Form, Shape.FractionalWidth);
    recordRefinedWindow(Found.Call->getSourceRange(),
                        SignedWindow{Fact.Length, Fact.Length},
                        Fact.PatternSource);
  }
}

} // namespace clang::tidy::refined
