#include "ChronoCalendar/Parse.h"
#include "ChronoCalendar/Peel.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace chrono_calendar {

namespace {

/// One field a parse walk reads off the literal source string —
/// which chrono field it feeds (Year/Month/Day/Hour/Minute/Second)
/// and the exact decimal-digit window [time.parse.spec] states for
/// its flag: `%Y` up to 4 digits ([time.parse.spec]p"%Y": "If N is
/// not specified, the default is 4"), `%m`/`%d`/`%H`/`%M`/`%S` up to
/// 2 digits each (their own [time.parse.spec] rows: "If N is not
/// specified, the default is 2"). "Leading zeroes are permitted but
/// not required" (stated identically on every one of these rows) is
/// exactly decimal-integer parsing with no fixed width requirement —
/// this walk reads the SHORTEST valid decimal run up to the stated
/// maximum width, then the next literal character in the format
/// (a `-`, `:`, or the string's end) decides where the number ends,
/// the same greedy-then-delimited reading std::from_chars-style
/// decimal scanning takes.
enum class ParseField { Year, Month, Day, Hour, Minute, Second };

struct ParseFlagSpec {
  char Flag;
  ParseField Field;
  int MaxDigits;
};

/// The ISO-subset flags this unit transcribes: %Y, %m, %d (the
/// %F/%Y-%m-%d date fields) and %H, %M, %S (the %T/%H:%M:%S time
/// fields, read but not yet fed into a time-of-day construct this
/// unit's rest has no representation for — see checkChronoCalendars'
/// own date.5/date.6 loop for what is actually validated once
/// scanning succeeds).
const ParseFlagSpec IsoSubsetFlags[] = {
    {'Y', ParseField::Year, 4},   {'m', ParseField::Month, 2},
    {'d', ParseField::Day, 2},    {'H', ParseField::Hour, 2},
    {'M', ParseField::Minute, 2}, {'S', ParseField::Second, 2},
};

/// Reads up to MaxDigits decimal digits from Source starting at Pos,
/// requiring at least one — [time.parse.spec]'s own "leading zeroes
/// are permitted but not required" wording for every field this table
/// covers, read as "as many digits as are there, capped at the stated
/// maximum." Advances Pos past what it consumed. Returns nullopt (Pos
/// unchanged) if Source[Pos] is not a digit at all.
std::optional<int64_t> scanDecimalField(llvm::StringRef Source, size_t &Pos,
                                        int MaxDigits) {
  size_t Start = Pos;
  while (Pos < Source.size() && Pos - Start < static_cast<size_t>(MaxDigits) &&
         llvm::isDigit(Source[Pos]))
    ++Pos;
  if (Pos == Start)
    return std::nullopt;
  int64_t Value = 0;
  for (size_t I = Start; I < Pos; ++I)
    Value = Value * 10 + (Source[I] - '0');
  return Value;
}

/// Peels E down to the StringLiteral it names, through a `std::string`
/// converting-construction layer when present — measured shape for
/// `std::istringstream in{"2023-06-15"}`'s own first constructor
/// argument: `MaterializeTemporaryExpr('std::string' xvalue) ->
/// CXXBindTemporaryExpr -> CXXConstructExpr('std::string', 'void
/// (const char*)') -> ImplicitCastExpr<ArrayToPointerDecay> ->
/// StringLiteral` (dumped via `pnpm cpp:ast:dump ...
/// parse_valid_iso_date_string`). peelToRealExpr strips the
/// MaterializeTemporaryExpr/CXXBindTemporaryExpr layer; the remaining
/// CXXConstructExpr is the std::string conversion itself — recursing
/// into that ONE argument here reaches the StringLiteral the same way.
std::optional<std::string> stringLiteralThroughConversion(const clang::Expr *E) {
  E = peelToRealExpr(E);
  if (const auto *Lit = clang::dyn_cast<clang::StringLiteral>(E))
    return Lit->getString().str();
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E)) {
    if (Construct->getNumArgs() >= 1)
      return stringLiteralThroughConversion(Construct->getArg(0));
  }
  return std::nullopt;
}

} // namespace

std::string expandIsoAliasFlags(llvm::StringRef Fmt) {
  std::string Out;
  for (size_t I = 0; I < Fmt.size(); ++I) {
    if (Fmt[I] == '%' && I + 1 < Fmt.size() && Fmt[I + 1] == 'F') {
      Out += "%Y-%m-%d";
      ++I;
    } else if (Fmt[I] == '%' && I + 1 < Fmt.size() && Fmt[I + 1] == 'T') {
      Out += "%H:%M:%S";
      ++I;
    } else {
      Out += Fmt[I];
    }
  }
  return Out;
}

ParseResult scanIsoSubsetFormat(llvm::StringRef Format, llvm::StringRef Source) {
  ParseResult Result;
  size_t FormatPos = 0, SourcePos = 0;
  while (FormatPos < Format.size()) {
    if (Format[FormatPos] != '%') {
      if (SourcePos >= Source.size() ||
          Source[SourcePos] != Format[FormatPos])
        return {ParseOutcome::FormatMismatch};
      ++FormatPos;
      ++SourcePos;
      continue;
    }
    if (FormatPos + 1 >= Format.size())
      return {ParseOutcome::FormatMismatch};
    char FlagChar = Format[FormatPos + 1];
    const ParseFlagSpec *Spec = nullptr;
    for (const ParseFlagSpec &Candidate : IsoSubsetFlags) {
      if (Candidate.Flag == FlagChar) {
        Spec = &Candidate;
        break;
      }
    }
    if (!Spec) {
      ParseResult Unsupported;
      Unsupported.Outcome = ParseOutcome::UnsupportedFlag;
      Unsupported.UnsupportedFlagChar = FlagChar;
      return Unsupported;
    }
    std::optional<int64_t> Value =
        scanDecimalField(Source, SourcePos, Spec->MaxDigits);
    if (!Value)
      return {ParseOutcome::FormatMismatch};
    switch (Spec->Field) {
    case ParseField::Year:
      Result.HasYear = true;
      Result.Year = *Value;
      break;
    case ParseField::Month:
      Result.HasMonth = true;
      Result.Month = *Value;
      break;
    case ParseField::Day:
      Result.HasDay = true;
      Result.Day = *Value;
      break;
    // Hour/Minute/Second are read (consumed from Source per their own
    // [time.parse.spec] rows) but not fed anywhere further: this
    // unit's LiteralYmd shape has no time-of-day fields to validate
    // them against — a %T/%H:%M:%S-only format still fully determines
    // that the literal SOURCE matches the literal FORMAT (or does
    // not), which is what FormatMismatch/Ok already state, without
    // this unit separately claiming an hh_mm_ss verdict it has no
    // representation for.
    case ParseField::Hour:
    case ParseField::Minute:
    case ParseField::Second:
      break;
    }
    FormatPos += 2;
  }
  if (SourcePos != Source.size())
    return {ParseOutcome::FormatMismatch};
  Result.Outcome = ParseOutcome::Ok;
  return Result;
}

std::optional<std::string> literalFormatString(const clang::Expr *E) {
  return stringLiteralThroughConversion(E);
}

std::optional<std::string> literalStreamSource(const clang::Expr *StreamExpr) {
  const clang::Expr *Peeled = peelToRealExpr(StreamExpr);
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled);
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || !Var->getInit())
    return std::nullopt;

  const clang::Expr *Init = peelToRealExpr(Var->getInit());
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
  if (!Construct || Construct->getNumArgs() < 1)
    return std::nullopt;
  if (!isStdIstringstreamRecord(Construct->getConstructor()->getParent()))
    return std::nullopt;
  return stringLiteralThroughConversion(Construct->getArg(0));
}

} // namespace chrono_calendar
} // namespace clang::tidy::refined
