//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "ChronoCalendar.h"
#include "DeclNames.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/IgnoreExpr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/Casting.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Peels E down past parens AND every "invisible" wrapper node a
/// class-typed sub-expression can carry — ImplicitCastExpr,
/// ExprWithCleanups (a FullExpr, [class.temporary]'s own destructor
/// bookkeeping around a full-expression), MaterializeTemporaryExpr
/// (the temporary materialization a class-typed prvalue gets before
/// binding), and CXXBindTemporaryExpr. `ymd + months{1}` in the
/// fixture's own spelling puts an ExprWithCleanups/
/// MaterializeTemporaryExpr around the `months{1}` temporary itself,
/// AND `months`'s own constructor takes `const int&` (measured:
/// `CXXTemporaryObjectExpr 'void (const int &)'`), which wraps its OWN
/// literal argument in a second MaterializeTemporaryExpr — neither
/// layer is stripped by IgnoreParenImpCasts (used elsewhere in this
/// file only for a plain-cast scalar with no reference-binding
/// wrapper, e.g. an already-unwrapped literal). Every recognizer below
/// that receives a RAW sub-expression (an operator's own argument, a
/// constructor's own argument, a visitor's LHS/RHS) peels through this
/// helper first, all the way down to integerLiteralOrNegated's own
/// leaf read.
const clang::Expr *peelToRealExpr(const clang::Expr *E) {
  return clang::IgnoreExprNodes(const_cast<clang::Expr *>(E),
                                clang::IgnoreParensSingleStep,
                                clang::IgnoreImplicitSingleStep);
}

/// True when Record names ClassName inside namespace std::chrono —
/// the same two-level DeclContext walk ChronoInstant.cpp's
/// isStdChronoStaticCall takes for a method's enclosing class, applied
/// here directly to a constructed type.
bool isStdChronoRecord(const clang::CXXRecordDecl *Record,
                        llvm::StringRef ClassName) {
  if (!Record || Record->getName() != ClassName)
    return false;
  const auto *ChronoNs =
      clang::dyn_cast<clang::NamespaceDecl>(Record->getDeclContext());
  if (!ChronoNs || ChronoNs->getName() != "chrono")
    return false;
  const auto *StdNs =
      clang::dyn_cast<clang::NamespaceDecl>(ChronoNs->getDeclContext());
  return StdNs && StdNs->isStdNamespace();
}

/// True when Record is `std::basic_istringstream<char, ...>` —
/// `std::istringstream`'s own underlying template name — the receiver
/// type literalStreamSource reads a compile-time source string off.
/// Lives directly in namespace std (one level, unlike the chrono
/// types above), the same shallow check StringIndexBounds.cpp's
/// isInStdNamespace() takes for basic_string.
bool isStdIstringstreamRecord(const clang::CXXRecordDecl *Record) {
  return Record && Record->getName() == "basic_istringstream" &&
         Record->isInStdNamespace();
}

/// Peels E down to the integer literal it names, or the negation of
/// one (`-N`, a UnaryOperator(UO_Minus) wrapping an IntegerLiteral) —
/// the one literal-value shape every chrono field/duration
/// single-argument constructor's own argument takes. Shared by
/// chronoFieldLiteral (a chrono field constructor's argument),
/// recognizeDurationLiteral (a duration constructor's argument), and
/// the bare-int overloads of the conventional `operator/` chain
/// ([time.cal.operators]p"operator/(const year&, int)" and its
/// siblings, which accept a plain `int` in place of a `month`/`day`
/// object).
std::optional<int64_t> integerLiteralOrNegated(const clang::Expr *E) {
  // `months{1}`'s own constructor takes `const int&`
  // (measured: `CXXTemporaryObjectExpr 'void (const int &)'`), so its
  // one argument is ITSELF wrapped in a MaterializeTemporaryExpr
  // around the IntegerLiteral — peelToRealExpr, not the narrower
  // IgnoreParenImpCasts, for the same reason every other entry point
  // in this file needed it.
  E = peelToRealExpr(E);
  if (const auto *Lit = clang::dyn_cast<clang::IntegerLiteral>(E))
    return static_cast<int64_t>(Lit->getValue().getSExtValue());
  if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(E)) {
    if (Unary->getOpcode() == clang::UO_Minus) {
      if (const auto *Lit = clang::dyn_cast<clang::IntegerLiteral>(
              peelToRealExpr(Unary->getSubExpr())))
        return -static_cast<int64_t>(Lit->getValue().getSExtValue());
    }
  }
  return std::nullopt;
}

/// Peels E down to the integer literal a single-argument chrono
/// calendar-field constructor (`year{Y}`, `month{M}`, `day{D}`) wraps,
/// or nothing — the field constructors are all `explicit
/// TYPE(unsigned/int) noexcept` per [time.cal.day.members]/
/// [time.cal.month]/[time.cal.year.members], so each lowers to a
/// CXXConstructExpr (or, in a braced-init context, a
/// CXXTemporaryObjectExpr, which IS a CXXConstructExpr) with exactly
/// one argument, read via integerLiteralOrNegated. ALSO recognizes a
/// reference to one of [time.syn]'s own predefined month/weekday
/// constants (`June`, `February`, ...: "inline constexpr month
/// January{1};" through "...December{12};") — a DeclRefExpr to a
/// VarDecl whose OWN initializer is exactly the same
/// `month{N}`/`weekday{N}` construction this function already reads,
/// so `year{Y}/June/day{D}` (the conventional operator/ syntax's
/// month-name spelling) resolves to the identical literal value
/// `year{Y}/month{6}/day{D}` would, one peel-through further.
std::optional<int64_t> chronoFieldLiteral(const clang::Expr *E,
                                           llvm::StringRef FieldClassName) {
  // A field construction (`year{Y}`, `month{M}`, `day{D}`) is a
  // class-typed temporary at every call site that feeds this function
  // an operator/ chain's own argument — peelToRealExpr for the same
  // ExprWithCleanups/MaterializeTemporaryExpr reason
  // recognizeDurationLiteral's own entry takes.
  E = peelToRealExpr(E);
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Var->getInit())
        return chronoFieldLiteral(Var->getInit(), FieldClassName);
    }
    return std::nullopt;
  }
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E);
  if (!Construct || Construct->getNumArgs() != 1)
    return std::nullopt;
  if (!isStdChronoRecord(Construct->getConstructor()->getParent(),
                          FieldClassName))
    return std::nullopt;
  return integerLiteralOrNegated(Construct->getArg(0));
}

/// One recognized literal year_month_day, from EITHER
/// [time.cal.ymd.members]'s three-argument constructor
/// (`year_month_day{year{Y}, month{M}, day{D}}`) or the conventional
/// `operator/` chain ([time.cal.operators]) recognizeLiteralYmd peels
/// back to the same three fields below — one shape, two recognized
/// spellings, so the rest of this file (ymdOk, the shift/parse rows)
/// treats every LiteralYmd identically regardless of which spelling
/// produced it.
struct LiteralYmd {
  const clang::Expr *ConstructExpr;
  int64_t Year;
  int64_t Month;
  int64_t Day;
};

/// True when E (after peeling) is `year{Y}/month{M}` or `year{Y}/int` —
/// the LHS half of the conventional `operator/` chain
/// [time.cal.operators]p"operator/(const year&, const month&)" states
/// (`returns {y, m}`) and its int-taking sibling
/// [time.cal.operators]p"operator/(const year&, int)" (`returns y /
/// month(m)`) — a CXXOperatorCallExpr(OO_Slash) whose own LHS is a
/// literal `year{Y}` and whose RHS is either a literal `month{M}` or a
/// bare IntegerLiteral month number.
bool recognizeYearSlashMonth(const clang::Expr *E, int64_t &YearOut,
                              int64_t &MonthOut) {
  E = peelToRealExpr(E);
  const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(E);
  if (!Op || Op->getOperator() != clang::OO_Slash || Op->getNumArgs() != 2)
    return false;
  std::optional<int64_t> Y = chronoFieldLiteral(Op->getArg(0), "year");
  if (!Y)
    return false;
  if (std::optional<int64_t> M = chronoFieldLiteral(Op->getArg(1), "month")) {
    YearOut = *Y;
    MonthOut = *M;
    return true;
  }
  if (std::optional<int64_t> M =
          integerLiteralOrNegated(Op->getArg(1)->IgnoreParenImpCasts())) {
    YearOut = *Y;
    MonthOut = *M;
    return true;
  }
  return false;
}

std::optional<LiteralYmd> recognizeLiteralYmd(const clang::Expr *E) {
  // A ymd/year_month/sys_days operand entering this function is
  // frequently a class-typed TEMPORARY (an operator+'s own LHS
  // sub-expression, an operator/ chain's own intermediate result) —
  // peelToRealExpr, not the narrower IgnoreParenImpCasts, for the
  // same ExprWithCleanups/MaterializeTemporaryExpr reason
  // recognizeDurationLiteral's entry takes.
  E = peelToRealExpr(E);

  // A LOCAL VARIABLE read (`year_month_day base{...}; base + months{2}`,
  // the fixture's own shift-row shape): `base`'s own DeclRefExpr names
  // a VarDecl, not a construction directly — trace through to that
  // VarDecl's OWN initializer and recurse, the same straight-line
  // "read the declaration's initializer at a use site" shape
  // localVarWindowAtUse (WindowNarrowing.h) already takes for a
  // scalar local. Declines for anything localVarWindowAtUse itself
  // would decline for the same reason (a parameter, an
  // uninitialized/reassigned local) — this reads only a VarDecl with
  // an initializer, never invents a value past what the AST states.
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Var->isLocalVarDecl() && Var->getInit())
        return recognizeLiteralYmd(Var->getInit());
    }
    return std::nullopt;
  }

  // The conventional `operator/` construction syntax
  // ([time.cal.operators]): `year{Y}/month{M}/day{D}` lowers to
  // `(year{Y}/month{M}) / day{D}` — an outer CXXOperatorCallExpr(/)
  // whose LHS is itself a year_month-producing CXXOperatorCallExpr(/)
  // and whose RHS is a literal day. `day{D}/month{M}/year{Y}` lowers
  // the mirrored way: [time.cal.operators]p"operator/(const day&,
  // const month&)" (`returns {m, d}`, an outer CXXOperatorCallExpr(/)
  // producing month_day) `/ year{Y}`, and
  // [time.cal.operators]p"operator/(const month_day&, const year&)"
  // (`returns y / md`) folds that back to the same year/month/day
  // triple regardless of which order the source spells. Both are
  // peeled here into the same LiteralYmd this file's rest already
  // knows how to validate/shift/parse — the operator/ syntax is not a
  // second recognized shape, only a second way to reach the same one.
  if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
    if (Op->getOperator() == clang::OO_Slash && Op->getNumArgs() == 2) {
      // year{Y}/month{M}/day{D}: outer LHS is the year/month pair.
      int64_t Y, M;
      if (recognizeYearSlashMonth(Op->getArg(0), Y, M)) {
        if (std::optional<int64_t> D =
                chronoFieldLiteral(Op->getArg(1), "day"))
          return LiteralYmd{Op, Y, M, *D};
        if (std::optional<int64_t> D =
                integerLiteralOrNegated(peelToRealExpr(Op->getArg(1))))
          return LiteralYmd{Op, Y, M, *D};
      }
      // day{D}/month{M}/year{Y}: outer RHS is the literal year, outer
      // LHS is a day{D}/month{M} pair
      // ([time.cal.operators]p"operator/(const day&, const month&)").
      if (std::optional<int64_t> Y2 =
              chronoFieldLiteral(Op->getArg(1), "year")) {
        const auto *Inner = clang::dyn_cast<clang::CXXOperatorCallExpr>(
            peelToRealExpr(Op->getArg(0)));
        if (Inner && Inner->getOperator() == clang::OO_Slash &&
            Inner->getNumArgs() == 2) {
          std::optional<int64_t> D =
              chronoFieldLiteral(Inner->getArg(0), "day");
          std::optional<int64_t> M =
              chronoFieldLiteral(Inner->getArg(1), "month");
          if (D && M)
            return LiteralYmd{Op, *Y2, *M, *D};
        }
      }
    }
  }

  // `sys_days{ymd}` written with braces/functional-cast syntax is a
  // CXXFunctionalCastExpr wrapping the actual conversion —
  // IgnoreParenImpCasts does not peel it (it is an EXPLICIT cast node,
  // even though the conversion it names is implicit), so it is peeled
  // here explicitly before the conversion-operator/constructor checks
  // below, which read the wrapped expression's own shape.
  if (const auto *FunctionalCast =
          clang::dyn_cast<clang::CXXFunctionalCastExpr>(E))
    return recognizeLiteralYmd(FunctionalCast->getSubExpr());

  // `sys_days{ymd}` peels one level: year_month_day's own
  // [time.cal.ymd.members]p"operator sys_days" is an implicit
  // conversion operator, so `sys_days{ymd}` (or a bare `ymd` used
  // where a sys_days is expected) lowers to a CXXMemberCallExpr
  // calling that operator, whose implicit object argument is the
  // year_month_day itself — recurse into it rather than requiring the
  // caller to spell `sys_days{...}` explicitly, since [time.cal.ymd.
  // members]p"operator sys_days" makes the two forms equivalent.
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(E)) {
    const auto *Conversion = clang::dyn_cast_or_null<clang::CXXConversionDecl>(
        MemberCall->getMethodDecl());
    if (Conversion &&
        isStdChronoRecord(
            Conversion->getConversionType()->getAsCXXRecordDecl(),
            "time_point"))
      return recognizeLiteralYmd(MemberCall->getImplicitObjectArgument());
  }

  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E);
  if (!Construct)
    return std::nullopt;
  const clang::CXXRecordDecl *Record = Construct->getConstructor()->getParent();
  // `sys_days{ymd}` can also lower straight to time_point's own
  // converting constructor (template<Duration2> time_point(const
  // time_point<clock,Duration2>&), [time.point.cons]) with the
  // year_month_day's operator-sys_days conversion folded into the
  // single argument's implicit casts — one more peel-through.
  if (isStdChronoRecord(Record, "time_point") && Construct->getNumArgs() == 1)
    return recognizeLiteralYmd(Construct->getArg(0));

  if (Construct->getNumArgs() != 3 ||
      !isStdChronoRecord(Record, "year_month_day"))
    return std::nullopt;
  std::optional<int64_t> Y = chronoFieldLiteral(Construct->getArg(0), "year");
  std::optional<int64_t> M =
      chronoFieldLiteral(Construct->getArg(1), "month");
  std::optional<int64_t> D = chronoFieldLiteral(Construct->getArg(2), "day");
  if (!Y || !M || !D)
    return std::nullopt;
  return LiteralYmd{Construct, *Y, *M, *D};
}

/// [time.cal.year.members]p"ok": `min().y_ <= y_ && y_ <= max().y_`,
/// and [time.cal.year.members]p"min"/"max": year{-32767} / year{32767}.
bool yearOk(int64_t Y) { return Y >= -32767 && Y <= 32767; }

/// [time.cal.month.members]p"ok": `1 <= m_ && m_ <= 12`.
bool monthOk(int64_t M) { return M >= 1 && M <= 12; }

/// [time.cal.year.members]p"is_leap": `y_ % 4 == 0 && (y_ % 100 != 0
/// || y_ % 400 == 0)` — transcribed exactly, not re-derived.
bool isLeapYear(int64_t Y) {
  return Y % 4 == 0 && (Y % 100 != 0 || Y % 400 == 0);
}

/// The last valid day of month M in year Y, i.e. `(y_/m_/last).day()`
/// — the value [time.cal.ymd.members]p"ok" bounds \exposid{d_}
/// against. M is assumed already monthOk-checked by the caller;
/// isLeapYear governs February's 28/29 split, transcribed from the
/// standard Gregorian month-length table [time.cal.mdlast] implies
/// through year_month_day_last's own day() derivation.
int64_t lastDayOfMonth(int64_t Y, int64_t M) {
  switch (M) {
  case 1: case 3: case 5: case 7: case 8: case 10: case 12:
    return 31;
  case 4: case 6: case 9: case 11:
    return 30;
  case 2:
    return isLeapYear(Y) ? 29 : 28;
  default:
    return 0;
  }
}

/// [time.cal.ymd.members]p"ok": year().ok() && month().ok() && day()
/// in [1d, (y/m/last).day()] — composed exactly, month-end via
/// lastDayOfMonth above.
bool ymdOk(int64_t Y, int64_t M, int64_t D) {
  if (!yearOk(Y) || !monthOk(M))
    return false;
  return D >= 1 && D <= lastDayOfMonth(Y, M);
}

/// `year_month{Y,M} + months{DM}`'s year/month roll-over, per
/// [time.cal.ym.nonmembers]p"operator+(const year_month&, const
/// months&)": "A `year_month` value `z` such that `z.ok() && z - ym
/// == dm`" — an EXISTENTIAL spec, not a closed formula, but
/// [time.cal.ym.nonmembers]p"operator-(const year_month&, const
/// year_month&)" pins the subtraction exactly: `x.year() - y.year() +
/// months{int(x.month()) - int(y.month())}`, i.e. total-month
/// difference `(x.year()-y.year())*12 + (x.month()-y.month())`. The
/// unique (Y',M') with 1<=M'<=12 satisfying `(Y'*12+(M'-1)) -
/// (Y*12+(M-1)) == DM` is the standard floor-div/floor-mod roll-over
/// below — the same value `z` the existential spec names, worked out
/// from its own defining equation rather than invented separately.
/// year_month itself has no day-range `ok()` clause beyond
/// [time.cal.ym.members]p"ok" (`y_.ok() && m_.ok()`, both trivially
/// satisfied here since M' is always forced into [1,12]) — the day
/// component's own validity is decided separately below.
void shiftedYearMonth(int64_t Y, int64_t M, int64_t DeltaMonths,
                       int64_t &YearOut, int64_t &MonthOut) {
  int64_t Total = Y * 12 + (M - 1) + DeltaMonths;
  // Floor division/modulo (not C++ truncating / and %): a negative
  // Total (e.g. shifting January of a very early year backward) must
  // still land MonthOut in [0,11] before the +1 below, the same
  // floor-toward-negative-infinity convention isoDateToEpochDays'
  // kernel-side Date Equations use for a symmetric reason.
  int64_t FloorDiv = Total >= 0 ? Total / 12 : -((-Total + 11) / 12);
  int64_t FloorMod = Total - FloorDiv * 12;
  YearOut = FloorDiv;
  MonthOut = FloorMod + 1;
}

/// `year_month_day{Y,M,D} + months{DM}`, per
/// [time.cal.ymd.nonmembers]p"operator+(const year_month_day&, const
/// months&)": `returns (ymd.year() / ymd.month() + dm) / ymd.day()`
/// — the year/month pair shifts via shiftedYearMonth above, and D
/// (the day) is carried through UNCHANGED, exactly as the returns
/// clause's own `/ ymd.day()` states (a new year_month_day built from
/// the shifted year/month and the ORIGINAL day, not a clamped or
/// re-derived one). The note directly below that clause states this
/// carry-through can make the result invalid: "If ymd.day() is in the
/// range [1d,28d], ok() will return true for the resultant
/// year_month_day" (i.e. outside that range, ok() is not guaranteed)
/// — ymdOk (already transcribed above) is the walk's own decision
/// procedure for exactly that question, applied to the shifted
/// triple.
void shiftedYmdByMonths(int64_t Y, int64_t M, int64_t D, int64_t DeltaMonths,
                         int64_t &YearOut, int64_t &MonthOut,
                         int64_t &DayOut) {
  shiftedYearMonth(Y, M, DeltaMonths, YearOut, MonthOut);
  DayOut = D;
}

/// `year_month_day{Y,M,D} + years{DY}`, per
/// [time.cal.ymd.nonmembers]p"operator+(const year_month_day&, const
/// years&)": `returns (ymd.year() + dy) / ymd.month() / ymd.day()` —
/// the year shifts by DY, month and day are both carried through
/// UNCHANGED (no roll-over is possible for a whole-year shift, unlike
/// months). The clause's own note: "If ymd.month() is February and
/// ymd.day() is not in the range [1d,28d], ok() can return false for
/// the resultant year_month_day" (the Feb-29 leap-day case) — again
/// decided by ymdOk on the shifted triple, not by this function.
void shiftedYmdByYears(int64_t Y, int64_t M, int64_t D, int64_t DeltaYears,
                        int64_t &YearOut, int64_t &MonthOut,
                        int64_t &DayOut) {
  YearOut = Y + DeltaYears;
  MonthOut = M;
  DayOut = D;
}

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
/// file's rest has no representation for — see checkChronoCalendars'
/// own date.5/date.6 loop for what is actually validated once
/// scanning succeeds).
const ParseFlagSpec IsoSubsetFlags[] = {
    {'Y', ParseField::Year, 4},   {'m', ParseField::Month, 2},
    {'d', ParseField::Day, 2},    {'H', ParseField::Hour, 2},
    {'M', ParseField::Minute, 2}, {'S', ParseField::Second, 2},
};

/// Expands `%F` to `%Y-%m-%d` and `%T` to `%H:%M:%S`
/// ([time.parse.spec]p"%F": "Equivalent to %Y-%m-%d"; p"%T":
/// "Equivalent to %H:%M:%S") — both are pure textual substitutions
/// per the spec's own wording, applied before flag-by-flag scanning
/// so %F/%T need no separate parsing path from their expansions.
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

/// One outcome of scanning a literal format string against a literal
/// source string per [time.parse.spec]'s ISO subset:
///  - Ok: every field this format names was read; HasYear/HasMonth/
///    HasDay are set only when %Y/%m/%d actually appeared (an
///    all-time-of-day format like plain %T leaves them false, which
///    the caller treats as "no date fields to validate" rather than a
///    false year-0 result).
///  - a NON-ISO-SUBSET flag was found: UnsupportedFlagChar names it,
///    for the "parse-flag-<x>-not-transcribed" verdict.
///  - the literal source does not match the literal format's own
///    shape (too few digits, an unexpected literal character, or
///    trailing unconsumed input) — [time.parse]p"failure" ("If the
///    from_stream overload fails to parse everything specified by the
///    format string... setstate(ios_base::failbit) is called"): this
///    is read by the caller as [time.parse]'s OWN failbit clause,
///    reported as a decided fire ("parse-fails-invalid-calendar-date"
///    is only for a well-FORMED but invalid CALENDAR value; a
///    mismatched literal shape is a distinct, equally decided,
///    "parse-fails-format-mismatch").
enum class ParseOutcome { Ok, UnsupportedFlag, FormatMismatch };

struct ParseResult {
  ParseOutcome Outcome = ParseOutcome::FormatMismatch;
  char UnsupportedFlagChar = 0;
  bool HasYear = false, HasMonth = false, HasDay = false;
  int64_t Year = 0, Month = 0, Day = 0;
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

/// Scans Format (already expanded past %F/%T) against Source, flag by
/// flag and literal character by literal character, per
/// [time.parse]p"All characters in the format string that are not
/// represented in [time.parse.spec], except for whitespace, are
/// parsed unchanged from the stream" (a literal `-`/`:` in the format
/// must match the same character in Source) and
/// [time.parse]p"failure" (anything left over, on either side, once
/// scanning ends is a failed parse). Every `%`-flag encountered is
/// checked against IsoSubsetFlags first — an unrecognized one stops
/// the scan immediately and reports it by name, since this walk
/// cannot claim ANY verdict past a flag whose semantics it has not
/// transcribed.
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
    // file's LiteralYmd shape has no time-of-day fields to validate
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

/// One recognized `sys_days{ymd} + days{N}` or
/// `year_month_day{...} + months{N}` / `+ years{N}` shift — a
/// BinaryOperator(BO_Add) (or the equivalent `operator+` overload
/// resolution lowers to, a CXXOperatorCallExpr with OO_Plus) whose
/// LHS recognizes as a LiteralYmd and whose RHS is a
/// `days{N}`/`months{N}`/`years{N}` literal offset —
/// [time.cal.ymd.nonmembers]'s `operator+(year_month_day,months)`/
/// `operator+(year_month_day,years)` and [time.point.nonmember]'s
/// `sys_days + days` are the three shapes.
struct LiteralShift {
  const clang::Expr *Expr;
  LiteralYmd Base;
  enum class ShiftUnit { Days, Months, Years };
  ShiftUnit Unit;
  int64_t Amount;
};

/// True when E (after peeling) is a single-argument
/// `days{N}`/`months{N}`/`years{N}` construction, and Unit/Amount are
/// set to match — the RHS half of a LiteralShift.
bool recognizeDurationLiteral(const clang::Expr *E,
                               LiteralShift::ShiftUnit &UnitOut,
                               int64_t &AmountOut) {
  // `months{1}`/`years{1}`/`days{5}` is a class-typed TEMPORARY at
  // this call site (visitAddition's own RHS) — peelToRealExpr, not
  // the narrower IgnoreParenImpCasts, since the temporary is wrapped
  // in ExprWithCleanups/MaterializeTemporaryExpr (a class-typed
  // prvalue's own materialization before binding to operator+'s
  // const-reference parameter), neither of which IgnoreParenImpCasts
  // strips.
  E = peelToRealExpr(E);
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E);
  if (!Construct || Construct->getNumArgs() != 1)
    return false;
  // `days`/`months`/`years` are [time.syn] convenience TYPEDEFS for
  // `duration<Rep,Period>` specializations (`using days = duration<...,
  // ratio_multiply<ratio<24>, hours::period>>;` etc.) — the constructor's
  // own parent record is always named `duration`, never "days"/"months"/
  // "years" (the same alias-vs-underlying-template split sys_days/
  // time_point already needed elsewhere in this file). The unit is
  // read off the CONSTRUCTED EXPRESSION'S OWN (sugared) type name
  // instead, which Clang preserves as the alias spelling for a
  // CXXTemporaryObjectExpr (measured:
  // `CXXTemporaryObjectExpr 'months':'std::__1::chrono::duration<int,
  // std::ratio<2629746>>'` — the first quoted string is the sugar).
  std::string Name = Construct->getType().getAsString();
  LiteralShift::ShiftUnit Unit;
  if (Name == "days")
    Unit = LiteralShift::ShiftUnit::Days;
  else if (Name == "months")
    Unit = LiteralShift::ShiftUnit::Months;
  else if (Name == "years")
    Unit = LiteralShift::ShiftUnit::Years;
  else
    return false;
  // duration's rep constructor takes the count directly.
  std::optional<int64_t> Amount = integerLiteralOrNegated(Construct->getArg(0));
  if (!Amount)
    return false;
  UnitOut = Unit;
  AmountOut = *Amount;
  return true;
}

/// One recognized `std::chrono::parse`/`from_stream` call site, plus
/// whatever this walk could read of its FORMAT string and its
/// stream's SOURCE string, each independently:
///  - FormatStr / SourceStr set: both are compile-time StringLiteral
///    text — the fully decidable shape [time.parse]'s own from_stream
///    effects clause reduces to a pure string-parse-then-validate.
///  - FormatStr set, SourceStr empty, SourceIsLiteral false: the
///    format is a literal but the stream's own source could not be
///    traced to a literal-initialized istringstream — the genuinely
///    runtime remainder ("parse-source-not-literal").
///  - FormatStr empty: the format string itself is not a compile-time
///    literal (a runtime-built or parameter format) — outside this
///    unit's recognized shape entirely (not reported at all, the same
///    "no invention past what the AST states" discipline
///    literalInitializer, StringIndexBounds.cpp, already takes: a
///    non-literal format was never something this walk could read
///    flags from, format or no format).
struct ParseCallFound {
  const clang::Expr *Expr;
  std::string FormatStr;
  std::string SourceStr;
  bool SourceIsLiteral = false;
};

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

/// The NTCTS format string a `parse`/`from_stream` call's own `fmt`
/// argument names, when it is a compile-time StringLiteral (`"%F"`,
/// `"%Y-%m-%d"`, ...) — [time.parse]p"parse"'s own $F$ definition
/// ("Let $F$ be fmt... " / "fmt.c_str()") reads the format argument as
/// a NTCTS either way. Measured (pnpm cpp:ast:dump ...
/// parse_valid_iso_date_string): a bare `const char*` literal argument
/// (this fixture's own `parse("%F", ...)` shape) decays through a
/// plain `ImplicitCastExpr<ArrayToPointerDecay>` straight to the
/// StringLiteral, with no class-typed conversion in between — but a
/// std::string-typed format argument would carry the SAME
/// MaterializeTemporaryExpr/CXXBindTemporaryExpr wrapping this file's
/// istringstream-source peel needed, so this reuses
/// stringLiteralThroughConversion rather than a second, narrower
/// hand-rolled peel.
std::optional<std::string> literalFormatString(const clang::Expr *E) {
  return stringLiteralThroughConversion(E);
}

/// Peels a stream expression (the `is` an `operator>>`'s LHS names, or
/// `from_stream`'s first argument) down to a `VarDecl` and reads that
/// VarDecl's OWN initializer for a compile-time StringLiteral source.
/// Measured shape (pnpm cpp:ast:dump ... parse_valid_iso_date_string)
/// for `std::istringstream in{"2023-06-15"};`: the VarDecl's init is
/// `ExprWithCleanups -> CXXConstructExpr('std::istringstream', 'void
/// (string_type&&, ios_base::openmode)')` — TWO constructor arguments
/// (the string, and a DEFAULTED openmode CXXDefaultArgExpr), not one;
/// the first argument is itself the std::string conversion
/// stringLiteralThroughConversion peels. `std::istringstream
/// in("2023-06-15");` (direct-init spelling) lowers to the identical
/// shape. Declines (returns nullopt) for anything else: a parameter
/// stream, a stream built from a non-literal std::string, a stream
/// reused after a prior write — none of those are a value this walk
/// can read without inventing one, the same "no invention past what
/// the AST states" discipline literalInitializer itself takes.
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

class ChronoCalendarCollector
    : public clang::RecursiveASTVisitor<ChronoCalendarCollector> {
public:
  /// date.2: every literal year_month_day construction that is NOT
  /// itself the base of a recognized shift (a bare `ok()`-relevant
  /// construction site, e.g. as an initializer). Also the entry point
  /// for date.4's `weekday{...}` recognition — CXXConstructExpr covers
  /// BOTH a braced-init VarDecl initializer (`weekday wd{sys_days{
  /// ymd}};`) and a functional-notation temporary
  /// (`weekday{sys_days{ymd}}` as a standalone expression, which
  /// RecursiveASTVisitor's WalkUpFromCXXTemporaryObjectExpr chains
  /// into this same Visit method since CXXTemporaryObjectExpr derives
  /// from CXXConstructExpr) — one recognizer for both shapes rather
  /// than a second visitor method that would double-count the
  /// temporary-object case.
  bool VisitCXXConstructExpr(clang::CXXConstructExpr *Construct) {
    if (std::optional<LiteralYmd> Ymd = recognizeLiteralYmd(Construct)) {
      Ymds.push_back(*Ymd);
      return true;
    }
    visitPossibleWeekday(Construct);
    return true;
  }

  /// date.3: `ymd + days{N}` / `+ months{N}` / `+ years{N}`, plus
  /// `sys_days{ymd} + days{N}` (the sys_days constructor around a
  /// literal ymd peels through IgnoreParenImpCasts the same as any
  /// other conversion, since year_month_day's own `operator sys_days`
  /// is implicit).
  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Add)
      return true;
    visitAddition(BO, BO->getLHS(), BO->getRHS());
    return true;
  }

  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Op) {
    if (Op->getOperator() == clang::OO_Plus && Op->getNumArgs() == 2) {
      visitAddition(Op, Op->getArg(0), Op->getArg(1));
      return true;
    }
    // `is >> parse(fmt, tp)`: [time.parse]p"parse" states this
    // expression "calls from_stream(is, F, tp)" — the stream (LHS)
    // and the parse(...) call's own fmt argument (RHS's first
    // argument) are read here, at the operator>> site, since that is
    // the only AST node holding BOTH the stream and the format
    // together (parse(...) alone, as its own CallExpr, only carries
    // the format).
    if (Op->getOperator() == clang::OO_GreaterGreater &&
        Op->getNumArgs() == 2) {
      const auto *ParseCall =
          clang::dyn_cast<clang::CallExpr>(Op->getArg(1)->IgnoreParenImpCasts());
      if (ParseCall) {
        const auto *Callee = clang::dyn_cast_or_null<clang::FunctionDecl>(
            ParseCall->getCalleeDecl());
        if (Callee && simpleName(Callee) == "parse" &&
            isInStdChronoNamespace(Callee) && ParseCall->getNumArgs() >= 1) {
          visitParseSite(Op, Op->getArg(0), ParseCall->getArg(0));
        }
      }
    }
    return true;
  }

  /// date.5/date.6: `std::chrono::from_stream(is, fmt, tp, ...)` —
  /// the stream is the call's own first argument, unlike
  /// `parse(fmt,tp)`'s `is >> parse(...)` spelling, which is read at
  /// the enclosing operator>> site above instead (from_stream itself
  /// is also what operator>> calls, per [time.parse]p"parse"'s own
  /// returns clause, so recognizing both call shapes covers the same
  /// underlying [time.parse]/[time.format] surface twice, from its
  /// two different spellings).
  bool VisitCallExpr(clang::CallExpr *Call) {
    const auto *Callee =
        clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
    if (!Callee || simpleName(Callee) != "from_stream" ||
        !isInStdChronoNamespace(Callee) || Call->getNumArgs() < 2)
      return true;
    visitParseSite(Call, Call->getArg(0), Call->getArg(1));
    return true;
  }

  std::vector<LiteralYmd> Ymds;
  std::vector<LiteralShift> Shifts;
  std::vector<LiteralYmd> Weekdays;
  std::vector<ParseCallFound> ParseCalls;

private:
  static bool isInStdChronoNamespace(const clang::FunctionDecl *FD) {
    const auto *ChronoNs = clang::dyn_cast<clang::NamespaceDecl>(
        FD->getDeclContext());
    if (!ChronoNs || ChronoNs->getName() != "chrono")
      return false;
    const auto *StdNs =
        clang::dyn_cast<clang::NamespaceDecl>(ChronoNs->getDeclContext());
    return StdNs && StdNs->isStdNamespace();
  }

  bool visitPossibleWeekday(const clang::Expr *E) {
    const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E);
    if (!Construct || Construct->getNumArgs() != 1)
      return true;
    if (!isStdChronoRecord(Construct->getConstructor()->getParent(),
                            "weekday"))
      return true;
    if (std::optional<LiteralYmd> Ymd =
            recognizeLiteralYmd(Construct->getArg(0)))
      Weekdays.push_back(*Ymd);
    return true;
  }

  void visitAddition(const clang::Expr *Whole, const clang::Expr *LHS,
                      const clang::Expr *RHS) {
    std::optional<LiteralYmd> Base = recognizeLiteralYmd(LHS);
    if (!Base)
      return;
    LiteralShift::ShiftUnit Unit;
    int64_t Amount;
    if (!recognizeDurationLiteral(RHS, Unit, Amount))
      return;
    Shifts.push_back({Whole, *Base, Unit, Amount});
  }

  /// Records one parse/from_stream call site. FormatArg is read as a
  /// compile-time literal, or this site is skipped entirely (an
  /// unreadable format string is outside what this walk was ever able
  /// to say anything about, format or no format — not a remainder to
  /// name). StreamArg is then independently read as a compile-time
  /// literal source, or the site is recorded with SourceIsLiteral
  /// false — a genuinely runtime remainder, since operator>>'s own
  /// stream is not something a literal format can make compile-time
  /// on its own.
  void visitParseSite(const clang::Expr *Whole, const clang::Expr *StreamArg,
                       const clang::Expr *FormatArg) {
    std::optional<std::string> Format = literalFormatString(FormatArg);
    if (!Format)
      return;
    std::optional<std::string> Source = literalStreamSource(StreamArg);
    ParseCalls.push_back({Whole, *Format, Source.value_or(""),
                          Source.has_value()});
  }
};

/// Serializes Obj to a JSON string the same way FactExport.cpp writes
/// its own artifact object (`Out << llvm::json::Value(...)`), but into
/// a std::string via raw_string_ostream instead of a file — the wire
/// text KernelSeam::Ask1 takes.
std::string jsonWire(llvm::json::Object Obj) {
  std::string Wire;
  llvm::raw_string_ostream Out(Wire);
  Out << llvm::json::Value(std::move(Obj));
  return Wire;
}

/// The wire object `kernel_calendar` takes for `op: "epochDays"` —
/// calendarQuestionWire's Go twin (kernelbridge/kernel_asks.go), spelled
/// directly since this module has no shared Go/C++ wire encoder.
std::string epochDaysWire(int64_t Y, int64_t M, int64_t D) {
  return jsonWire(
      llvm::json::Object{{"op", "epochDays"}, {"year", Y}, {"month", M}, {"day", D}});
}

std::string isoDateWire(int64_t Days) {
  return jsonWire(llvm::json::Object{{"op", "isoDate"}, {"days", Days}});
}

std::string isoCalendarWire(int64_t Y, int64_t M, int64_t D) {
  return jsonWire(llvm::json::Object{
      {"op", "isoCalendar"}, {"year", Y}, {"month", M}, {"day", D}});
}

/// Parses Answer as a JSON object and reads Field as an integer, or
/// nothing — the integer-extraction counterpart to every other
/// kernel-consuming unit's substring boolean check
/// (GuardedDivide.cpp/EnumeratorSet.cpp's `Answer->find(...)`), needed
/// here because calendar answers carry INTEGER fields
/// (days/year/month/day/weekday/isoYear/week) a delimiter-free
/// substring match cannot safely extract.
std::optional<int64_t> intField(const std::string &Answer,
                                 llvm::StringRef Field) {
  llvm::Expected<llvm::json::Value> Parsed = llvm::json::parse(Answer);
  if (!Parsed) {
    llvm::consumeError(Parsed.takeError());
    return std::nullopt;
  }
  const llvm::json::Object *Obj = Parsed->getAsObject();
  if (!Obj)
    return std::nullopt;
  return Obj->getInteger(Field);
}

} // namespace

void checkChronoCalendars(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  ChronoCalendarCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  // date.2: construction and validity. Fully local — no kernel ask —
  // since [time.cal.day]/[time.cal.month]/[time.cal.year]'s ok()
  // clauses and the Gregorian month-length table are closed-form over
  // three known integers.
  for (const LiteralYmd &Ymd : Collector.Ymds) {
    clang::SourceLocation Loc = Ymd.ConstructExpr->getBeginLoc();
    if (!ymdOk(Ymd.Year, Ymd.Month, Ymd.Day)) {
      Report(Loc, "invalid-calendar-date: year_month_day{" +
                      std::to_string(Ymd.Year) + "," +
                      std::to_string(Ymd.Month) + "," +
                      std::to_string(Ymd.Day) +
                      "} fails ok() (a decided defect, not an open "
                      "question — every field is a compile-time constant)");
      continue;
    }
    // Determined valid: emits no diagnostic, the same no-diagnostic-
    // on-success shape RefinedCheck::checkBandPremises and
    // GuardedDivide.cpp's discharged-premise path already take.
    // recordRefinedWindow is NOT called here: a year_month_day is a
    // (year,month,day) triple, not a single [Lo,Hi] scalar range —
    // RefinedWindow has no field that honestly states three known
    // values as one window without fabricating a composite this
    // unit's own site does not mean. date.3's shift result below
    // records a genuine scalar (the epoch-day count) instead.
  }

  // date.3: calendar arithmetic across month/year boundaries.
  // `months{N}`/`years{N}` shifts are decided LOCALLY
  // ([time.cal.ymd.nonmembers]'s own returns clauses pin the year/
  // month roll-over and the day carry-through exactly — see
  // shiftedYmdByMonths/shiftedYmdByYears above); `days{N}` shifts
  // still need the kernel's epochDays-then-isoDate round trip, since
  // a day-count shift is not decidable from the (year,month,day)
  // fields alone the way a months/years shift is.
  for (const LiteralShift &Shift : Collector.Shifts) {
    clang::SourceLocation Loc = Shift.Expr->getBeginLoc();
    if (!ymdOk(Shift.Base.Year, Shift.Base.Month, Shift.Base.Day)) {
      Report(Loc, "invalid-calendar-date: the shift's base date fails "
                  "ok() (a decided defect, not an open question)");
      continue;
    }

    if (Shift.Unit == LiteralShift::ShiftUnit::Months ||
        Shift.Unit == LiteralShift::ShiftUnit::Years) {
      int64_t ResultYear, ResultMonth, ResultDay;
      if (Shift.Unit == LiteralShift::ShiftUnit::Months)
        shiftedYmdByMonths(Shift.Base.Year, Shift.Base.Month,
                           Shift.Base.Day, Shift.Amount, ResultYear,
                           ResultMonth, ResultDay);
      else
        shiftedYmdByYears(Shift.Base.Year, Shift.Base.Month, Shift.Base.Day,
                          Shift.Amount, ResultYear, ResultMonth, ResultDay);
      if (!ymdOk(ResultYear, ResultMonth, ResultDay)) {
        Report(Loc, "invalid-calendar-date: shifted-result "
                    "year_month_day{" +
                        std::to_string(ResultYear) + "," +
                        std::to_string(ResultMonth) + "," +
                        std::to_string(ResultDay) +
                        "} fails ok() (a decided defect, not an open "
                        "question — [time.cal.ymd.nonmembers]'s own note "
                        "states the day carry-through can make the "
                        "shifted result invalid, and every field here is "
                        "compile-time-derived)");
        continue;
      }
      // Determined valid: no diagnostic, the same silent-on-success
      // shape date.2's own valid-construction row already takes — a
      // (year,month,day) triple still has no honest single [Lo,Hi]
      // scalar to record.
      continue;
    }

    // Shift.Unit == Days: needs the kernel — the forward map
    // (epochDays) then the self-certifying inverse (isoDate) the same
    // two-step round trip boundary/exports_calendar.lean's own
    // isoDate arm performs.
    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "calendar arithmetic axis's epoch-day conversion could "
                  "not be asked)");
      continue;
    }
    std::optional<std::string> EpochAnswer = Seam->Ask1(
        "kernel_calendar",
        epochDaysWire(Shift.Base.Year, Shift.Base.Month, Shift.Base.Day));
    std::optional<int64_t> BaseDays =
        EpochAnswer ? intField(*EpochAnswer, "days") : std::nullopt;
    if (!BaseDays) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "base date's epoch-day count could not be determined)");
      continue;
    }

    int64_t ShiftedDays = *BaseDays + Shift.Amount;
    std::optional<std::string> InverseAnswer =
        Seam->Ask1("kernel_calendar", isoDateWire(ShiftedDays));
    std::optional<int64_t> ResultYear =
        InverseAnswer ? intField(*InverseAnswer, "year") : std::nullopt;
    std::optional<int64_t> ResultMonth =
        InverseAnswer ? intField(*InverseAnswer, "month") : std::nullopt;
    std::optional<int64_t> ResultDay =
        InverseAnswer ? intField(*InverseAnswer, "day") : std::nullopt;
    if (!ResultYear || !ResultMonth || !ResultDay) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "shifted date's inverse epoch-day-to-calendar "
                  "conversion could not be determined, or the shifted "
                  "day count is outside the PlainDate range)");
      continue;
    }
    // Determined: the proved forward-then-inverse round trip named the
    // exact resulting calendar date. Recorded as the shifted epoch-day
    // count, the plain integer axis this arithmetic actually rides on.
    recordRefinedWindow(Shift.Expr->getSourceRange(),
                        SignedWindow{ShiftedDays, ShiftedDays}, "sys_days");
  }

  // date.4: weekday / ISO weeks. weekday{sys_days{ymd}} on a literal
  // date asks the kernel's isoCalendar op (the ISO year/week/weekday
  // triple) and reads its own `weekday` field — ISO Monday=1..
  // Sunday=7, the same convention weekday::iso_encoding() states
  // ([time.cal.wd.members]p"iso_encoding"), NOT Python's Monday=0
  // pyWeekday the calendar kernel's separate `weekday` op answers.
  for (const LiteralYmd &Ymd : Collector.Weekdays) {
    clang::SourceLocation Loc = Ymd.ConstructExpr->getBeginLoc();
    if (!ymdOk(Ymd.Year, Ymd.Month, Ymd.Day)) {
      Report(Loc, "invalid-calendar-date: weekday{...}'s own date fails "
                  "ok() (a decided defect, not an open question)");
      continue;
    }
    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "ISO weekday/week question could not be asked)");
      continue;
    }
    std::optional<std::string> Answer = Seam->Ask1(
        "kernel_calendar", isoCalendarWire(Ymd.Year, Ymd.Month, Ymd.Day));
    std::optional<int64_t> Weekday =
        Answer ? intField(*Answer, "weekday") : std::nullopt;
    if (!Weekday) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "ISO weekday question returned nothing)");
      continue;
    }
    recordRefinedWindow(Ymd.ConstructExpr->getSourceRange(),
                        SignedWindow{*Weekday, *Weekday}, "weekday");
  }

  // date.5/date.6: parsing. A LITERAL source string parsed by a
  // LITERAL format string is fully decidable ([time.parse]p"failure"'s
  // own failbit clause pins what a format/source mismatch means; this
  // file's own ymdOk pins what an invalid CALENDAR value means once
  // parsing itself succeeds) — a fully-known construction owes its
  // determination the same way a literal StringLiteral index
  // (StringIndexBounds.cpp) or a literal year_month_day (date.2 above)
  // does. Only a non-literal SOURCE (the stream's own text is not
  // readable from the AST) stays a genuine runtime remainder.
  for (const ParseCallFound &Found : Collector.ParseCalls) {
    clang::SourceLocation Loc = Found.Expr->getBeginLoc();
    if (!Found.SourceIsLiteral) {
      Report(Loc,
             "undetermined: parse-source-not-literal (the format string "
             "is a compile-time constant, but the stream's own source "
             "text could not be traced to a literal-initialized "
             "std::istringstream, so the value being parsed is not "
             "read from the AST)");
      continue;
    }

    std::string ExpandedFormat = expandIsoAliasFlags(Found.FormatStr);
    ParseResult Result = scanIsoSubsetFormat(ExpandedFormat, Found.SourceStr);

    if (Result.Outcome == ParseOutcome::UnsupportedFlag) {
      Report(Loc, std::string("undetermined: parse-flag-") +
                      Result.UnsupportedFlagChar +
                      "-not-transcribed (this unit transcribes only "
                      "[time.parse.spec]'s ISO-subset flags %Y, %m, %d, "
                      "%H, %M, %S, plus the %F/%T aliases that expand to "
                      "them; every other flag's own [time.parse.spec] "
                      "semantics are not yet transcribed, so no verdict "
                      "is claimed for a format string naming one)");
      continue;
    }

    if (Result.Outcome == ParseOutcome::FormatMismatch) {
      // [time.parse]p"failure": "If the from_stream overload fails to
      // parse everything specified by the format string... setstate
      // (ios_base::failbit) is called" — both the literal source and
      // the literal format are compile-time constants, so whether
      // this clause's condition holds is itself fully decidable, the
      // same "a fully-known construction never gets a deferred
      // answer" floor this file's other literal rows already take.
      Report(Loc,
             "parse-fails-format-mismatch: the literal source \"" +
                 Found.SourceStr + "\" does not match the literal format "
                 "\"" + Found.FormatStr +
                 "\" (a decided defect per [time.parse]'s failure clause "
                 "— setstate(ios_base::failbit) is called — not an open "
                 "question, since both strings are compile-time "
                 "constants)");
      continue;
    }

    // Result.Outcome == Ok: the literal source matched the literal
    // format's own shape. If the format named date fields at all
    // (%Y/%m/%d, directly or via %F), decide the parsed CALENDAR
    // value's own validity via ymdOk — the same decision procedure
    // date.2's literal construction already takes, since a
    // successfully-parsed year_month_day is just as fully known as a
    // literally-constructed one once the digits are read.
    if (Result.HasYear && Result.HasMonth && Result.HasDay) {
      if (!ymdOk(Result.Year, Result.Month, Result.Day)) {
        Report(Loc,
               "parse-fails-invalid-calendar-date: the parsed "
               "year_month_day{" +
                   std::to_string(Result.Year) + "," +
                   std::to_string(Result.Month) + "," +
                   std::to_string(Result.Day) +
                   "} fails ok() (a decided defect, not an open question "
                   "— [time.parse]p\"failure\" sets failbit only for a "
                   "malformed PARSE; a well-formed parse of an invalid "
                   "calendar date is this unit's own ymdOk verdict, "
                   "decided the same way date.2's literal construction "
                   "is)");
        continue;
      }
    }
    // Determined valid (or a time-of-day-only format naming no date
    // fields to validate): no diagnostic, the same silent-on-success
    // shape date.2's own valid-construction row already takes.
  }
}

} // namespace clang::tidy::refined
