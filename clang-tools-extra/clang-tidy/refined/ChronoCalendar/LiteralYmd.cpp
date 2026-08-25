#include "ChronoCalendar/LiteralYmd.h"
#include "ChronoCalendar/Peel.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <string>

namespace clang::tidy::refined {
namespace chrono_calendar {

namespace {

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

} // namespace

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
  // peeled here into the same LiteralYmd this unit's rest already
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
  // time_point already needed elsewhere in this unit). The unit is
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

} // namespace chrono_calendar
} // namespace clang::tidy::refined
