//
// Literal year_month_day recognition (constructor + operator/ +
// sys_days peels) and days/months/years duration-literal shifts.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_LITERALYMD_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_LITERALYMD_H

#include <cstdint>
#include <optional>

namespace clang {
class Expr;
} // namespace clang

namespace clang::tidy::refined {
namespace chrono_calendar {

/// One recognized literal year_month_day, from EITHER
/// [time.cal.ymd.members]'s three-argument constructor
/// (`year_month_day{year{Y}, month{M}, day{D}}`) or the conventional
/// `operator/` chain ([time.cal.operators]) recognizeLiteralYmd peels
/// back to the same three fields below — one shape, two recognized
/// spellings, so the rest of this unit (ymdOk, the shift/parse rows)
/// treats every LiteralYmd identically regardless of which spelling
/// produced it.
struct LiteralYmd {
  const clang::Expr *ConstructExpr;
  int64_t Year;
  int64_t Month;
  int64_t Day;
  /// True when this construction's own validity is READ BACK by an
  /// `.ok()` call — either directly on the temporary
  /// (`year_month_day{...}.ok()`) or on the local it initializes
  /// (`auto ymd = year_month_day{...}; ... ymd.ok()`).
  ///
  /// [time.cal.ymd.members]'s three-argument constructor is `noexcept`
  /// and its \effects clause is plain initialization of y_/m_/d_ — no
  /// precondition, no validation, no undefined behavior. Constructing
  /// an out-of-range date is therefore WELL-DEFINED, and
  /// [time.cal.ymd.members]' own `ok()` is the observer the standard
  /// provides to ask about it. A program that constructs a date and
  /// then tests it with `ok()` is using the type exactly as specified,
  /// so the construction site carries no error: the invalidity is the
  /// program's own subject, not a defect in it. Only an UNOBSERVED
  /// invalid literal date is reported.
  bool ValidityObserved = false;
};

std::optional<LiteralYmd> recognizeLiteralYmd(const clang::Expr *E);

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
                              int64_t &AmountOut);

} // namespace chrono_calendar
} // namespace clang::tidy::refined

#endif
