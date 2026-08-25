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
