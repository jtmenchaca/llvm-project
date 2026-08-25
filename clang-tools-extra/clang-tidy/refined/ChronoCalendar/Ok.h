//
// Local ok() / leap / month-length / months|years shift decision —
// date.2 and the local half of date.3, no kernel ask.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_OK_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_OK_H

#include <cstdint>

namespace clang::tidy::refined {
namespace chrono_calendar {

/// [time.cal.year.members]p"ok": `min().y_ <= y_ && y_ <= max().y_`,
/// and [time.cal.year.members]p"min"/"max": year{-32767} / year{32767}.
bool yearOk(int64_t Y);

/// [time.cal.month.members]p"ok": `1 <= m_ && m_ <= 12`.
bool monthOk(int64_t M);

/// [time.cal.year.members]p"is_leap": `y_ % 4 == 0 && (y_ % 100 != 0
/// || y_ % 400 == 0)` — transcribed exactly, not re-derived.
bool isLeapYear(int64_t Y);

/// The last valid day of month M in year Y, i.e. `(y_/m_/last).day()`
/// — the value [time.cal.ymd.members]p"ok" bounds \exposid{d_}
/// against. M is assumed already monthOk-checked by the caller;
/// isLeapYear governs February's 28/29 split, transcribed from the
/// standard Gregorian month-length table [time.cal.mdlast] implies
/// through year_month_day_last's own day() derivation.
int64_t lastDayOfMonth(int64_t Y, int64_t M);

/// [time.cal.ymd.members]p"ok": year().ok() && month().ok() && day()
/// in [1d, (y/m/last).day()] — composed exactly, month-end via
/// lastDayOfMonth above.
bool ymdOk(int64_t Y, int64_t M, int64_t D);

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
                      int64_t &YearOut, int64_t &MonthOut);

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
                        int64_t &YearOut, int64_t &MonthOut, int64_t &DayOut);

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
                       int64_t &YearOut, int64_t &MonthOut, int64_t &DayOut);

} // namespace chrono_calendar
} // namespace clang::tidy::refined

#endif
