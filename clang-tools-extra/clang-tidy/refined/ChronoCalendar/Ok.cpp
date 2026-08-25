#include "ChronoCalendar/Ok.h"

namespace clang::tidy::refined {
namespace chrono_calendar {

bool yearOk(int64_t Y) { return Y >= -32767 && Y <= 32767; }

bool monthOk(int64_t M) { return M >= 1 && M <= 12; }

bool isLeapYear(int64_t Y) {
  return Y % 4 == 0 && (Y % 100 != 0 || Y % 400 == 0);
}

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

bool ymdOk(int64_t Y, int64_t M, int64_t D) {
  if (!yearOk(Y) || !monthOk(M))
    return false;
  return D >= 1 && D <= lastDayOfMonth(Y, M);
}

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

void shiftedYmdByMonths(int64_t Y, int64_t M, int64_t D, int64_t DeltaMonths,
                        int64_t &YearOut, int64_t &MonthOut, int64_t &DayOut) {
  shiftedYearMonth(Y, M, DeltaMonths, YearOut, MonthOut);
  DayOut = D;
}

void shiftedYmdByYears(int64_t Y, int64_t M, int64_t D, int64_t DeltaYears,
                       int64_t &YearOut, int64_t &MonthOut, int64_t &DayOut) {
  YearOut = Y + DeltaYears;
  MonthOut = M;
  DayOut = D;
}

} // namespace chrono_calendar
} // namespace clang::tidy::refined
