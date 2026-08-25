//
// kernel_calendar wire construction and integer-field answer reads
// for epochDays / isoDate / isoCalendar asks.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_KERNELASK_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_KERNELASK_H

#include "llvm/ADT/StringRef.h"
#include <cstdint>
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace chrono_calendar {

/// The wire object `kernel_calendar` takes for `op: "epochDays"` —
/// calendarQuestionWire's Go twin (kernelbridge/kernel_asks.go), spelled
/// directly since this module has no shared Go/C++ wire encoder.
std::string epochDaysWire(int64_t Y, int64_t M, int64_t D);

std::string isoDateWire(int64_t Days);

std::string isoCalendarWire(int64_t Y, int64_t M, int64_t D);

/// Parses Answer as a JSON object and reads Field as an integer, or
/// nothing — the integer-extraction counterpart to every other
/// kernel-consuming unit's substring boolean check
/// (GuardedDivide.cpp/EnumeratorSet.cpp's `Answer->find(...)`), needed
/// here because calendar answers carry INTEGER fields
/// (days/year/month/day/weekday/isoYear/week) a delimiter-free
/// substring match cannot safely extract.
std::optional<int64_t> intField(const std::string &Answer,
                                llvm::StringRef Field);

} // namespace chrono_calendar
} // namespace clang::tidy::refined

#endif
