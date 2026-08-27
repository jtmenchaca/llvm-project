//
// The instant-surface unit: date.1 in docs/product/src/data/date.ts —
// `std::chrono::system_clock::now()` (and its sibling clocks' `now()`)
// and `duration::count()` (the [time.clock.system]/[time.duration.
// observer] Unix-time surface). No kernel ask: every row this unit
// determines is a plain-type window read straight off the standard's
// own stated bounds — [time.cal.day]/[time.cal.month]/[time.cal.year]'s
// own `ok()` clauses live in ChronoCalendar.cpp instead, since this
// unit stops at the count-since-epoch surface and does not decode a
// calendar date from it.
//
// `now()`'s own return value is UNDETERMINED by construction — the
// wall clock reads a live system value no static analysis can pin to
// a window, the same "not this walk's business" posture
// checkBandPremises takes for compiler-flag premises. What IS
// determined: a `duration<Rep,Period>::count()` call's OWN RESULT
// TYPE reads as a signed window the same way SignedOverflow.cpp reads
// any other arithmetic operand's type, independent of the (unknown)
// instant that produced the receiver duration.
// `time_point::time_since_epoch()` (which returns the duration
// `count()` is later called on, not a scalar itself) is deliberately
// not read as its own determined row — see this file's .cpp for why.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONOINSTANT_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONOINSTANT_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Also reads `weekday::c_encoding()` ([time.cal.wd]: "Returns: wd_"),
/// whose window is the stored `unsigned char`'s own range — NOT the
/// [0, 6] the weekday's `ok()` predicate tests, which the constructor
/// does not enforce. A guard or a switch over the encoding narrows that
/// window the same way any other integer window narrows. A non-fixed-
/// width encoding type names "chrono-weekday-encoding-rep-not-fixed-
/// width".
///
/// Report(Loc, Message) is called once per recognized
/// `std::chrono::system_clock::now()` (or sibling clock's `now()`)
/// call — always undetermined, naming "clock-read-is-live" (the value
/// is a live wall-clock read, never a window any static analysis can
/// pin) — or once per recognized `duration<Rep,Period>::count()` call
/// whose Rep is NOT a fixed-width signed integer type, naming
/// "chrono-duration-rep-not-fixed-width". Every recognized
/// `count()` call whose Rep IS a fixed-width signed integer type is
/// DETERMINED and calls recordRefinedWindow instead, emitting no
/// diagnostic — the same no-diagnostic-on-success shape
/// GuardedDivide.cpp's confirmed path already takes.
void checkChronoInstants(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONOINSTANT_H
