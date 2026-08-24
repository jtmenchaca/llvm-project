//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The chrono-duration-window unit: the C++ twin of TypeScript's Date
// surface (j-stdlib-surfaces.ts's dateGetTime row) for the one shape
// [time.duration] (specifications/cpp/source/time.tex line 1229) pins
// exactly.
//
// [time.duration.cons] (time.tex line 1321), the `duration(const Rep2&
// r)` converting constructor stores its argument as the exposition-only
// member `rep_` (time.tex line 1249, `rep @rep_@; // expos`).
// [time.duration.observer] (time.tex line 1385-1396), `count()`'s own
// \returns clause: "rep_." — the exact stored value, no rounding, no
// clamping, for a same-Rep/same-Period read (a Rep2-to-Rep converting
// construction that would truncate is [time.duration.cons]'s own
// separate constraint this unit does not read).
//
// Scope: `std::chrono::duration<Rep, Period>` constructed directly from
// an integer literal (`std::chrono::seconds(5)`, `std::chrono::
// milliseconds{200}` — every named duration alias in <chrono> is this
// same template with a fixed Period), read back through `.count()` with
// no intervening arithmetic. The literal argument IS rep_ per the
// constructor's own effect, and count() returns rep_ exactly — a
// singleton window [N, N], the same "the fixed literal argument reads
// back exactly" shape j-stdlib-surfaces.ts's errorMessage/jsonParse rows
// state for their own wrapper constructors.
//
// `operator+`/`operator-`/`+=`/`-=` between two durations are named as
// a decline (chrono-duration-arithmetic-not-derived) — reading their
// own window would need the SAME derivedSumWindow arithmetic
// SignedOverflow.cpp already has, but composed through
// common_type_t<duration>'s own Period-conversion rule
// ([time.duration.arithmetic]), which this unit's first pass does not
// fold. A duration NOT constructed from a literal (a function
// parameter, `std::chrono::system_clock::now() - start`) is likewise a
// named decline for the same reason SignedOverflow.cpp declines a
// call-result operand.
//
// CLASSIFICATION ORDER: `a + b` between two chrono::duration operands
// is a CLASS-TYPED overloaded operator — it lowers to a
// CXXOperatorCallExpr, never a plain clang::BinaryOperator (that node
// only ever represents a BUILT-IN operator on scalar/pointer operands
// per [expr.arith.conv]'s own scope). Copy-initializing a duration
// local from that call's own result ALSO wraps it in a CXXConstructExpr
// (the same single-argument converting-construction shape a bare
// literal argument takes), so this unit's own reader unwraps ONE
// CXXConstructExpr layer FIRST and THEN classifies what is underneath
// — checking for the CXXOperatorCallExpr(OO_Plus/OO_Minus) shape before
// falling back to integerLiteralValue — so an arithmetic source is
// always named chrono-duration-arithmetic-not-derived, never
// misclassified as chrono-duration-source-not-literal because the
// arithmetic check ran too late or never matched the overloaded-
// operator AST shape at all.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONODURATIONWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONODURATIONWINDOW_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per `.count()` call on a local
/// `std::chrono::duration<Rep, Period>` this unit recognizes. Loc is
/// the `.count()` call's own getBeginLoc(). Emits no diagnostic (the
/// determined path, recorded into RefinedWindows.h's sink) when the
/// duration local was constructed directly from an integer literal
/// with no intervening arithmetic — the singleton window [N, N], N the
/// literal argument, per [time.duration.observer]'s own "returns rep_"
/// clause. Message names the blocking construct:
///   - "undetermined: chrono-duration-arithmetic-not-derived" when the
///     duration's own value came from `+`/`-`/`+=`/`-=` between two
///     durations rather than a bare literal construction.
///   - "undetermined: chrono-duration-source-not-literal" when the
///     constructor argument is not an integer literal (a parameter, a
///     call result, `system_clock::now()`).
void checkChronoDurationWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONODURATIONWINDOW_H
