//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The shift unit: arith.6's row, `<<`/`>>` including the UB cases, per
// [expr.shift] (specifications/cpp/source/expressions.tex line
// 7520-7567):
//
//   - "The behavior is undefined [...] if the right operand is
//     negative, or greater than or equal to the width of the promoted
//     left operand" — the SAME count-validity premise for BOTH `<<`
//     and `>>`, read here as a decided fire (not merely
//     undetermined-and-named) whenever the shift count is a
//     compile-time-constant integer literal outside [0, Width-1] —
//     the standard's own words directly decide that shape, the same
//     "clang already computes this, read it" posture PLAN.md's UB-axis
//     section names for other decided facts.
//
//   - "The value of E1 << E2 is the unique value congruent to E1 x 2^E2
//     modulo 2^N" — left shift is NEVER undefined for its VALUE once
//     the count is valid (C++20 retired the old "shifting a negative
//     E1 left is undefined" rule the way this vendored spec's own
//     wording shows: no such clause remains), so a valid-count left
//     shift is a pure modular-window derivation, mirroring arith.2's
//     own congruence-window reasoning.
//
//   - "The value of E1 >> E2 is E1 / 2^E2, rounded towards negative
//     infinity [...] Right-shift on signed integral types is an
//     arithmetic right shift" — a valid-count right shift is floor
//     division by a known power of two, monotonic in E1, so its window
//     is [floor(Lo/2^E2), floor(Hi/2^E2)] directly off the operand's
//     own window with no further arithmetic needed.
//
// Both derivations need a COMPILE-TIME-CONSTANT shift count: an
// unknown E2 leaves both the UB premise and the modular/floor
// arithmetic unreadable (the modulus and the divisor are both 2^E2
// itself), so a non-constant count is named as its own distinct
// blocking construct rather than folded into either the fire or the
// determined-window path.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_SHIFTS_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_SHIFTS_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per BinaryOperator(BO_Shl or
/// BO_Shr) whose LEFT operand is a bare (cast/paren-peeled) fixed-width
/// signed or unsigned integer ParmVarDecl, for three distinct
/// outcomes:
///
///  - a compile-time-constant RIGHT operand outside [0, Width-1]
///    (negative, or >= the left operand's own width): a DECIDED FIRE,
///    "shift-count-out-of-range" — [expr.shift]'s own wording pins
///    this unconditionally, so it is reported as a fire (not merely
///    undetermined) the same way d-ub-axis.cpp's decided rows report.
///
///  - a non-constant RIGHT operand: undetermined, naming
///    "shift-count-not-constant" (neither the UB premise nor the
///    result window can be read without a known count).
///
/// Emits no diagnostic (records the determined window via
/// recordRefinedWindow instead) once the count is a constant inside
/// [0, Width-1]: `<<` records the congruence-modulo-2^Width window
/// IntegralCongruence.h's narrowingCongruenceWindow/
/// unsignedCongruenceWindow derive from the mathematical product
/// E1 x 2^E2 — a tight window when that product already fits the
/// promoted operand's own type (no reduction triggers), or the
/// destination's own full type window when it does not (a sound,
/// DETERMINED, if not always tight, enclosure — never left
/// undetermined); `>>` records the floor-division window. Loc is the
/// shift's own getBeginLoc() in every case.
void checkShifts(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_SHIFTS_H
