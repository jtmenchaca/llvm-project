//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The arithmetic-result-window unit: arith.1's `+`/`-`/`*` proved
// integer result windows over the MATHEMATICAL (unbounded-precision)
// sum/difference/product — separate from SignedOverflow.cpp's own
// question, which is whether that mathematical result still fits
// inside the operator's own fixed-width result type (the UB premise).
// This unit answers a narrower, always-decidable question first: given
// two operand windows, what is the exact window the pure arithmetic
// admits, with no reference to any destination width at all. arith.1's
// row states both integer windows (this file) and double windows
// (FloatPremise.cpp's derivedAdditionWindow/derivedSubtractionWindow/
// derivedMultiplicationWindow, already landed for +/-/*; division still
// needs the divisor-excludes-zero premise, arith.4's own row) — this
// file is the integer half, plus arith.3's exact-value-set pointwise
// application and arith.2's remainder sign rule.
//
// Every window here is int64: the same bound WindowNarrowing.h's
// SignedWindow itself takes (widths up to 64 bits, exact int64
// endpoints) — an operand window wider than that is declined the same
// way SignedOverflow.cpp declines it, rather than approximated at a
// precision this file does not carry.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_ARITHMETIC_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_ARITHMETIC_H

#include "WindowNarrowing.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <cstdint>
#include <functional>
#include <optional>
#include <vector>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// The mathematical (unbounded-precision) window `A + B` admits —
/// [A.Lo+B.Lo, A.Hi+B.Hi] — computed in int64. Declines (returns
/// std::nullopt) when either endpoint's sum would itself overflow
/// int64, the same width-guard posture SignedOverflow.cpp's
/// isNarrowEnoughForInt64Sum takes at its own call site: this member
/// is sound only where an int64 sum of the two operand windows cannot
/// itself overflow, which the caller confirms by construction (both
/// operands 32-bit-or-narrower fixed-width windows) before calling.
std::optional<SignedWindow> mathematicalSumWindow(const SignedWindow &A,
                                                   const SignedWindow &B);

/// The mathematical window `A - B` admits — [A.Lo-B.Hi, A.Hi-B.Lo].
/// Same int64-overflow decline posture as mathematicalSumWindow.
std::optional<SignedWindow>
mathematicalDifferenceWindow(const SignedWindow &A, const SignedWindow &B);

/// The mathematical window `A * B` admits — the four-corner rule (not
/// monotone over intervals that may straddle zero): the min and max of
/// A.Lo*B.Lo, A.Lo*B.Hi, A.Hi*B.Lo, A.Hi*B.Hi. Declines when any corner
/// product would overflow int64.
std::optional<SignedWindow>
mathematicalProductWindow(const SignedWindow &A, const SignedWindow &B);

/// One operand's window at a `+`/`-`/`*` site: a bare fixed-width
/// signed integer ParmVarDecl (signedParam), or a fixed-width signed
/// integer local VarDecl whose window WindowNarrowing.h's
/// localVarWindowAtUse derives — the same two-shape union
/// SignedOverflow.cpp's operandWindow already reads, exposed here
/// (rather than duplicated) so this unit's arith.1/arith.3 sites and
/// SignedOverflow.cpp's own UB-premise site read one operand shape.
std::optional<SignedWindow>
arithmeticOperandWindow(clang::ASTContext &Context,
                        const clang::CompoundStmt &Body,
                        const clang::Expr *Operand);

/// Report(Loc, Message) is called once per BinaryOperator(BO_Add,
/// BO_Sub, or BO_Mul) whose both operands read a SignedWindow via
/// arithmeticOperandWindow, but ONLY when the mathematical result
/// window cannot itself be derived (an int64-overflow decline on the
/// window arithmetic — see mathematicalSumWindow's own doc comment;
/// this is a distinct, rarer decline than SignedOverflow.cpp's own
/// destination-width UB check, and only fires for operand windows wide
/// enough that even the unbounded-precision result window's own int64
/// encoding is not exact). Every site whose mathematical window IS
/// derivable records that window via recordRefinedWindow and reports
/// nothing — arith.1's row is the mathematical window regardless of
/// whether SignedOverflow.cpp separately reports the same site as a
/// destination-width UB risk; the two units answer different
/// questions about the same expression and both run over it.
/// Message names "arithmetic-window-precision-not-derived" for the
/// int64-overflow decline.
void checkArithmeticWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_ARITHMETIC_H
