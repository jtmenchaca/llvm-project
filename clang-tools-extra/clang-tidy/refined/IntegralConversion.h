//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The integer-conversion unit: g-conversions.cpp's three designed
// undetermined rows (conv.1's narrowing congruence, arith.2's unsigned
// wrap, conv.2's usual-arithmetic-conversions rank ladder), plus its
// two designed-fit rows (a pure widening conv.1 conversion; conv.1's
// named bool-source special case) read at the SAME sites this unit
// visits. cpp-pins.md's conv.1/conv.2/arith.2 rows are the elected
// rules; every verdict below cites the row it reads.
//
// This is the naming + recognition rung, not the derivation rung: the
// three undetermined rows recognize their shape and report the exact
// blocking-construct name cpp-pins.md's row states is still missing
// (the congruent-mod-2^N conversion member, the width-parameterized
// wrap member, and the rank-ladder selection rule), rather than
// deriving the narrowed/wrapped/converted window itself. The two fit
// rows ARE decidable now — a widening conversion's congruence is the
// identity (conv.1's own text: "the value is unchanged" shape,
// trivially satisfied for a strictly wider destination), and a
// bool-sourced conversion rides conv.1's own two-element {0,1} special
// case directly off the boolean sort, needing no congruence machinery
// at all — so both are DERIVED and stay silent, recordRefinedWindow'd
// the same way SignedOverflow.cpp/GuardedIndex.cpp record their own
// determined windows on the no-diagnostic path.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_INTEGRALCONVERSION_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_INTEGRALCONVERSION_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per recognized integer
/// conversion or mixed-signedness arithmetic site inside Function's
/// body, but ONLY for the three shapes this unit cannot yet derive a
/// result window for:
///
///   - CXXStaticCastExpr narrowing a fixed-width signed integer
///     ParmVarDecl to a fixed-width signed integer destination type of
///     STRICTLY NARROWER width (conv.1's congruent-mod-2^N rule, not
///     yet a computable member for an arbitrary source window): Loc is
///     the cast's own getBeginLoc(), Message names
///     "integral-conversion-congruence-not-derived".
///
///   - BinaryOperator(BO_Sub) whose both operands are fixed-width
///     UNSIGNED integer ParmVarDecls of the same width (arith.2's
///     modulo-2^N wrap rule, not yet a computable member
///     parameterized to unsigned's own width): Loc is the
///     subtraction's own getBeginLoc(), Message names
///     "unsigned-wrap-window-not-derived".
///
///   - BinaryOperator(BO_Add) whose operands are ONE fixed-width
///     signed and ONE fixed-width unsigned integer ParmVarDecl, both
///     32-bit-or-narrower (conv.2's usual-arithmetic-conversions rank
///     ladder, not yet a built selection rule): Loc is the addition's
///     own getBeginLoc(), Message names
///     "usual-arithmetic-conversions-rank-ladder-not-built".
///
/// Emits no diagnostic for the two designed-fit shapes this unit CAN
/// derive today (recordRefinedWindow'd instead, mirroring
/// SignedOverflow.cpp/GuardedIndex.cpp's satisfied-premise shape):
///
///   - CXXStaticCastExpr widening a fixed-width signed integer
///     ParmVarDecl to a fixed-width signed integer destination of
///     equal-or-wider width — the source's own window IS the
///     destination's window unchanged (conv.1's congruence is the
///     identity once no modulus reduction is needed).
///
///   - CXXStaticCastExpr whose source is a bool ParmVarDecl and whose
///     destination is a fixed-width signed integer type — the
///     destination's window is the two-element {0, 1} set (conv.1's
///     named bool-source case), read directly off the boolean sort.
void checkIntegralConversions(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_INTEGRALCONVERSION_H
