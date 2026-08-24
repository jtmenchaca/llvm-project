//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The bitwise-window unit: arith.5's row, `&`/`|`/`^` windows over
// fixed-width UNSIGNED integer parameters (the sort this unit's
// interval derivation is sound over — see below for why signed/
// two's-complement operands are declined rather than approximated).
// [expr.bit.and] (specifications/cpp/source/expressions.tex line
// 7959-7983), [expr.xor] (line 7985-8009), and [expr.or] (line
// 8011-8034) each define the result bit-for-bit off the operands' own
// base-2 representation — never undefined behavior for any operand
// value, unlike the arithmetic operators — so every row here is a pure
// window-derivation question, with no UB premise to discharge first.
//
// The derivation is the standard bound abstract interpreters use for
// an UNSIGNED bitwise op over two intervals (both operands read as
// nonnegative windows, since [basic.fundamental]'s pure-binary
// unsigned representation is what [expr.bit.and]/[expr.xor]/[expr.or]'s
// own "base-2 representation" wording rests on):
//
//   AND: every result bit needs BOTH operand bits set, so the result
//   can never exceed the smaller operand's own upper bound bit-for-bit
//   — [0, min(HiA, HiB)] is a sound (if not always tight) enclosure.
//
//   OR/XOR: every result bit can be set whenever EITHER operand's
//   upper bound has that bit reachable, so the result's own highest
//   possible bit is bounded by the smallest power of two exceeding
//   both operands' own highest bound — [0, nextPow2(max(HiA,HiB))-1]
//   (nextPow2 read as "one past the highest bit either Hi could ever
//   set") is the sound enclosure for both OR and XOR alike.
//
// A signed operand's own two's-complement top bit is a SIGN bit, not
// an ordinary value bit the base-2 coefficient reading above applies
// to uniformly across the window — deriving a sound bound there needs
// the width-aware two's-complement bit-pattern reasoning arith.8/
// bits.1 own, not this unit's plain-window arithmetic, so a signed
// operand is declined here rather than silently reusing the unsigned
// derivation over a representation it was not proven sound for.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_BITWISE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_BITWISE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per BinaryOperator(BO_And,
/// BO_Or, or BO_Xor) whose both operands are bare (cast/paren-peeled)
/// fixed-width UNSIGNED integer ParmVarDecls, but ONLY when the
/// derived window would itself exceed int64's own exact-endpoint
/// encoding (an operand width near 64 bits) — names
/// "bitwise-window-precision-not-derived". A signed operand, or any
/// operand that is not a bare fixed-width unsigned integer parameter,
/// is left unrecognized entirely (not reported at all): this unit's
/// floor is the unsigned, base-2-coefficient shape [expr.bit.and]/
/// [expr.xor]/[expr.or]'s own wording is stated over, per this file's
/// own doc comment.
///
/// Emits no diagnostic (records the determined window via
/// recordRefinedWindow instead) for every recognized site: AND is
/// [0, min(HiA, HiB)]; OR and XOR are both [0, nextPow2(max(HiA,
/// HiB))-1] — see this file's own doc comment for the derivation each
/// bound rests on.
void checkBitwiseWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_BITWISE_H
