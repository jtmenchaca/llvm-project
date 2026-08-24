//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The exact-value-set arithmetic unit: arith.3's row, "arithmetic over
// exact-value sets, pointwise, multi-value operands included" —
// applied where C++ already carries a closed exact-value set intrinsic
// to a type: an unscoped enum's own declared enumerator list
// (EnumeratorSet.cpp's own oneOf construct, enum.1's "every enumerator
// is a named constant of the enclosing enumeration type"). An
// enum-typed ParmVarDecl's value is one of EXACTLY its declared
// enumerators — not a window admitting every representable value the
// way a plain int32_t parameter's window does — so `+`/`-`/`*` over
// two such operands admits exactly the pointwise cross-product
// {x op y : x in ValuesA, y in ValuesB}, the same "pointwise dispatcher
// applied over sets" shape arith.3's TS/Python cells cite.
//
// This is a distinct construct from Arithmetic.cpp's own arith.1
// (interval windows over a plain-typed parameter's full representable
// range): a mixed enum/plain-typed operand pair is not this unit's
// shape, since the plain operand carries no CLOSED value set to cross
// with the enum's — that mixed case is left unrecognized here rather
// than approximated.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_EXACTVALUEARITHMETIC_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_EXACTVALUEARITHMETIC_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per BinaryOperator(BO_Add,
/// BO_Sub, or BO_Mul) whose BOTH operands are bare (cast/paren-peeled)
/// DeclRefExprs naming a ParmVarDecl of the SAME unscoped enum type,
/// but ONLY when the pointwise result set would itself overflow
/// int64's own exact-endpoint encoding (the same rare width decline
/// Arithmetic.cpp's mathematicalSumWindow/mathematicalProductWindow
/// take, reached here only for an enum whose declared values are
/// themselves near int64's own range). Loc is the operator's own
/// getBeginLoc(); Message names
/// "exact-value-arithmetic-precision-not-derived" for that decline.
///
/// Emits no diagnostic (records the determined result set via
/// recordRefinedWindow's own enclosing-window form instead) once both
/// operands' declared enumerator lists are read: the pointwise
/// cross-product {x op y : x in Enum's values, y in Enum's values} is
/// computed directly (no kernel ask needed — a finite pointwise
/// enumeration over two closed, already-known lists is decidable
/// without asking the kernel anything), and its own [min, max] hull is
/// the interval SignedWindow the position store's window sink can
/// hold; the exact set itself (which may have gaps a plain interval
/// does not state) is not spelled by RefinedWindow's own SignedWindow
/// member, only its enclosing hull — the same "the store carries only
/// what a plain window can say soundly" posture GuardedDivide.cpp's
/// own determined-path comment states for its difference-form fact.
void checkExactValueArithmetic(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_EXACTVALUEARITHMETIC_H
