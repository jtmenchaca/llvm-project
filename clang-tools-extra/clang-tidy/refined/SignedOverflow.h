//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The signed-overflow-on-addition unit: the same shape GuardedDivide.cpp
// reads for the division axis, applied to the arithmetic-overflow axis
// per d-ub-axis.cpp's unguarded_sum row and a-plain-types.cpp's
// narrow_sum row. Each operand's window is read by trying signedParam
// first (a bare fixed-width signed integer parameter, unguarded_sum's
// shape) and, when that declines, trying WindowNarrowing.h's
// localVarWindowAtUse (a local VarDecl narrowed by its own
// declaration/assignments, narrow_sum's shape: `b` seeded at 0, joined
// with a guarded reassignment to 1, deriving [0, 1]) — one sum path
// (derivedSumWindow) reached through either operand reader. The
// derived window their sum admits is [LoA+LoB, HiA+HiB]. When that
// derived window is not a subset of the result type's own window, the
// standard leaves the addition undefined (signed integer overflow is
// UB, not a defined wraparound) — the walk cannot state a result window
// for such a call shape at all, so it reports undetermined naming
// signed-overflow-on-addition. A derived window that DOES fit inside
// the result type's window determines the addition defined, and emits no diagnostic,
// mirroring GuardedDivide's satisfied-premise shape.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_SIGNEDOVERFLOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_SIGNEDOVERFLOW_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per BinaryOperator(BO_Add) whose
/// BOTH operands are DeclRefExprs naming either a fixed-width signed
/// integer ParmVarDecl, or a fixed-width signed integer local VarDecl
/// whose window WindowNarrowing.h's localVarWindowAtUse can derive
/// (straight-line declaration/assignments plus a single level of
/// if-branching — see that function's own doc comment for its exact
/// admitted shapes and declines), but ONLY when the operands' windows
/// admit a sum outside the addition's own result type window. Loc is
/// the addition's own getBeginLoc(). Emits no diagnostic when the
/// derived sum window fits inside the result type's window (the
/// addition is determined defined), when either operand's width
/// exceeds 32 bits (the int64 arithmetic computing the derived window
/// would itself need checking, which this unit declines rather than
/// approximating), or when either operand is neither a recognized
/// parameter nor a local VarDecl whose window localVarWindowAtUse
/// derives (a call result, a field access, a loop-carried or
/// address-taken local, ...). Message names the blocking construct:
/// "signed-overflow-on-addition" when the operands' windows admit a
/// sum outside the result type's window.
void checkSignedOverflows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_SIGNEDOVERFLOW_H
