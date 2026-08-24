//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The guarded-index unit: the out-of-bounds-array-index analogue of
// GuardedDivide.cpp's division axis, per d-ub-axis.cpp's
// unguarded_index/guarded_index rows. A local fixed-size array's valid
// window is [0, size-1]; an index parameter seeds its own fixed-width
// signed integer window, narrowed by any enclosing if-guard comparisons
// the same WindowNarrowing.h helpers GuardedDivide.cpp reads. When the
// narrowed index window is not a subset of the array's valid window,
// the out-of-bounds axis's definedness premise is undischarged —
// undetermined naming out-of-bounds-array-index. A narrowed window that
// fits inside [0, size-1] determines the subscript defined, and emits no diagnostic,
// mirroring GuardedDivide's satisfied-premise shape.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_GUARDEDINDEX_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_GUARDEDINDEX_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per ArraySubscriptExpr whose
/// BASE (after IgnoreParenImpCasts) is a DeclRefExpr to a local
/// VarDecl of ConstantArrayType, and whose INDEX peels to a
/// fixed-width signed integer ParmVarDecl, but ONLY when the index's
/// window (narrowed by any enclosing if-guard comparisons) is not a
/// subset of the array's valid window [0, size-1]. Loc is the
/// subscript expression's own getBeginLoc(). Emits no diagnostic when the narrowed
/// index window fits inside [0, size-1] (the subscript is determined
/// defined). Message names the blocking construct:
/// "out-of-bounds-array-index" when the index's window is not a
/// subset of the array's valid range.
void checkGuardedIndices(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_GUARDEDINDEX_H
