//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The function-value-recognition unit: surface.b's own restatement of
// a-statements.ts's functionValuedLocal row ("a function value is
// never an Age") for C++'s no-notation surface — "a function pointer's
// own bit pattern is never a scalar WINDOW." A function pointer names
// a callable entity, not a member of any scalar sort this checker
// tracks (int32_t's window, a boolean sort, an enum's oneOf, ...);
// there is no scalar set a function's address belongs to, so a
// construct that reads a function pointer's VALUE as if it were an
// arbitrary integer (an explicit cast from a function-pointer type to
// an integer type — [expr.reinterpret.cast]/[expr.static.cast]/
// [expr.cast], the only standard-permitted way to obtain an integer
// FROM a function pointer's own bit pattern at all, and itself
// implementation-defined whether it is even meaningful per
// [expr.reinterpret.cast]'s own text) is undetermined, named, rather
// than silently read as if the resulting integer carried a window.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_FUNCTIONVALUERECOGNITION_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_FUNCTIONVALUERECOGNITION_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per ExplicitCastExpr (a
/// static_cast, reinterpret_cast, or C-style cast — ExplicitCastExpr
/// is their shared base, the same base EnumeratorSet.cpp's own
/// VisitExplicitCastExpr reads for a different target type) whose
/// OPERAND's type (after IgnoreParenImpCasts) is a function pointer
/// (QualType::getAs<PointerType>() to a FunctionProtoType/
/// FunctionNoProtoType) and whose own RESULT type is an integer type —
/// the shape that reads a function's address as if it were a plain
/// scalar. Loc is the cast expression's own getBeginLoc(). Message is
/// exactly "undetermined: function-value-not-a-scalar-window". Emits
/// no diagnostic for any other cast shape (a function pointer cast to
/// another pointer type, an ordinary integer-to-integer cast, ...).
void checkFunctionValueRecognition(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_FUNCTIONVALUERECOGNITION_H
