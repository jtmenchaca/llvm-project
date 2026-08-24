//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLNAMES_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLNAMES_H

#include "clang/AST/Decl.h"
#include "llvm/ADT/StringRef.h"

namespace clang::tidy::refined {

/// The plain identifier a declaration is named by, or an empty
/// StringRef when the declaration's name is not a simple identifier
/// (operator=, operator bool, a constructor/destructor, a literal
/// operator). NamedDecl::getName() asserts on every one of those —
/// measured on e-lifetime.cpp's `y = std::move(x);`, whose operator=
/// call is a CallExpr like any other — so every unit that compares a
/// callee's or method's name reads it through this helper instead.
inline llvm::StringRef simpleName(const clang::NamedDecl *Decl) {
  if (!Decl)
    return llvm::StringRef();
  const clang::IdentifierInfo *Id = Decl->getIdentifier();
  return Id ? Id->getName() : llvm::StringRef();
}

} // namespace clang::tidy::refined

#endif
