//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "EnumWindow.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"

namespace clang::tidy::refined {

std::optional<SignedWindow>
enumUnderlyingWindow(clang::ASTContext &Context, const clang::EnumDecl &Enum) {
  // enum.5's minimal-width-M rule is scoped to UNSCOPED enums with no
  // fixed underlying type — isFixed() is false only for that shape.
  // Every fixed case (every scoped enum, and any unscoped enum with an
  // explicit enum-base) is enum.2's rule instead: the fixed type's own
  // window, read below. The unfixed shape is declined here, not
  // computed, since no member for enum.5's own rule exists yet.
  if (!Enum.isFixed())
    return std::nullopt;

  clang::QualType Underlying = Enum.getIntegerType();
  if (Underlying.isNull())
    return std::nullopt;

  return signedIntegerWindow(Context, Underlying);
}

} // namespace clang::tidy::refined
