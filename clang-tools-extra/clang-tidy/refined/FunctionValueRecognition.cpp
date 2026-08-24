//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "FunctionValueRecognition.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <vector>

namespace clang::tidy::refined {

namespace {

class FunctionValueCastCollector
    : public clang::RecursiveASTVisitor<FunctionValueCastCollector> {
public:
  bool VisitExplicitCastExpr(clang::ExplicitCastExpr *Cast) {
    if (!Cast->getType()->isIntegerType())
      return true;
    const clang::Expr *Operand = Cast->getSubExpr()->IgnoreParenImpCasts();
    if (!Operand->getType()->isFunctionPointerType())
      return true;
    Casts.push_back(Cast);
    return true;
  }

  std::vector<const clang::ExplicitCastExpr *> Casts;
};

} // namespace

void checkFunctionValueRecognition(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  FunctionValueCastCollector Collector;
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));

  for (const clang::ExplicitCastExpr *Cast : Collector.Casts) {
    Report(Cast->getBeginLoc(),
           "undetermined: function-value-not-a-scalar-window");
  }
}

} // namespace clang::tidy::refined
