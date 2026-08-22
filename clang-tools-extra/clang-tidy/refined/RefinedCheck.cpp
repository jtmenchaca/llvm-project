//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "RefinedCheck.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/ASTMatchers/ASTMatchFinder.h"
#include "clang/Basic/LangOptions.h"

using namespace clang::ast_matchers;

namespace clang::tidy::refined {

namespace {

/// Counts what it visits per FunctionDecl body. This is the mount
/// point the walk grows into; it determines nothing on its own.
class CountingVisitor : public RecursiveASTVisitor<CountingVisitor> {
public:
  unsigned StmtCount = 0;

  bool VisitStmt(Stmt *S) {
    ++StmtCount;
    return true;
  }
};

} // namespace

void RefinedCheck::registerMatchers(MatchFinder *Finder) {
  // One match per TU for the band premises, one match per function
  // body for the counting walk — the premises are a per-TU fact, not
  // a per-function one, so they are read once regardless of how many
  // functions the TU declares.
  Finder->addMatcher(translationUnitDecl().bind("refined-tu"), this);
  Finder->addMatcher(
      functionDecl(hasBody(stmt())).bind("refined-function"), this);
}

void RefinedCheck::check(const MatchFinder::MatchResult &Result) {
  if (Result.Nodes.getNodeAs<TranslationUnitDecl>("refined-tu"))
    checkBandPremises(Result.Context->getLangOpts());

  if (const auto *Function =
          Result.Nodes.getNodeAs<FunctionDecl>("refined-function"))
    countFunctionBody(Function);
}

void RefinedCheck::checkBandPremises(const LangOptions &LangOpts) {
  // The exact condition InitPreprocessor.cpp uses to define
  // __FINITE_MATH_ONLY__ — there is no FiniteMathOnly field in
  // LangOptions, so this is derived, not looked up directly.
  const bool FiniteMathOnly =
      LangOpts.FastMath || (LangOpts.NoHonorInfs && LangOpts.NoHonorNaNs);

  if (LangOpts.FastMath)
    diag("undetermined: -ffast-math refuses the IEEE-754 premise the "
         "kernel's binary64 theory requires");
  else if (LangOpts.UnsafeFPMath)
    diag("undetermined: -funsafe-math-optimizations refuses the "
         "IEEE-754 premise the kernel's binary64 theory requires");
  else if (FiniteMathOnly)
    diag("undetermined: -ffinite-math-only refuses the IEEE-754 "
         "premise the kernel's binary64 theory requires");
}

void RefinedCheck::countFunctionBody(const FunctionDecl *Function) {
  if (!Function->hasBody())
    return;

  CountingVisitor Visitor;
  Visitor.TraverseStmt(Function->getBody());
  // Visitor.StmtCount is where the walk reads its own traversal once
  // it mounts; nothing downstream consumes it yet.
}

} // namespace clang::tidy::refined
