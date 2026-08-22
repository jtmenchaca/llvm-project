//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The RefinedTS/RefinedCpp mount point: a clang-tidy check that runs
// under both clangd (live) and standalone clang-tidy (batch) with no
// duplicated analysis, per packages/cpp/PLAN.md. This is the mount
// skeleton only — the walk that determines refinement facts is not
// wired in yet.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDCHECK_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDCHECK_H

#include "../ClangTidyCheck.h"

namespace clang::tidy::refined {

/// Reads the IEEE-754 band premises off the translation unit's
/// LangOptions and, when any premise the kernel's binary64 theory
/// relies on is refused, names the flag responsible. Also walks every
/// FunctionDecl body with a counting visitor — the mount point the
/// walk itself grows into; nothing is determined from that walk yet.
class RefinedCheck : public ClangTidyCheck {
public:
  RefinedCheck(StringRef Name, ClangTidyContext *Context)
      : ClangTidyCheck(Name, Context) {}

  void registerMatchers(ast_matchers::MatchFinder *Finder) override;
  void check(const ast_matchers::MatchFinder::MatchResult &Result) override;

private:
  /// Reads FastMath/UnsafeFPMath/NoHonorNaNs/NoHonorInfs off LangOpts
  /// and emits one diagnostic per refused IEEE premise. The
  /// finite-math condition is FastMath || (NoHonorInfs && NoHonorNaNs),
  /// the exact expression InitPreprocessor.cpp uses for
  /// __FINITE_MATH_ONLY__ (LangOptions has no FiniteMathOnly field).
  void checkBandPremises(const LangOptions &LangOpts);

  /// Traverses every FunctionDecl body with a stub visitor that counts
  /// what it visits. Determines nothing; the walk mounts here later.
  void countFunctionBody(const FunctionDecl *Function);
};

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDCHECK_H
