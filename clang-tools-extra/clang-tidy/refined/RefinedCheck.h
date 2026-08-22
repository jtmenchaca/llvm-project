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
#include <string>

namespace clang::tidy::refined {

/// Reads the IEEE-754 band premises off the translation unit's
/// LangOptions and, when any premise the kernel's binary64 theory
/// relies on is refused, names the flag responsible. Also walks every
/// FunctionDecl body with a counting visitor — the mount point the
/// walk itself grows into; nothing is determined from that walk yet.
/// When the KernelPath option is set, also asks the kernel one real
/// question (kernel_scalar_empty) to prove the seam loads, owns the
/// dylib on its owner thread, and answers in-process.
class RefinedCheck : public ClangTidyCheck {
public:
  RefinedCheck(StringRef Name, ClangTidyContext *Context)
      : ClangTidyCheck(Name, Context),
        KernelPath(Options.get("KernelPath", "")) {}

  void registerMatchers(ast_matchers::MatchFinder *Finder) override;
  void check(const ast_matchers::MatchFinder::MatchResult &Result) override;
  void storeOptions(ClangTidyOptions::OptionMap &Opts) override;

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

  /// Calls into the guarded-divide unit (GuardedDivide.h::
  /// checkGuardedDivides): finds every integer division whose divisor
  /// is a fixed-width signed parameter and determines whether a
  /// dominating `if (divisor == 0) { return ...; }` guard discharges
  /// the division axis's definedness premise, asking the kernel seam
  /// when KernelPath is set. Emits a diagnostic naming the blocking
  /// construct when undetermined; silent when the guard is confirmed
  /// to exclude 0.
  void runGuardedDivideCheck(const FunctionDecl *Function);

  /// Calls into the signed-overflow unit (SignedOverflow.h::
  /// checkSignedOverflows): finds every addition of two fixed-width
  /// signed integer parameters and determines whether the operands'
  /// windows admit a sum outside the addition's own result type
  /// window. Emits a diagnostic naming signed-overflow-on-addition when
  /// the derived window does not fit; silent when it does. No kernel
  /// seam is asked — the fits/doesn't-fit comparison is two int64
  /// comparisons the walk reads locally today.
  void runSignedOverflowCheck(const FunctionDecl *Function);

  /// Calls into the guarded-index unit (GuardedIndex.h::
  /// checkGuardedIndices): finds every subscript of a local fixed-size
  /// array by a fixed-width signed integer parameter and determines
  /// whether the index's window (narrowed by any enclosing if-guard
  /// comparisons) is a subset of the array's valid [0, size-1] window.
  /// Emits a diagnostic naming out-of-bounds-array-index when it is
  /// not; silent when it is.
  void runGuardedIndexCheck(const FunctionDecl *Function);

  /// Calls into the switch-enum-window unit (SwitchEnumWindow.h::
  /// checkSwitchEnumWindows): finds every `switch` over a fixed-width
  /// signed-integer-underlying-type enum parameter with a `default`
  /// arm, derives the enum's underlying-type window (EnumWindow.h::
  /// enumUnderlyingWindow, cpp-pins.md enum.2), and asks the kernel
  /// seam's `kernel_scalar_subset` whether the switch's own case-label
  /// oneOf sits inside that derived window — the premise that licenses
  /// stating the default arm's residual (the derived window minus the
  /// case-label oneOf). Emits a diagnostic naming
  /// enum-underlying-window-not-derived when the enum's underlying
  /// type is not fixed or the kernel does not confirm the containment;
  /// silent when it does.
  void runSwitchEnumWindowCheck(const FunctionDecl *Function);

  /// Calls into the use-after-move unit (UseAfterMove.h::
  /// checkUseAfterMove): finds a single, no-aliasing local
  /// (value-typed, no pointers/fields) moved via `std::move` and then
  /// read again later in the same statement list, and asks the kernel
  /// seam whether the moved-from tag is disjoint from the live state.
  /// Emits a diagnostic naming use-after-move when confirmed, or a
  /// kernel-seam failure reason when Seam is null/not live/does not
  /// answer for a recognized move+use pair.
  void runUseAfterMoveCheck(const FunctionDecl *Function);

  /// Calls into the lock-discipline unit (LockDiscipline.h::
  /// checkLockDiscipline): runs clang's own Thread Safety Analysis over
  /// the function's CFG and relays every fact it reports (mutex not
  /// held, double lock, unmatched unlock, and the other
  /// ThreadSafetyHandler categories) as a diagnostic. No kernel seam is
  /// asked — the fact is fully determined by clang's own
  /// annotation-driven capability analysis, per
  /// findings/resource-and-layout-domains.md §5's ranking, unit 3.
  void runLockDisciplineCheck(const FunctionDecl *Function);

  /// Loads the seam at KernelPath (lazily, once per process per
  /// distinct path, guarded by a mutex in RefinedCheck.cpp) and asks
  /// kernel_scalar_empty over a fixed wire literal. Emits one
  /// diagnostic naming the failing stage if the load or the ask does
  /// not answer; stays quiet otherwise.
  void probeKernelSeam();

  const std::string KernelPath;
};

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDCHECK_H
