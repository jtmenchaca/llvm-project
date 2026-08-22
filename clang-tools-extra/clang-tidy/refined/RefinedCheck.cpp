//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "RefinedCheck.h"
#include "GuardedDivide.h"
#include "GuardedIndex.h"
#include "KernelSeam.h"
#include "LockDiscipline.h"
#include "SignedOverflow.h"
#include "SwitchEnumWindow.h"
#include "UseAfterMove.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/ASTMatchers/ASTMatchFinder.h"
#include "clang/Basic/LangOptions.h"
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <unordered_map>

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

/// The one-tuple emptiness question, lifted verbatim from the `impossible`
/// wire literal in
/// refined-ts-go/internal/refinedts/kernelbridge/instantiate_kernel_test.go
/// (TestEmptinessOnTheOneTupleLayer): z.intersection(z.number().max(5),
/// z.number().min(10)) — the empty set, so the answer's "empty" field is
/// true whenever the kernel decides it correctly.
const char *const ProbeWire =
    R"({"forms":[{"form":"atMost","a":{"num":5,"exp":0}},)"
    R"({"form":"atLeast","a":{"num":10,"exp":0}}]})";

/// One KernelSeam per distinct KernelPath, shared across every
/// RefinedCheck instance and translation unit in the process — a
/// fresh ClangTidyCheck is constructed per TU, but the owner thread
/// and its dlopen'd dylib are process-lifetime state, the same
/// sharing contract kernelbridge.LoadKernel keeps for the Go bridge's
/// callers. Guarded by SeamsMutex; built lazily on first use.
std::mutex SeamsMutex;
std::unordered_map<std::string, std::unique_ptr<KernelSeam>> Seams;

/// Returns the seam for Path, constructing it under SeamsMutex the
/// first time this process asks for that path.
KernelSeam &seamForPath(const std::string &Path) {
  std::lock_guard<std::mutex> Lock(SeamsMutex);
  auto It = Seams.find(Path);
  if (It == Seams.end())
    It = Seams.emplace(Path, std::make_unique<KernelSeam>(Path)).first;
  return *It->second;
}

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
  if (Result.Nodes.getNodeAs<TranslationUnitDecl>("refined-tu")) {
    checkBandPremises(Result.Context->getLangOpts());
    probeKernelSeam();
  }

  if (const auto *Function =
          Result.Nodes.getNodeAs<FunctionDecl>("refined-function")) {
    countFunctionBody(Function);
    runGuardedDivideCheck(Function);
    runSignedOverflowCheck(Function);
    runGuardedIndexCheck(Function);
    runSwitchEnumWindowCheck(Function);
    runUseAfterMoveCheck(Function);
    runLockDisciplineCheck(Function);
  }
}

void RefinedCheck::storeOptions(ClangTidyOptions::OptionMap &Opts) {
  Options.store(Opts, "KernelPath", KernelPath);
}

void RefinedCheck::checkBandPremises(const LangOptions &LangOpts) {
  // The exact condition InitPreprocessor.cpp uses to define
  // __FINITE_MATH_ONLY__ — there is no FiniteMathOnly field in
  // LangOptions, so this is derived, not looked up directly.
  const bool FiniteMathOnly =
      LangOpts.FastMath || (LangOpts.NoHonorInfs && LangOpts.NoHonorNaNs);

  // These three diag() calls stay in the locationless
  // diag(StringRef, Level) form deliberately: the fact is a per-TU
  // compiler-flag premise (-ffast-math and relatives), not tied to any
  // single expression or statement, so there is no SourceLocation that
  // would be more correct than another.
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

void RefinedCheck::probeKernelSeam() {
  // Empty/unset KernelPath: the seam never loads, and the check
  // behaves exactly as it did before this option existed.
  if (KernelPath.empty())
    return;

  // Locationless diag() here too: this is a per-TU seam-liveness probe
  // against a fixed wire literal, not a fact about any expression or
  // statement in the translation unit, so there is no SourceLocation
  // to attach.
  KernelSeam &Seam = seamForPath(KernelPath);
  if (!Seam.IsLive()) {
    diag("undetermined: the kernel seam did not answer (the library did "
         "not load / the symbol table is incomplete / initialization "
         "failed)");
    return;
  }

  std::optional<std::string> Answer =
      Seam.Ask1("kernel_scalar_empty", ProbeWire);
  if (!Answer)
    diag("undetermined: the kernel seam did not answer (the question "
         "returned nothing)");
}

void RefinedCheck::runGuardedDivideCheck(const FunctionDecl *Function) {
  // Empty/unset KernelPath: the same no-seam-loaded posture
  // probeKernelSeam takes. The guard search below still runs
  // (division rows with no guard at all are undetermined regardless
  // of whether a seam is configured); only the guard-confirmed row
  // needs the seam to determine anything.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkGuardedDivides(Function, Seam,
                       [this](SourceLocation Loc, StringRef Message) {
                         diag(Loc, Message);
                       });
}

void RefinedCheck::runSignedOverflowCheck(const FunctionDecl *Function) {
  checkSignedOverflows(Function,
                       [this](SourceLocation Loc, StringRef Message) {
                         diag(Loc, Message);
                       });
}

void RefinedCheck::runGuardedIndexCheck(const FunctionDecl *Function) {
  checkGuardedIndices(Function,
                      [this](SourceLocation Loc, StringRef Message) {
                        diag(Loc, Message);
                      });
}

void RefinedCheck::runSwitchEnumWindowCheck(const FunctionDecl *Function) {
  // Same no-seam-loaded posture as runGuardedDivideCheck: the switch
  // recognition and the enum-underlying-window derivation both run
  // without a seam configured, but confirming the case-label oneOf
  // sits inside the derived window needs the seam, so every recognized
  // switch reports undetermined until KernelPath is set.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkSwitchEnumWindows(Function, Seam,
                        [this](SourceLocation Loc, StringRef Message) {
                          diag(Loc, Message);
                        });
}

void RefinedCheck::runUseAfterMoveCheck(const FunctionDecl *Function) {
  // Same no-seam-loaded posture as runGuardedDivideCheck: the move+use
  // recognition below still runs without a seam configured, but no row
  // can be determined either way without asking the kernel whether the
  // moved-from tag is forbidden, so every recognized pair reports
  // undetermined until KernelPath is set.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkUseAfterMove(Function, Seam,
                     [this](SourceLocation Loc, StringRef Message) {
                       diag(Loc, Message);
                     });
}

void RefinedCheck::runLockDisciplineCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here at all: clang's own Thread Safety
  // Analysis fully determines every fact this unit relays, so this
  // runs identically whether or not KernelPath is set.
  checkLockDiscipline(Function, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, Message);
  });
}

} // namespace clang::tidy::refined
