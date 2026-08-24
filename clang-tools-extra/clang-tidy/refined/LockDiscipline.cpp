//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "LockDiscipline.h"
#include "clang/AST/Decl.h"
#include "clang/Analysis/AnalysisDeclContext.h"
#include "clang/Analysis/Analyses/ThreadSafety.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <string>

namespace clang::tidy::refined {

namespace {

/// Relays every fact clang's ThreadSafetyAnalyzer reports through
/// Report, one plain-words message per handler call — the same
/// "message names the blocking (or, here, fully-determined-violating)
/// construct" shape GuardedDivide/UseAfterMove report through, but
/// with no kernel seam involved: clang's own capability analysis
/// (FactEntry/FactSet joined at CFG merges, resource-and-layout-
/// domains.md §3) has already decided the fact.
class RelayHandler : public threadSafety::ThreadSafetyHandler {
public:
  RelayHandler(const std::function<void(SourceLocation, llvm::StringRef)> &Report,
               SourceLocation FunctionLoc)
      : Report(Report), FunctionLoc(FunctionLoc) {}

  void handleInvalidLockExp(SourceLocation Loc) override {
    Report(anchored(Loc),
           "lock-discipline: a lock expression did not resolve to a "
           "lockable object (clang's capability analysis could not "
           "identify what the annotation names)");
  }

  void handleDoubleLock(StringRef Kind, Name LockName, SourceLocation,
                        SourceLocation LocDoubleLock) override {
    // LocDoubleLock — the second (redundant) lock expression — is the
    // violation site; LocLocked is the earlier, already-valid acquire.
    Report(anchored(LocDoubleLock),
           ("lock-discipline: '" + LockName + "' (" + Kind +
            ") is acquired while already held (double lock)")
               .str());
  }

  void handleUnmatchedUnlock(StringRef Kind, Name LockName, SourceLocation Loc,
                             SourceLocation) override {
    Report(anchored(Loc),
           ("lock-discipline: '" + LockName + "' (" + Kind +
            ") is released with no prior matching acquire")
               .str());
  }

  void handleIncorrectUnlockKind(StringRef Kind, Name LockName,
                                 threadSafety::LockKind,
                                 threadSafety::LockKind, SourceLocation,
                                 SourceLocation LocUnlock) override {
    // LocUnlock is the offending release; LocLocked is the earlier,
    // correctly-kinded acquire.
    Report(anchored(LocUnlock),
           ("lock-discipline: '" + LockName + "' (" + Kind +
            ") is released with the wrong lock kind (shared/exclusive "
            "mismatch)")
               .str());
  }

  void handleMutexNotHeld(StringRef Kind, const NamedDecl *D,
                          threadSafety::ProtectedOperationKind POK,
                          Name LockName, threadSafety::LockKind,
                          SourceLocation Loc, Name *) override {
    std::string Target = D ? D->getNameAsString() : "<unknown>";
    std::string Operation =
        POK == threadSafety::POK_VarAccess
            ? "accessing"
            : POK == threadSafety::POK_VarDereference ? "dereferencing"
                                                        : "calling";
    Report(anchored(Loc), "lock-discipline: " + Operation + " '" + Target +
                          "' requires '" + LockName.str() + "' (" +
                          Kind.str() + ") which is not held here");
  }

  void handleNoMutexHeld(const NamedDecl *D,
                         threadSafety::ProtectedOperationKind POK,
                         threadSafety::AccessKind, SourceLocation Loc) override {
    std::string Target = D ? D->getNameAsString() : "<unknown>";
    std::string Operation =
        POK == threadSafety::POK_VarAccess
            ? "accessing"
            : POK == threadSafety::POK_VarDereference ? "dereferencing"
                                                        : "calling";
    Report(anchored(Loc), "lock-discipline: " + Operation + " '" + Target +
                          "' requires a capability, and none is held at "
                          "this program point");
  }

  void handleExclusiveAndShared(StringRef Kind, Name LockName,
                                SourceLocation Loc, SourceLocation) override {
    Report(anchored(Loc),
           ("lock-discipline: '" + LockName + "' (" + Kind +
            ") is held exclusively on one control-flow arm and shared "
            "on another")
               .str());
  }

  void handleMutexHeldEndOfScope(StringRef Kind, Name LockName,
                                 SourceLocation LocLocked,
                                 SourceLocation LocEndOfScope,
                                 threadSafety::LockErrorKind,
                                 bool) override {
    // LocEndOfScope — where the mismatch is actually observed — is the
    // violation site. The analysis reports some scope exits with no
    // location; the still-held acquire is the nearest real construct
    // then, and the function's own name is the last resort.
    Report(anchored(LocEndOfScope.isValid() ? LocEndOfScope : LocLocked),
           ("lock-discipline: '" + LockName + "' (" + Kind +
            ") is not consistently held/released across every "
            "control-flow path")
               .str());
  }

private:
  /// The analysis reports some facts (end-of-scope removals among
  /// them) with no concrete location; the diagnostic engine requires a
  /// valid one, so those anchor to the function's own name instead of
  /// being dropped.
  SourceLocation anchored(SourceLocation Loc) const {
    return Loc.isValid() ? Loc : FunctionLoc;
  }

  const std::function<void(SourceLocation, llvm::StringRef)> &Report;
  SourceLocation FunctionLoc;
};

} // namespace

void checkLockDiscipline(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  // A fresh AnalysisDeclContextManager per call: RefinedCheck walks one
  // FunctionDecl at a time (the same per-function mount point
  // GuardedDivide/UseAfterMove use), and this analysis is
  // intraprocedural — no state needs to survive past one function's
  // CFG, so nothing is cached across calls the way KernelSeam's
  // process-lifetime owner thread is.
  clang::AnalysisDeclContextManager Manager(Function->getASTContext());
  clang::AnalysisDeclContext *Context = Manager.getContext(Function);

  RelayHandler Handler(Report, Function->getLocation());
  threadSafety::BeforeSet *Cache = nullptr;
  threadSafety::runThreadSafetyAnalysis(*Context, Handler, &Cache);
  threadSafety::threadSafetyCleanup(Cache);
}

} // namespace clang::tidy::refined
