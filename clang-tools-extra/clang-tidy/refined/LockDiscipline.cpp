//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "LockDiscipline.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "clang/Analysis/AnalysisDeclContext.h"
#include "clang/Analysis/Analyses/ThreadSafety.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <functional>
#include <set>
#include <string>

namespace clang::tidy::refined {

namespace {

/// Peels casts/parens down to a DeclRefExpr naming a ValueDecl, or
/// nullptr.
const clang::ValueDecl *asDeclRefTarget(const clang::Expr *E) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      E->IgnoreParenImpCasts());
  return Ref ? Ref->getDecl() : nullptr;
}

/// True when S, peeled to an Expr, is a plain `Name.MethodName();`
/// call — returns the receiver's own ValueDecl, or nullptr for any
/// other statement shape (not a call, not this method, no plain
/// DeclRefExpr receiver). `m.lock();`/`m.unlock();` are both read this
/// way, matching on the method NAME rather than a fully-qualified
/// std::mutex lookup (the same "read the value a set rides on"
/// posture the rest of this unit's siblings take for a named
/// construct, mirroring UseAfterMove.cpp's own moveArgumentIfNamesVar
/// identifier match). A bare `Expr` overload (below) reads the same
/// shape for an if-CONDITION position (`if (m.try_lock())`) rather
/// than a top-level statement.
const clang::ValueDecl *plainMethodCallReceiver(const clang::Stmt *S,
                                                llvm::StringRef MethodName) {
  const auto *Expr = clang::dyn_cast<clang::Expr>(S);
  return Expr ? plainMethodCallReceiver(Expr, MethodName) : nullptr;
}
const clang::ValueDecl *plainMethodCallReceiver(const clang::Expr *E,
                                                llvm::StringRef MethodName) {
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      E->IgnoreParenImpCasts());
  if (!Call)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !Method->getIdentifier() ||
      Method->getIdentifier()->getName() != MethodName)
    return nullptr;
  return asDeclRefTarget(Call->getImplicitObjectArgument());
}

/// Every mutex ValueDecl this function's own straight-line top-level
/// statement list shows UNCONDITIONALLY locked (a plain `m.lock();`,
/// no intervening `m.unlock();`) before a LATER `if (m.try_lock())` —
/// the C4.dead construct: try_lock()'s own \ensures clause
/// ([thread.mutex.requirements.mutex]) says it acquires the mutex only
/// on a true return, but m is already held by THIS thread at that
/// point, so a non-recursive std::mutex's try_lock() cannot actually
/// return true here (a second lock attempt by the same thread on a
/// non-recursive mutex is specified to deadlock or fail, never
/// silently re-acquire) — the annotation-driven capability analysis
/// still models BOTH branches, though, and the "acquire on true"
/// shape it assumes for the (here, unreachable) true branch is what
/// produces the double-lock/inconsistent-release cascade this
/// recognizer exists to suppress. Scope: straight-line only, mirroring
/// every other unit's own non-general-dominance cut — a lock() inside
/// a branch or loop is not read as "unconditionally held" here.
std::set<const clang::ValueDecl *>
deadTryLockMutexes(const clang::CompoundStmt &Body) {
  std::set<const clang::ValueDecl *> Locked;
  std::set<const clang::ValueDecl *> Dead;
  for (const clang::Stmt *S : Body.body()) {
    for (auto It = Locked.begin(); It != Locked.end();) {
      if (plainMethodCallReceiver(S, "unlock") == *It)
        It = Locked.erase(It);
      else
        ++It;
    }
    if (const clang::ValueDecl *MutexVar = plainMethodCallReceiver(S, "lock"))
      Locked.insert(MutexVar);
    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      const clang::ValueDecl *MutexVar =
          plainMethodCallReceiver(If->getCond(), "try_lock");
      if (MutexVar && Locked.count(MutexVar))
        Dead.insert(MutexVar);
    }
  }
  return Dead;
}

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
               SourceLocation FunctionLoc,
               std::set<std::string> DeadTryLockNames)
      : Report(Report), FunctionLoc(FunctionLoc),
        DeadTryLockNames(std::move(DeadTryLockNames)) {}

  void handleInvalidLockExp(SourceLocation Loc) override {
    Report(anchored(Loc),
           "lock-discipline: a lock expression did not resolve to a "
           "lockable object (clang's capability analysis could not "
           "identify what the annotation names)");
  }

  void handleDoubleLock(StringRef Kind, Name LockName, SourceLocation,
                        SourceLocation LocDoubleLock) override {
    // A try_lock() this unit's own deadTryLockMutexes recognizes as
    // unreachable (the mutex is already unconditionally held by this
    // same function, straight-line, before this try_lock — a
    // non-recursive std::mutex's try_lock() cannot actually return
    // true there) is not a real double-lock: the annotation-driven
    // analysis's own "acquire on true" modeling of that dead branch is
    // what produced this fact, not a genuine violation.
    if (DeadTryLockNames.count(LockName.str()))
      return;
    // LocDoubleLock — the second (redundant) lock expression — is the
    // violation site; LocLocked is the earlier, already-valid acquire.
    Report(anchored(LocDoubleLock),
           ("lock-discipline: '" + LockName + "' (" + Kind +
            ") is acquired while already held (double lock)")
               .str());
  }

  void handleUnmatchedUnlock(StringRef Kind, Name LockName, SourceLocation Loc,
                             SourceLocation) override {
    // The same dead try_lock() branch corrupts this mutex's own
    // acquire/release count for the rest of the function (see
    // handleDoubleLock) — every fact naming it is a byproduct of that
    // one unreachable branch, not a genuine unlock-discipline defect.
    if (DeadTryLockNames.count(LockName.str()))
      return;
    Report(anchored(Loc),
           ("lock-discipline: '" + LockName + "' (" + Kind +
            ") is released with no prior matching acquire")
               .str());
  }

  void handleIncorrectUnlockKind(StringRef Kind, Name LockName,
                                 threadSafety::LockKind,
                                 threadSafety::LockKind, SourceLocation,
                                 SourceLocation LocUnlock) override {
    if (DeadTryLockNames.count(LockName.str()))
      return;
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
    if (DeadTryLockNames.count(LockName.str()))
      return;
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
    if (DeadTryLockNames.count(LockName.str()))
      return;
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
    // The dead try_lock() branch's phantom extra acquire is exactly
    // what makes this mutex's own hold-count look inconsistent across
    // control-flow paths at scope end — the same byproduct
    // handleDoubleLock's own comment names, reached through the
    // end-of-scope fact instead of the double-lock fact.
    if (DeadTryLockNames.count(LockName.str()))
      return;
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
  std::set<std::string> DeadTryLockNames;
};

} // namespace

void checkLockDiscipline(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  // The mutex names deadTryLockMutexes recognizes as unconditionally
  // held before an unreachable try_lock() branch, read once up front
  // as plain strings (ThreadSafetyHandler's own callbacks name a
  // mutex by its Name/StringRef wrapper, not by ValueDecl*) so
  // RelayHandler can suppress every fact this function's own dead
  // branch would otherwise produce.
  std::set<std::string> DeadTryLockNames;
  if (const auto *Body =
          clang::dyn_cast<clang::CompoundStmt>(Function->getBody()))
    for (const clang::ValueDecl *MutexVar : deadTryLockMutexes(*Body))
      DeadTryLockNames.insert(MutexVar->getNameAsString());

  // A fresh AnalysisDeclContextManager per call: RefinedCheck walks one
  // FunctionDecl at a time (the same per-function mount point
  // GuardedDivide/UseAfterMove use), and this analysis is
  // intraprocedural — no state needs to survive past one function's
  // CFG, so nothing is cached across calls the way KernelSeam's
  // process-lifetime owner thread is.
  clang::AnalysisDeclContextManager Manager(Function->getASTContext());
  clang::AnalysisDeclContext *Context = Manager.getContext(Function);

  RelayHandler Handler(Report, Function->getLocation(), DeadTryLockNames);
  threadSafety::BeforeSet *Cache = nullptr;
  threadSafety::runThreadSafetyAnalysis(*Context, Handler, &Cache);
  threadSafety::threadSafetyCleanup(Cache);
}

} // namespace clang::tidy::refined
