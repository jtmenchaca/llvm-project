#include "WeakPointerLock.h"
#include "DeclNames.h"
#include "DerivationTrace.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/Support/Casting.h"
#include <string>

namespace clang::tidy::refined {

namespace {

/// True when T's own canonical spelling names std::weak_ptr — the same
/// pragmatic string-based recognition StringIndexBounds.cpp already
/// uses for std::string.
bool isWeakPtrType(clang::QualType T) {
  return T.getCanonicalType().getUnqualifiedType().getAsString().find(
             "weak_ptr") != std::string::npos;
}

/// True when T's own canonical spelling names std::shared_ptr.
bool isSharedPtrType(clang::QualType T) {
  return T.getCanonicalType().getUnqualifiedType().getAsString().find(
             "shared_ptr") != std::string::npos;
}

/// True when Call is a `.lock()` member call on a std::weak_ptr
/// receiver — the one shape this unit reads per [util.smartptr.weak]'s
/// own lock() \returns clause.
bool isWeakPtrLockCall(const clang::CXXMemberCallExpr *Call) {
  const auto *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "lock")
    return false;
  const clang::Expr *Base = Call->getImplicitObjectArgument();
  return Base && isWeakPtrType(Base->getType());
}

/// One RecursiveASTVisitor tracking, per function body: every local
/// bound to a `.lock()` result on a recognized weak_ptr, and whether
/// each such local's dereference sits inside a dominating truthiness
/// guard. Mirrors NullDereference.h's own straight-line,
/// single-object scope, restricted to the one lock()-result shape
/// this unit reads.
class WeakPointerLockCollector
    : public clang::RecursiveASTVisitor<WeakPointerLockCollector> {
public:
  explicit WeakPointerLockCollector(
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Report(Report) {}

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->isLocalVarDecl() || !Var->hasInit() ||
        !isSharedPtrType(Var->getType()))
      return true;
    // `auto locked = weak.lock();` wraps the CXXMemberCallExpr in
    // ExprWithCleanups (shared_ptr's own non-trivial destructor forces
    // a cleanup scope around the full-expression) — IgnoreParenImpCasts()
    // does not strip that wrapper (it is neither a paren nor an
    // implicit cast), so the dyn_cast below always missed and this
    // unit never recognized its own construct through `auto`.
    // IgnoreImplicit() is the documented single call that also skips
    // FullExpr/MaterializeTemporaryExpr/CXXBindTemporaryExpr, landing
    // on the bare CXXMemberCallExpr underneath.
    const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
        Var->getInit()->IgnoreImplicit());
    if (Call && isWeakPtrLockCall(Call))
      LockResults.insert(Var);
    return true;
  }

  bool TraverseIfStmt(clang::IfStmt *If) {
    const clang::VarDecl *Guarded = guardedLockResult(If->getCond());
    if (Guarded && If->getThen()) {
      GuardedInThen.insert(Guarded);
      bool Continue = TraverseStmt(If->getThen());
      GuardedInThen.erase(Guarded);
      if (!Continue)
        return false;
    } else if (If->getThen()) {
      if (!TraverseStmt(If->getThen()))
        return false;
    }
    if (If->getElse())
      return TraverseStmt(If->getElse());
    return true;
  }

  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() != clang::UO_Deref)
      return true;
    checkDereference(UO->getSubExpr(), UO->getBeginLoc());
    return true;
  }

  bool VisitMemberExpr(clang::MemberExpr *ME) {
    if (!ME->isArrow())
      return true;
    checkDereference(ME->getBase(), ME->getBeginLoc());
    return true;
  }

  /// `*locked` / `locked->m` on a std::shared_ptr — an OVERLOADED
  /// operator*()/operator->() call, a CXXOperatorCallExpr, never a
  /// plain clang::UnaryOperator/MemberExpr (those two nodes represent
  /// only a BUILT-IN dereference of a raw pointer; a class-typed
  /// receiver's `*`/`->` always routes through operator overload
  /// resolution instead — the same shape NullDereference.cpp's own
  /// DereferenceCollector already reads for a smart-pointer receiver,
  /// via its own VisitCXXOperatorCallExpr). AST-VERIFIED (pnpm
  /// cpp:ast:dump, weak_pointer_lock_unguarded): `*locked`'s own node
  /// is `CXXOperatorCallExpr ... '*' ... DeclRefExpr ... 'locked'` —
  /// this unit's collector had NO override for this node kind at all
  /// before this fix, so `*locked` was never visited as a dereference
  /// site regardless of whether `locked` was correctly recognized as
  /// a lock()-result local; VisitUnaryOperator only ever fires for a
  /// raw-pointer `*`, which a shared_ptr never is.
  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Call) {
    if (Call->getOperator() != clang::OO_Star &&
        Call->getOperator() != clang::OO_Arrow)
      return true;
    if (Call->getNumArgs() != 1)
      return true;
    checkDereference(Call->getArg(0), Call->getBeginLoc());
    return true;
  }

private:
  /// The local a truthiness condition (`if (locked)`, `if (locked !=
  /// nullptr)`, `if (locked.get())`) guards, or nullptr — read the
  /// same shape isEqualsZeroGuard's family reads for a raw pointer,
  /// restricted to a recognized lock()-result local.
  const clang::VarDecl *guardedLockResult(const clang::Expr *Cond) {
    const clang::Expr *Target = Cond->IgnoreParenImpCasts();
    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Target)) {
      if (BO->getOpcode() == clang::BO_NE)
        Target = BO->getLHS()->IgnoreParenImpCasts();
    }
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Target);
    if (!Ref) {
      if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Target)) {
        Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Call->getImplicitObjectArgument()->IgnoreParenImpCasts());
      }
    }
    if (!Ref)
      return nullptr;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (Var && LockResults.contains(Var))
      return Var;
    return nullptr;
  }

  void checkDereference(const clang::Expr *Base, clang::SourceLocation Loc) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(Base->IgnoreParenImpCasts());
    if (!Ref)
      return;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !LockResults.contains(Var))
      return;
    if (GuardedInThen.contains(Var))
      return; // determined defined: no diagnostic

    // The DISPATCH seam for this reader's own answer about this
    // dereference, mirroring ChronoInstant.cpp's checkChronoInstants:
    // opened per dereference rather than per function, since without a
    // span open declineSpan writes onto no span at all — the Report
    // below then reported an undetermined whose trace carried no
    // declined span, a reported undetermined always naming a blocking
    // construct that this span is where it gets written down.
    SpanScope Span("weak-pointer-lock", Ref);
    Report(Loc,
           "undetermined: " +
               projectedSentence(declineSpan(
                   Ref->getDecl()->getASTContext(),
                   "weak-pointer-lock-result-unguarded", Ref, Ref,
                   "no window — " + Var->getName().str() +
                       " may be empty per [util.smartptr.weak]'s lock() "
                       "postcondition; no dominating if-guard excludes "
                       "it")));
  }

  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
  llvm::DenseSet<const clang::VarDecl *> LockResults;
  llvm::DenseSet<const clang::VarDecl *> GuardedInThen;
};

} // namespace

void checkWeakPointerLocks(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  WeakPointerLockCollector Collector(Report);
  Collector.TraverseStmt(Function->getBody());
}

} // namespace clang::tidy::refined
