#include "NullDereference/SmartPointer.h"
#include "DeclNames.h"
#include "NullDereference/Guards.h"
#include "NullDereference/State.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace null_dereference {

bool isSmartPointerRecord(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return false;
  const std::string Name = Record->getQualifiedNameAsString();
  return Name == "std::unique_ptr" || Name == "std::shared_ptr" ||
         Name == "std::weak_ptr";
}

bool isSharedPtrType(clang::QualType T) {
  return T.getCanonicalType().getUnqualifiedType().getAsString().find(
             "shared_ptr") != std::string::npos;
}

bool isWeakPtrType(clang::QualType T) {
  return T.getCanonicalType().getUnqualifiedType().getAsString().find(
             "weak_ptr") != std::string::npos;
}

bool isWeakPointerLockResult(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return false;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || !Var->hasInit() ||
      !isSharedPtrType(Var->getType()))
    return false;
  // `auto locked = weak.lock();` wraps the CXXMemberCallExpr in
  // ExprWithCleanups (shared_ptr has a non-trivial destructor, so the
  // full-expression carries a cleanup scope) — IgnoreParenImpCasts()
  // only strips PARENS and IMPLICIT CASTS, neither of which
  // ExprWithCleanups is, so that peel left the wrapper in place and
  // the dyn_cast below always missed. IgnoreImplicit() is the
  // documented single call that also skips FullExpr (ExprWithCleanups'
  // own base), MaterializeTemporaryExpr, and CXXBindTemporaryExpr —
  // every wrapper a by-value non-trivial-destructor initializer can
  // carry — landing on the bare CXXMemberCallExpr underneath.
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Var->getInit()->IgnoreImplicit());
  if (!Call)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "lock")
    return false;
  const clang::Expr *Base = Call->getImplicitObjectArgument();
  return Base && isWeakPtrType(Base->getType());
}

const clang::ValueDecl *smartPointerVar(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::ValueDecl>(Ref->getDecl());
  if (!Var || !isSmartPointerRecord(Var->getType()->getAsCXXRecordDecl()))
    return nullptr;
  return Var;
}

bool isSmartPointerFactoryCall(const clang::Expr *E) {
  const auto *Call = clang::dyn_cast<clang::CallExpr>(E->IgnoreParenImpCasts());
  if (!Call)
    return false;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee)
    return false;
  // Read both the fully qualified spelling (the ordinary case) and the
  // bare identifier (a defensive fallback covering a using-declaration
  // or ADL path whose qualified spelling this reader has not measured)
  // — either match is std::make_unique/std::make_shared by name, the
  // only two factories this unit reads.
  const std::string Qualified = Callee->getQualifiedNameAsString();
  if (Qualified == "std::make_unique" || Qualified == "std::make_shared")
    return true;
  const llvm::StringRef Bare = simpleName(Callee);
  return Bare == "make_unique" || Bare == "make_shared";
}

const clang::Expr *fullyPeeledSmartPointerInit(const clang::Expr *E) {
  for (;;) {
    const clang::Expr *Start = E;
    E = E->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E)) {
      E = Cleanups->getSubExpr();
    } else if (const auto *Bind =
                   clang::dyn_cast<clang::CXXBindTemporaryExpr>(E)) {
      // The node marking a temporary whose type has a non-trivial
      // destructor as needing one — std::unique_ptr/std::shared_ptr both
      // do, so a factory call whose OWN argument builds a temporary
      // (`std::make_unique<Holder>(Holder{seed})`) arrives as
      // ExprWithCleanups > CXXBindTemporaryExpr > CallExpr. It is
      // neither a Paren nor a CastExpr, so IgnoreParenImpCasts does not
      // touch it; without this arm the peel stopped ON the wrapper and
      // read Unknown for a pointer [unique.ptr.create] proves non-null.
      // AST-VERIFIED (pnpm cpp:ast:dump,
      // state/C2.transfer/C2.transfer.cpp use_after_move_unique_owner).
      E = Bind->getSubExpr();
    } else if (const auto *Materialize =
                   clang::dyn_cast<clang::MaterializeTemporaryExpr>(E)) {
      E = Materialize->getSubExpr();
    } else if (const auto *Construct =
                   clang::dyn_cast<clang::CXXConstructExpr>(E)) {
      if (Construct->getNumArgs() == 1 && Construct->getConstructor() &&
          Construct->getConstructor()->isCopyOrMoveConstructor()) {
        E = Construct->getArg(0);
      }
    }
    if (E == Start)
      return E;
  }
}

const clang::ValueDecl *movedFromVar(const clang::Expr *E) {
  const auto *Call =
      clang::dyn_cast<clang::CallExpr>(fullyPeeledSmartPointerInit(E));
  if (!Call || Call->getNumArgs() != 1)
    return nullptr;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  // Identifier match, not a fully-qualified-name lookup — the same
  // "std::move" recognition UseAfterMove.cpp's own
  // moveArgumentIfNamesVar uses and documents (its own comment: "Scoped
  // to the identifier rather than a fully-qualified-name lookup").
  // getQualifiedNameAsString() read against the literal called
  // FunctionDecl (a template specialization, not the primary template)
  // was the C2.transfer regression: it left every move-DESTINATION
  // (`auto t = std::move(u);`) undetected as a move at all, so this
  // unit derived t's own state as Unknown instead of inheriting u's
  // NonNull — firing "t may be nullptr" on a pointer this unit's own
  // rules already prove non-null.
  if (simpleName(Callee) != "move")
    return nullptr;
  return smartPointerVar(Call->getArg(0));
}

bool statementMovesFrom(const clang::Stmt *S, const clang::ValueDecl &Var) {
  if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S)) {
    for (const clang::Decl *D : DS->decls())
      if (const auto *VD = clang::dyn_cast<clang::VarDecl>(D))
        if (VD->hasInit() && movedFromVar(VD->getInit()) == &Var)
          return true;
    return false;
  }
  if (const auto *Expr = clang::dyn_cast<clang::Expr>(S)) {
    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(
            Expr->IgnoreParenImpCasts()))
      if (BO->getOpcode() == clang::BO_Assign &&
          movedFromVar(BO->getRHS()) == &Var)
        return true;
  }
  return false;
}

bool containsSmartPointerFactoryCall(const clang::Expr *E) {
  if (isSmartPointerFactoryCall(E))
    return true;
  const clang::Expr *Peeled = E->IgnoreParenImpCasts();
  if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Peeled))
    return containsSmartPointerFactoryCall(Cleanups->getSubExpr());
  if (const auto *Bind =
          clang::dyn_cast<clang::CXXBindTemporaryExpr>(Peeled))
    return containsSmartPointerFactoryCall(Bind->getSubExpr());
  if (const auto *Materialize =
          clang::dyn_cast<clang::MaterializeTemporaryExpr>(Peeled))
    return containsSmartPointerFactoryCall(Materialize->getSubExpr());
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Peeled))
    if (Construct->getNumArgs() >= 1)
      return containsSmartPointerFactoryCall(Construct->getArg(0));
  return false;
}

NullState smartPointerExprState(const clang::Expr *RawInit) {
  if (containsSmartPointerFactoryCall(RawInit))
    return NullState::NonNull;
  const clang::Expr *Init = fullyPeeledSmartPointerInit(RawInit);
  if (isSmartPointerFactoryCall(Init))
    return NullState::NonNull;
  if (isNullPointerConstantExpr(Init))
    return NullState::Null;
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init))
    if (Construct->getNumArgs() == 0)
      return NullState::Null;
  if (const clang::ValueDecl *SourceVar = movedFromVar(Init)) {
    if (const auto *SourceLocal = clang::dyn_cast<clang::VarDecl>(SourceVar);
        SourceLocal && SourceLocal->isLocalVarDecl())
      return smartPointerDeclState(*SourceLocal);
    return NullState::Unknown; // a moved-from parameter has no
                                // declaration-site initializer this
                                // unit reads, mirroring every other
                                // parameter's own Unknown start.
  }
  return NullState::Unknown;
}

NullState smartPointerDeclState(const clang::VarDecl &Var) {
  if (!Var.hasInit())
    return NullState::Unknown; // no CXXConstructExpr at all is not a
                                // shape this unit's own recognized
                                // smart-pointer local takes.
  return smartPointerExprState(Var.getInit());
}

SmartPointerState smartPointerStateAtUse(const clang::CompoundStmt &Body,
                                         const clang::VarDecl &Var,
                                         clang::SourceLocation UseLoc,
                                         clang::SourceManager &SM) {
  SmartPointerState Result{smartPointerDeclState(Var), std::nullopt};
  for (const clang::Stmt *S : Body.body()) {
    if (!SM.isBeforeInTranslationUnit(S->getBeginLoc(), UseLoc))
      break;
    if (statementMovesFrom(S, Var)) {
      Result.State = NullState::Null;
      Result.MovedFromLoc = S->getBeginLoc();
      continue;
    }
    const auto *Expr = clang::dyn_cast<clang::Expr>(S);
    if (!Expr)
      continue;
    const auto *BinOp = clang::dyn_cast<clang::BinaryOperator>(
        Expr->IgnoreParenImpCasts());
    if (!BinOp || BinOp->getOpcode() != clang::BO_Assign)
      continue;
    if (smartPointerVar(BinOp->getLHS()) != &Var)
      continue;
    Result.State = smartPointerExprState(BinOp->getRHS());
    Result.MovedFromLoc = std::nullopt;
  }
  return Result;
}

bool isSmartPointerNonNullGuard(const clang::Expr *Cond,
                                const clang::ValueDecl *Var) {
  if (smartPointerVar(Cond) == Var)
    return true;
  if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Cond)) {
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    if (!Method || !clang::isa<clang::CXXConversionDecl>(Method) ||
        !Method->getReturnType()->isBooleanType())
      return false;
    return smartPointerVar(Call->getImplicitObjectArgument()) == Var;
  }
  return false;
}

bool isSmartPointerNonNullGuardOrConjunct(const clang::Expr *Cond,
                                          const clang::ValueDecl *Var) {
  Cond = Cond->IgnoreParenImpCasts();
  if (isSmartPointerNonNullGuard(Cond, Var))
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return isSmartPointerNonNullGuardOrConjunct(Bin->getLHS(), Var) ||
           isSmartPointerNonNullGuardOrConjunct(Bin->getRHS(), Var);
  return false;
}

bool shortCircuitSmartPointerGuarded(const clang::Expr *Cond,
                                     const clang::Expr *Use,
                                     const clang::ValueDecl *Var,
                                     clang::SourceManager &SM) {
  std::vector<const clang::Expr *> Leaves;
  flattenLAndChain(Cond, Leaves);
  clang::SourceLocation UseLoc = Use->getBeginLoc();
  bool ProvenNonNull = false;
  for (const clang::Expr *Leaf : Leaves) {
    bool UseInThisLeaf =
        !SM.isBeforeInTranslationUnit(UseLoc, Leaf->getBeginLoc()) &&
        !SM.isBeforeInTranslationUnit(Leaf->getEndLoc(), UseLoc);
    if (UseInThisLeaf)
      return ProvenNonNull;
    if (isSmartPointerNonNullGuard(Leaf, Var))
      ProvenNonNull = true;
  }
  return false;
}

bool hasDominatingSmartPointerGuard(const clang::Stmt *Node,
                                    const clang::Expr *Use,
                                    const clang::ValueDecl *Var,
                                    clang::SourceManager &SM) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getCond() &&
        If->getCond()->getSourceRange().fullyContains(Use->getSourceRange()))
      return shortCircuitSmartPointerGuarded(If->getCond(), Use, Var, SM);
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isSmartPointerNonNullGuardOrConjunct(If->getCond(), Var))
        return true;
      return hasDominatingSmartPointerGuard(If->getThen(), Use, Var, SM);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingSmartPointerGuard(If->getElse(), Use, Var, SM);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingSmartPointerGuard(Child, Use, Var, SM);
  }
  return false;
}

bool isSmartPointerArrowResult(const clang::Expr *E) {
  const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(
      E->IgnoreParenImpCasts());
  if (!Call || Call->getOperator() != clang::OO_Arrow ||
      Call->getNumArgs() != 1)
    return false;
  return isSmartPointerRecord(
      Call->getArg(0)->IgnoreParenImpCasts()->getType()->getAsCXXRecordDecl());
}

} // namespace null_dereference
} // namespace clang::tidy::refined
