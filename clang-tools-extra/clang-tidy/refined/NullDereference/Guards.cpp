#include "NullDereference/Guards.h"
#include "NullDereference/State.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace null_dereference {

bool isNonNullGuard(const clang::Expr *Cond, const clang::ValueDecl *Var) {
  Cond = Cond->IgnoreParenImpCasts();
  if (pointerVar(Cond) == Var)
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (!Bin || Bin->getOpcode() != clang::BO_NE)
    return false;
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  if (pointerVar(LHS) == Var && isNullPointerConstantExpr(RHS))
    return true;
  if (pointerVar(RHS) == Var && isNullPointerConstantExpr(LHS))
    return true;
  return false;
}

bool isNonNullGuardOrConjunct(const clang::Expr *Cond,
                              const clang::ValueDecl *Var) {
  Cond = Cond->IgnoreParenImpCasts();
  if (isNonNullGuard(Cond, Var))
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return isNonNullGuardOrConjunct(Bin->getLHS(), Var) ||
           isNonNullGuardOrConjunct(Bin->getRHS(), Var);
  return false;
}

bool isNullEqualityGuard(const clang::Expr *Cond, const clang::ValueDecl *Var) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_EQ)
    return false;
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  if (pointerVar(LHS) == Var && isNullPointerConstantExpr(RHS))
    return true;
  if (pointerVar(RHS) == Var && isNullPointerConstantExpr(LHS))
    return true;
  return false;
}

bool hasDominatingEqualityNullGuard(const clang::Stmt *Node,
                                    const clang::Expr *Use,
                                    const clang::ValueDecl *Var) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isNullEqualityGuard(If->getCond(), Var))
        return true;
      return hasDominatingEqualityNullGuard(If->getThen(), Use, Var);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingEqualityNullGuard(If->getElse(), Use, Var);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingEqualityNullGuard(Child, Use, Var);
  }
  return false;
}

bool isNullGuard(const clang::Expr *Cond, const clang::ValueDecl *Var) {
  const auto *Not =
      clang::dyn_cast<clang::UnaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Not || Not->getOpcode() != clang::UO_LNot)
    return false;
  return pointerVar(Not->getSubExpr()->IgnoreParenImpCasts()) == Var;
}

bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return !Compound->body_empty() &&
           clang::isa<clang::ReturnStmt>(*Compound->body_rbegin());
  }
  return false;
}

bool hasDominatingNullExitGuard(const clang::CompoundStmt &Body,
                                const clang::Expr *Use,
                                const clang::ValueDecl *Var,
                                clang::SourceManager &SM) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse() || !If->getThen())
      continue;
    if (!isNullGuard(If->getCond(), Var) || !thenAlwaysReturns(If->getThen()))
      continue;
    if (SM.isBeforeInTranslationUnit(If->getEndLoc(), Use->getBeginLoc()))
      return true;
  }
  return false;
}

void flattenLAndChain(const clang::Expr *Cond,
                      std::vector<const clang::Expr *> &Leaves) {
  Cond = Cond->IgnoreParenImpCasts();
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    flattenLAndChain(Bin->getLHS(), Leaves);
    flattenLAndChain(Bin->getRHS(), Leaves);
    return;
  }
  Leaves.push_back(Cond);
}

bool shortCircuitNonNullGuarded(const clang::Expr *Cond, const clang::Expr *Use,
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
    if (isNonNullGuard(Leaf, Var))
      ProvenNonNull = true;
  }
  // Use's own location did not fall inside any flattened leaf (a
  // nested `&&` inside a call argument, e.g., not this chain's own
  // top-level split) — nothing proven.
  return false;
}

bool hasDominatingNonNullGuard(const clang::Stmt *Node, const clang::Expr *Use,
                               const clang::ValueDecl *Var,
                               clang::SourceManager &SM) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getCond() &&
        If->getCond()->getSourceRange().fullyContains(Use->getSourceRange()))
      return shortCircuitNonNullGuarded(If->getCond(), Use, Var, SM);
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isNonNullGuardOrConjunct(If->getCond(), Var))
        return true;
      return hasDominatingNonNullGuard(If->getThen(), Use, Var, SM);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingNonNullGuard(If->getElse(), Use, Var, SM);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingNonNullGuard(Child, Use, Var, SM);
  }
  return false;
}

bool isIteratorNotEndGuard(const clang::Expr *Cond,
                           const clang::ValueDecl *IteratorVar) {
  const clang::Expr *Bare = Cond->IgnoreParenImpCasts();
  const clang::Expr *LHSExpr = nullptr;
  const clang::Expr *RHSExpr = nullptr;
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Bare)) {
    if (Bin->getOpcode() != clang::BO_NE)
      return false;
    LHSExpr = Bin->getLHS();
    RHSExpr = Bin->getRHS();
  } else if (const auto *Rewritten =
                 clang::dyn_cast<clang::CXXRewrittenBinaryOperator>(Bare)) {
    // A class that declares only `operator==` gets its `!=` synthesized
    // ([over.match.oper]: the rewritten candidate is `!(a == b)`), and
    // clang spells that as a CXXRewrittenBinaryOperator whose semantic
    // form is the negated equality — the source still reads `it != end`.
    // Measured with `pnpm cpp:ast:dump` on
    // e2e/membership/A3.xfer.matchall, where std::sregex_iterator's
    // `it != end` takes exactly this shape.
    if (Rewritten->getOpcode() != clang::BO_NE)
      return false;
    LHSExpr = Rewritten->getLHS();
    RHSExpr = Rewritten->getRHS();
  } else {
    return false;
  }
  const auto *LHS =
      clang::dyn_cast<clang::DeclRefExpr>(LHSExpr->IgnoreParenImpCasts());
  const auto *RHS =
      clang::dyn_cast<clang::DeclRefExpr>(RHSExpr->IgnoreParenImpCasts());
  if (LHS && LHS->getDecl() == IteratorVar)
    return true;
  if (RHS && RHS->getDecl() == IteratorVar)
    return true;
  return false;
}

bool hasDominatingIteratorLoopGuard(const clang::CompoundStmt &Body,
                                    const clang::Expr *Use,
                                    const clang::ValueDecl *IteratorVar) {
  for (const clang::Stmt *S : Body.body()) {
    const clang::Expr *Cond = nullptr;
    const clang::Stmt *LoopBody = nullptr;
    if (const auto *For = clang::dyn_cast<clang::ForStmt>(S)) {
      Cond = For->getCond();
      LoopBody = For->getBody();
    } else if (const auto *While = clang::dyn_cast<clang::WhileStmt>(S)) {
      Cond = While->getCond();
      LoopBody = While->getBody();
    } else {
      continue;
    }
    if (!Cond || !LoopBody || !isIteratorNotEndGuard(Cond, IteratorVar))
      continue;
    if (LoopBody->getSourceRange().fullyContains(Use->getSourceRange()))
      return true;
  }
  return false;
}

const clang::ValueDecl *arrowOperatorReceiver(const clang::Expr *Base) {
  const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(
      Base->IgnoreParenImpCasts());
  if (!Call || Call->getOperator() != clang::OO_Arrow ||
      Call->getNumArgs() != 1)
    return nullptr;
  const clang::DeclRefExpr *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getArg(0)->IgnoreParenImpCasts());
  return Ref ? Ref->getDecl() : nullptr;
}

bool isMapInsertResultFirst(const clang::Expr *Base) {
  const auto *Member =
      clang::dyn_cast<clang::MemberExpr>(Base->IgnoreParenImpCasts());
  if (!Member || Member->isArrow() ||
      !Member->getMemberDecl()->getIdentifier() ||
      Member->getMemberDecl()->getIdentifier()->getName() != "first")
    return false;
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Member->getBase()->IgnoreParenImpCasts());
  if (!Call)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !Method->getIdentifier())
    return false;
  llvm::StringRef Name = Method->getIdentifier()->getName();
  return Name == "try_emplace" || Name == "insert" || Name == "emplace";
}

} // namespace null_dereference
} // namespace clang::tidy::refined
