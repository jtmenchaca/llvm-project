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

/// True when a statement hands control out of the enclosing body — a
/// `return`, or a `throw` ([except.throw] transfers control to a handler
/// and never falls through). Both make the code AFTER an `if` whose then
/// branch ends this way reachable only when the condition was false.
static bool leavesTheBody(const clang::Stmt *S) {
  if (!S)
    return false;
  if (clang::isa<clang::ReturnStmt>(S))
    return true;
  const clang::Stmt *Bare = S;
  if (const auto *Expr = clang::dyn_cast<clang::Expr>(Bare))
    Bare = Expr->IgnoreParenImpCasts();
  return clang::isa<clang::CXXThrowExpr>(Bare);
}

bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (leavesTheBody(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return !Compound->body_empty() && leavesTheBody(*Compound->body_rbegin());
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
  // A condition containing a class-typed temporary (a `m.end()` call in
  // an iterator comparison, e.g.) is wrapped in ExprWithCleanups, which
  // IgnoreParenImpCasts does not strip — measured with `pnpm
  // cpp:ast:dump` on e2e/membership/A5.seed.conversion's own
  // map_find_inside, whose whole `&&` chain sits under one. Left in
  // place, the dyn_cast below misses the chain entirely and the whole
  // condition becomes a single leaf, so no conjunct is ever read.
  for (;;) {
    const clang::Expr *Start = Cond;
    Cond = Cond->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Cond))
      Cond = Cleanups->getSubExpr();
    if (Cond == Start)
      break;
  }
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

/// The shared body of the two iterator-position guards. Wanted is the
/// comparison the guard is written with: `!=` for a condition that
/// PROVES the iterator is not the end, `==` for one whose then-branch
/// leaves the body and so proves it on the way out.
static bool isIteratorEndComparison(const clang::Expr *Cond,
                                    const clang::ValueDecl *IteratorVar,
                                    clang::BinaryOperatorKind Wanted,
                                    clang::OverloadedOperatorKind WantedCall) {
  const clang::Expr *Bare = Cond->IgnoreParenImpCasts();
  const clang::Expr *LHSExpr = nullptr;
  const clang::Expr *RHSExpr = nullptr;
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Bare)) {
    if (Bin->getOpcode() != Wanted)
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
    if (Rewritten->getOpcode() != Wanted)
      return false;
    LHSExpr = Rewritten->getLHS();
    RHSExpr = Rewritten->getRHS();
  } else if (const auto *OpCall =
                 clang::dyn_cast<clang::CXXOperatorCallExpr>(Bare)) {
    // A container iterator's `!=` is a FREE operator found by ADL, so
    // clang spells `it != m.end()` as a CXXOperatorCallExpr with two
    // arguments — neither a BinaryOperator nor the rewritten form above.
    // Measured with `pnpm cpp:ast:dump` on
    // e2e/membership/A5.seed.conversion's own map_find_inside, where
    // std::map's const_iterator comparison takes exactly this shape.
    if (OpCall->getOperator() != WantedCall || OpCall->getNumArgs() != 2)
      return false;
    LHSExpr = OpCall->getArg(0);
    RHSExpr = OpCall->getArg(1);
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

bool isIteratorNotEndGuard(const clang::Expr *Cond,
                           const clang::ValueDecl *IteratorVar) {
  return isIteratorEndComparison(Cond, IteratorVar, clang::BO_NE,
                                 clang::OO_ExclaimEqual);
}

/// True when Cond compares IteratorVar for EQUALITY against an endpoint
/// — the `it == m.end()` an early-exit guard is written with. Paired
/// with a then-branch that leaves the body, it proves the iterator is
/// NOT the end everywhere after the guard.
static bool isIteratorIsEndGuard(const clang::Expr *Cond,
                                 const clang::ValueDecl *IteratorVar) {
  return isIteratorEndComparison(Cond, IteratorVar, clang::BO_EQ,
                                 clang::OO_EqualEqual);
}

bool hasDominatingIteratorEndExitGuard(const clang::CompoundStmt &Body,
                                       const clang::Expr *Use,
                                       const clang::ValueDecl *IteratorVar,
                                       clang::SourceManager &SM) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse() || !If->getCond())
      continue;
    // The guard must come BEFORE the use: an `if` after it says nothing
    // about the state at the read.
    if (!SM.isBeforeInTranslationUnit(If->getEndLoc(), Use->getBeginLoc()))
      continue;
    if (!isIteratorIsEndGuard(If->getCond(), IteratorVar))
      continue;
    // The then-branch leaving the body is what makes the code after the
    // `if` reachable only when the comparison was false — that is, only
    // when the iterator is not the end.
    if (thenAlwaysReturns(If->getThen()))
      return true;
  }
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

/// True when Cond is isIteratorNotEndGuard for IteratorVar directly, or
/// as one leaf of its own top-level `&&` chain — `it != m.end() &&
/// it->second >= 0 && it->second <= 150` states the not-end fact for
/// every conjunct after the first, and for the whole then-branch.
bool isIteratorNotEndGuardOrConjunct(const clang::Expr *Cond,
                                     const clang::ValueDecl *IteratorVar) {
  std::vector<const clang::Expr *> Leaves;
  flattenLAndChain(Cond, Leaves);
  for (const clang::Expr *Leaf : Leaves)
    if (isIteratorNotEndGuard(Leaf, IteratorVar))
      return true;
  return false;
}

bool hasDominatingIteratorNotEndGuard(const clang::Stmt *Node,
                                      const clang::Expr *Use,
                                      const clang::ValueDecl *IteratorVar,
                                      clang::SourceManager &SM) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getCond() &&
        If->getCond()->getSourceRange().fullyContains(Use->getSourceRange())) {
      // The use sits INSIDE the condition: the short-circuit gates it
      // ([expr.log.and] evaluates each conjunct only under the earlier
      // ones), so any EARLIER leaf stating the not-end fact proves it.
      std::vector<const clang::Expr *> Leaves;
      flattenLAndChain(If->getCond(), Leaves);
      clang::SourceLocation UseLoc = Use->getBeginLoc();
      bool Proven = false;
      for (const clang::Expr *Leaf : Leaves) {
        bool UseInThisLeaf =
            !SM.isBeforeInTranslationUnit(UseLoc, Leaf->getBeginLoc()) &&
            !SM.isBeforeInTranslationUnit(Leaf->getEndLoc(), UseLoc);
        if (UseInThisLeaf)
          return Proven;
        if (isIteratorNotEndGuard(Leaf, IteratorVar))
          Proven = true;
      }
      return false;
    }
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isIteratorNotEndGuardOrConjunct(If->getCond(), IteratorVar))
        return true;
      return hasDominatingIteratorNotEndGuard(If->getThen(), Use, IteratorVar,
                                              SM);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingIteratorNotEndGuard(If->getElse(), Use, IteratorVar,
                                              SM);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingIteratorNotEndGuard(Child, Use, IteratorVar, SM);
  }
  return false;
}

const clang::ValueDecl *beginCallContainer(const clang::Expr *Base) {
  const auto *Call =
      clang::dyn_cast<clang::CXXMemberCallExpr>(Base->IgnoreParenImpCasts());
  if (!Call || Call->getNumArgs() != 0)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !Method->getIdentifier())
    return nullptr;
  llvm::StringRef Name = Method->getName();
  if (Name != "begin" && Name != "cbegin" && Name != "rbegin" &&
      Name != "crbegin")
    return nullptr;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getImplicitObjectArgument()->IgnoreParenImpCasts());
  return Ref ? Ref->getDecl() : nullptr;
}

/// True when Cond is `!<Container>.empty()` for Container — the portable
/// non-emptiness guard. [container.reqmts] gives `c.empty()` the value
/// `c.begin() == c.end()`, so its negation states `begin() != end()`
/// exactly.
static bool isNonEmptyGuard(const clang::Expr *Cond,
                            const clang::ValueDecl *Container) {
  const auto *Not =
      clang::dyn_cast<clang::UnaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Not || Not->getOpcode() != clang::UO_LNot)
    return false;
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Not->getSubExpr()->IgnoreParenImpCasts());
  if (!Call || Call->getNumArgs() != 0)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !Method->getIdentifier() || Method->getName() != "empty")
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getImplicitObjectArgument()->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == Container;
}

bool hasDominatingNonEmptyGuard(const clang::Stmt *Node, const clang::Expr *Use,
                                const clang::ValueDecl *Container,
                                clang::SourceManager &SM) {
  if (!Node || Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      std::vector<const clang::Expr *> Leaves;
      flattenLAndChain(If->getCond(), Leaves);
      for (const clang::Expr *Leaf : Leaves)
        if (isNonEmptyGuard(Leaf, Container))
          return true;
      return hasDominatingNonEmptyGuard(If->getThen(), Use, Container, SM);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingNonEmptyGuard(If->getElse(), Use, Container, SM);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    // An EARLY EXIT before the use states the same fact on the way out:
    // `if (s.empty()) { throw ...; }` leaves the body when the container
    // is empty, so every statement after it runs on a non-empty one.
    for (const clang::Stmt *Child : Compound->body()) {
      if (const auto *If = clang::dyn_cast<clang::IfStmt>(Child);
          If && !If->getElse() && If->getCond() &&
          thenAlwaysReturns(If->getThen()) &&
          SM.isBeforeInTranslationUnit(If->getEndLoc(), Use->getBeginLoc())) {
        const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
            If->getCond()->IgnoreParenImpCasts());
        const clang::CXXMethodDecl *Method =
            Call && Call->getNumArgs() == 0 ? Call->getMethodDecl() : nullptr;
        if (Method && Method->getIdentifier() &&
            Method->getName() == "empty") {
          const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
              Call->getImplicitObjectArgument()->IgnoreParenImpCasts());
          if (Ref && Ref->getDecl() == Container)
            return true;
        }
      }
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingNonEmptyGuard(Child, Use, Container, SM);
    }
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

const clang::ValueDecl *derefOperatorReceiver(const clang::Expr *Base) {
  // The `*it` spelling reaches this unit as the operator* call ITSELF
  // (the collector records the call as the site and its arg 0 as the
  // base), unlike `it->m` where the base is the operator-> call and the
  // site is the enclosing MemberExpr. So read a receiver two ways: a
  // bare DeclRefExpr Base (the star site), or the arrow call above.
  if (const clang::ValueDecl *Arrow = arrowOperatorReceiver(Base))
    return Arrow;
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Base->IgnoreParenImpCasts());
  if (!Ref)
    return nullptr;
  const clang::ValueDecl *Var = Ref->getDecl();
  // Only a CLASS receiver — a raw pointer is the caller's own arm.
  return Var && Var->getType()
                    .getCanonicalType()
                    .getNonReferenceType()
                    ->getAsCXXRecordDecl()
             ? Var
             : nullptr;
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
