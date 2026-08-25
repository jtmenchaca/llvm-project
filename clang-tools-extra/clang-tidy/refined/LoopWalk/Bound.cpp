#include "LoopWalk/Bound.h"
#include "LoopWalk/Head.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <optional>

namespace clang::tidy::refined {
namespace loop_walk {

namespace {

/// True when Then unconditionally leaves the function — the SAME
/// early-return shape GuardedDivide.cpp's thenAlwaysReturns reads,
/// duplicated here rather than exposed from that unit (this unit does
/// not otherwise depend on GuardedDivide.{h,cpp}, and the shape is
/// three lines).
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return Compound->size() == 1 &&
           clang::isa<clang::ReturnStmt>(*Compound->body_begin());
  }
  return false;
}

/// One early-return guard's own contribution to Param's fall-through
/// domain: a LOWER BOUND (`<`/`<=` failing), or the fact that exactly
/// ZERO is excluded (`==` against the literal 0 failing — the SAME
/// isEqualsZeroGuard shape GuardedDivide.cpp already reads for its own
/// division-safety premise). Never both from one guard.
struct GuardContribution {
  std::optional<int64_t> LowerBound;
  bool ExcludesZero = false;
};

/// One early-return guard `if (Param <op> literal) { return ...; }`,
/// read as what its FALSE side (the fall-through) proves — the
/// negation of the guard's own condition, read directly rather than
/// through WindowNarrowing.h's applyComparisonBound (which narrows a
/// condition read as TRUE).
GuardContribution earlyReturnContributionOf(const clang::Expr *Cond,
                                             const clang::ParmVarDecl *Param) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return {};
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  auto isParamRef = [&](const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
    return Ref && Ref->getDecl() == Param;
  };
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  std::optional<int64_t> Literal;
  if (isParamRef(LHS)) {
    Literal = integerLiteralValue(RHS);
  } else if (isParamRef(RHS)) {
    Literal = integerLiteralValue(LHS);
    // mirrored spelling: `literal > Param` states `Param < literal`;
    // `==` is symmetric and needs no flip.
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  if (!Literal)
    return {};
  if (Op == clang::BO_LT)
    return {*Literal, false}; // Param < literal false ⇒ Param >= literal
  if (Op == clang::BO_LE)
    return {*Literal + 1, false}; // Param <= literal false ⇒ Param >= literal+1
  if (Op == clang::BO_EQ && *Literal == 0)
    return {std::nullopt, true}; // Param == 0 false ⇒ Param != 0
  return {};
}

} // namespace

std::optional<int64_t> dominatingLowerBoundGuard(const clang::CompoundStmt *Body,
                                                  const clang::Stmt *Before,
                                                  const clang::ParmVarDecl *Param) {
  std::optional<int64_t> Floor;
  bool ExcludesZero = false;
  for (const clang::Stmt *S : Body->body()) {
    if (S == Before ||
        S->getSourceRange().fullyContains(Before->getSourceRange()))
      break;
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse() || !If->getCond())
      continue;
    if (!thenAlwaysReturns(If->getThen()))
      continue;
    GuardContribution Contribution = earlyReturnContributionOf(If->getCond(), Param);
    if (Contribution.LowerBound)
      Floor = Floor ? std::max(*Floor, *Contribution.LowerBound)
                    : Contribution.LowerBound;
    if (Contribution.ExcludesZero)
      ExcludesZero = true;
  }
  if (ExcludesZero && Floor && *Floor == 0)
    Floor = 1;
  return Floor;
}

std::optional<SignedWindow> counterWindowInBody(
    clang::ASTContext &Context, const CountedHead &Head,
    const clang::CompoundStmt *Body, const clang::Stmt *LoopStmt) {
  const clang::ParmVarDecl *BoundParam = signedParam(Head.Bound);
  std::optional<SignedWindow> BoundWindow;
  if (BoundParam) {
    BoundWindow = signedIntegerWindow(Context, BoundParam->getType());
    if (BoundWindow && Body) {
      if (std::optional<int64_t> GuardedLo =
              dominatingLowerBoundGuard(Body, LoopStmt, BoundParam))
        BoundWindow->Lo = std::max(BoundWindow->Lo, *GuardedLo);
    }
  } else if (std::optional<int64_t> Literal =
                 integerLiteralValue(Head.Bound->IgnoreParenImpCasts())) {
    BoundWindow = SignedWindow{*Literal, *Literal};
  }
  if (!BoundWindow)
    return std::nullopt;
  int64_t Hi = Head.CondOp == clang::BO_LT ? BoundWindow->Hi - 1 : BoundWindow->Hi;
  if (Hi < Head.Start)
    return std::nullopt;
  return SignedWindow{Head.Start, Hi};
}

} // namespace loop_walk
} // namespace clang::tidy::refined
