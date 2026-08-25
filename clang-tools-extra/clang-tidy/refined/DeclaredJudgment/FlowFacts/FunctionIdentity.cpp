#include "DeclaredJudgment/FlowFacts/FunctionIdentity.h"
#include "clang/AST/Expr.h"
#include "llvm/Support/Casting.h"
#include <functional>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

bool declRefNames(const clang::Expr *E, const clang::ValueDecl *Target) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  return Ref && Ref->getDecl() == Target;
}

const clang::FunctionDecl *
identityLeaf(const clang::Expr *Cond, const clang::ValueDecl *Callee) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_EQ)
    return nullptr;
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  const clang::Expr *Other = nullptr;
  if (declRefNames(LHS, Callee))
    Other = RHS;
  else if (declRefNames(RHS, Callee))
    Other = LHS;
  else
    return nullptr;
  const auto *FnRef = clang::dyn_cast<clang::DeclRefExpr>(Other);
  if (!FnRef)
    return nullptr;
  const auto *Fn = clang::dyn_cast<clang::FunctionDecl>(FnRef->getDecl());
  return (Fn && Fn->hasBody()) ? Fn : nullptr;
}

} // namespace

const clang::FunctionDecl *
guardedFunctionIdentity(const clang::ValueDecl *Callee,
                        const std::vector<GuardFact> &EnclosingConditions) {
  std::function<const clang::FunctionDecl *(const clang::Expr *)> Search =
      [&](const clang::Expr *Cond) -> const clang::FunctionDecl * {
    const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
    if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
        Bin && Bin->getOpcode() == clang::BO_LAnd) {
      if (const clang::FunctionDecl *Left = Search(Bin->getLHS()))
        return Left;
      return Search(Bin->getRHS());
    }
    return identityLeaf(Stripped, Callee);
  };
  for (const GuardFact &Fact : EnclosingConditions) {
    if (!Fact.Truth)
      continue;
    if (const clang::FunctionDecl *Found = Search(Fact.Cond))
      return Found;
  }
  return nullptr;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
