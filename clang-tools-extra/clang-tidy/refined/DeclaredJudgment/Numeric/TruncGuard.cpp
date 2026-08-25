#include "DeclaredJudgment/Numeric/TruncGuard.h"
#include "DeclNames.h"
#include "FloatPremise.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

bool isTruncEqualityGuard(const clang::Expr *Cond, const clang::Expr *Sub) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  if (Bin->getOpcode() == clang::BO_LAnd)
    return isTruncEqualityGuard(Bin->getLHS(), Sub) ||
           isTruncEqualityGuard(Bin->getRHS(), Sub);
  if (Bin->getOpcode() != clang::BO_EQ)
    return false;
  auto namesSub = [&](const clang::Expr *E) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
    const auto *SubRef =
        clang::dyn_cast<clang::DeclRefExpr>(Sub->IgnoreParenImpCasts());
    return Ref && SubRef && Ref->getDecl() == SubRef->getDecl();
  };
  auto isTruncCall = [&](const clang::Expr *E) {
    const auto *Call =
        clang::dyn_cast<clang::CallExpr>(E->IgnoreParenImpCasts());
    if (!Call || Call->getNumArgs() != 1)
      return false;
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!Callee || clang::isa<clang::CXXMethodDecl>(Callee) ||
        simpleName(Callee) != "trunc")
      return false;
    return namesSub(Call->getArg(0));
  };
  return (isTruncCall(Bin->getLHS()) && namesSub(Bin->getRHS())) ||
         (isTruncCall(Bin->getRHS()) && namesSub(Bin->getLHS()));
}

} // namespace

bool truncEqualityGuardedUnboundedCast(
    clang::ASTContext &Context, const clang::Expr *Value,
    const clang::VarDecl &FlowingLocal,
    const std::vector<GuardFact> &Conditions) {
  (void)Context;
  if (!clang::dyn_cast<clang::DeclRefExpr>(Value->IgnoreParenImpCasts()))
    return false;
  if (!FlowingLocal.hasInit())
    return false;
  const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(
      FlowingLocal.getInit()->IgnoreParens());
  if (!Cast || !Cast->getType()->isIntegerType())
    return false;
  const clang::Expr *Sub = Cast->getSubExpr()->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Sub);
  if (!Ref)
    return false;
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
  if (!Param || !isBinaryFloatType(Param->getType()))
    return false;
  for (const GuardFact &Fact : Conditions) {
    if (Fact.Truth && isTruncEqualityGuard(Fact.Cond, Sub))
      return true;
  }
  return false;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
