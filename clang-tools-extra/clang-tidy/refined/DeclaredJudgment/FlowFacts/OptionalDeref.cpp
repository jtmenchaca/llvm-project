#include "DeclaredJudgment/FlowFacts/OptionalDeref.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <functional>
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

bool isDerefOfOptional(const clang::Expr *E, const clang::ValueDecl *Opt) {
  E = E->IgnoreParenImpCasts();
  const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(E);
  if (!Call || Call->getOperator() != clang::OO_Star ||
      Call->getNumArgs() != 1)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getArg(0)->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == Opt;
}

bool applyDerefComparisonBound(const clang::Expr *Cond,
                               const clang::ValueDecl *Opt,
                               SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<int64_t> Literal;
  bool DerefOnLeft = false;
  if (isDerefOfOptional(Bin->getLHS(), Opt)) {
    Literal = integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    DerefOnLeft = true;
  } else if (isDerefOfOptional(Bin->getRHS(), Opt)) {
    Literal = integerLiteralValue(Bin->getLHS()->IgnoreParenImpCasts());
  }
  if (!Literal)
    return false;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  if (!DerefOnLeft) {
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  switch (Op) {
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Literal);
    return true;
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Literal + 1);
    return true;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Literal);
    return true;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Literal - 1);
    return true;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Literal);
    Window.Hi = std::min(Window.Hi, *Literal);
    return true;
  default:
    return false;
  }
}

} // namespace

std::optional<SignedWindow>
optionalContentWindowOf(const clang::Expr *Cond, const clang::ValueDecl *Opt,
                        SignedWindow Base) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_LOr)
    return std::nullopt;
  const auto *Not = clang::dyn_cast<clang::UnaryOperator>(
      Bin->getLHS()->IgnoreParenImpCasts());
  if (!Not || Not->getOpcode() != clang::UO_LNot)
    return std::nullopt;
  const auto *HasCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Not->getSubExpr()->IgnoreParenImpCasts());
  if (!HasCall || !HasCall->getMethodDecl() ||
      HasCall->getMethodDecl()->getNameAsString() != "has_value")
    return std::nullopt;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      HasCall->getImplicitObjectArgument()->IgnoreParenImpCasts());
  if (!Ref || Ref->getDecl() != Opt)
    return std::nullopt;
  bool AnyRead = false;
  std::function<void(const clang::Expr *)> Fold =
      [&](const clang::Expr *E) {
        const auto *B =
            clang::dyn_cast<clang::BinaryOperator>(E->IgnoreParenImpCasts());
        if (B && B->getOpcode() == clang::BO_LAnd) {
          Fold(B->getLHS());
          Fold(B->getRHS());
          return;
        }
        if (applyDerefComparisonBound(E, Opt, Base))
          AnyRead = true;
      };
  Fold(Bin->getRHS());
  if (!AnyRead)
    return std::nullopt;
  return Base;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
