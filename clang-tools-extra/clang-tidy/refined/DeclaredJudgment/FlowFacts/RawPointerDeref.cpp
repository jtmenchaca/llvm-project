#include "DeclaredJudgment/FlowFacts/RawPointerDeref.h"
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

bool isDerefOfRawPointer(const clang::Expr *E, const clang::ValueDecl *P) {
  E = E->IgnoreParenImpCasts();
  const auto *Deref = clang::dyn_cast<clang::UnaryOperator>(E);
  if (!Deref || Deref->getOpcode() != clang::UO_Deref)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Deref->getSubExpr()->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == P;
}

bool applyRawDerefComparisonBound(const clang::Expr *Cond,
                                  const clang::ValueDecl *P,
                                  SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<int64_t> Literal;
  bool DerefOnLeft = false;
  if (isDerefOfRawPointer(Bin->getLHS(), P)) {
    Literal = integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    DerefOnLeft = true;
  } else if (isDerefOfRawPointer(Bin->getRHS(), P)) {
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

bool guardExcludesNullRawPointer(const clang::Expr *Cond,
                                 const clang::ValueDecl *P) {
  Cond = Cond->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Cond);
  if (Ref && Ref->getDecl() == P)
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_NE) {
    const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
    const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
    const auto *LRef = clang::dyn_cast<clang::DeclRefExpr>(LHS);
    const auto *RRef = clang::dyn_cast<clang::DeclRefExpr>(RHS);
    if (LRef && LRef->getDecl() == P &&
        clang::isa<clang::CXXNullPtrLiteralExpr>(RHS))
      return true;
    if (RRef && RRef->getDecl() == P &&
        clang::isa<clang::CXXNullPtrLiteralExpr>(LHS))
      return true;
  }
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return guardExcludesNullRawPointer(Bin->getLHS(), P) ||
           guardExcludesNullRawPointer(Bin->getRHS(), P);
  return false;
}

} // namespace

bool isRawPointerDerefExpr(const clang::Expr *E) {
  const auto *Deref = clang::dyn_cast<clang::UnaryOperator>(
      E->IgnoreParenImpCasts());
  if (!Deref || Deref->getOpcode() != clang::UO_Deref)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Deref->getSubExpr()->IgnoreParenImpCasts());
  return Ref && Ref->getType()->isPointerType();
}

std::optional<SignedWindow>
rawPointerDerefWindow(clang::ASTContext &Context, const clang::ValueDecl *P,
                      const std::vector<GuardFact> &EnclosingConditions) {
  clang::QualType PointeeType = P->getType()->getPointeeType();
  if (PointeeType.isNull())
    return std::nullopt;
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, PointeeType);
  if (!Window)
    return std::nullopt;
  bool NullExcluded = false;
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth && guardExcludesNullRawPointer(Fact.Cond, P))
      NullExcluded = true;
  if (!NullExcluded)
    return std::nullopt;
  std::function<void(const clang::Expr *)> Fold =
      [&](const clang::Expr *E) {
        const auto *B =
            clang::dyn_cast<clang::BinaryOperator>(E->IgnoreParenImpCasts());
        if (B && B->getOpcode() == clang::BO_LAnd) {
          Fold(B->getLHS());
          Fold(B->getRHS());
          return;
        }
        applyRawDerefComparisonBound(E, P, *Window);
      };
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth)
      Fold(Fact.Cond);
  return Window;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
