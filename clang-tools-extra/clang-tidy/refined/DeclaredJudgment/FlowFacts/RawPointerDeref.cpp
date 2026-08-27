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
  // Whether P may be null at this read is NOT this reader's question:
  // NullDereference.cpp owns it and reports at this same position when
  // no guard proves non-null. This reader answers only what values the
  // POINTEE can hold, which the pointee type states on its own
  // ([basic.fundamental]) whatever P points at. Returning nothing here
  // when no null guard is present spelled ignorance as an absent
  // window, and sent every `int32_t* p = &x; if (*p >= 0 && *p <= 150)`
  // — where no null guard is needed because `&x` is never null
  // ([expr.unary.op]) — to "window could not be derived" with the band
  // guard sitting right there.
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
