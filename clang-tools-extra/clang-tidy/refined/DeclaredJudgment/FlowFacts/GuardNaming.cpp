#include "DeclaredJudgment/FlowFacts/GuardNaming.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <functional>

namespace clang::tidy::refined {
namespace declared_judgment {

bool localNamedInAnyCondition(const clang::VarDecl &Var,
                              const std::vector<GuardFact> &Conditions) {
  std::function<bool(const clang::Expr *)> Mentions =
      [&](const clang::Expr *E) -> bool {
    if (!E)
      return false;
    if (const auto *Ref =
            clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts()))
      if (Ref->getDecl() == &Var)
        return true;
    for (const clang::Stmt *Child : E->children())
      if (const auto *ChildExpr = clang::dyn_cast_or_null<clang::Expr>(Child))
        if (Mentions(ChildExpr))
          return true;
    return false;
  };
  for (const GuardFact &Fact : Conditions)
    if (Mentions(Fact.Cond))
      return true;
  return false;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
