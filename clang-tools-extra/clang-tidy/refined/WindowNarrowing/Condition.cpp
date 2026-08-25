#include "WindowNarrowing/Internal.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <iterator>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Collects the values a DISJUNCTION of equality leaves over Param names
/// — `n == 0 || n == 1` names exactly {0, 1}. Returns false the moment
/// any leaf is not `Param == <integer literal>` (in either spelling), so
/// a mixed disjunction contributes nothing rather than a partial list.
bool collectEqualityDisjuncts(const clang::Expr *Cond,
                              const clang::VarDecl *Param,
                              std::vector<int64_t> &Values) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
  if (!Bin)
    return false;
  if (Bin->getOpcode() == clang::BO_LOr)
    return collectEqualityDisjuncts(Bin->getLHS(), Param, Values) &&
           collectEqualityDisjuncts(Bin->getRHS(), Param, Values);
  if (Bin->getOpcode() != clang::BO_EQ)
    return false;
  std::optional<int64_t> Value;
  if (namedVar(Bin->getLHS()) == Param)
    Value = integerLiteralValue(Bin->getRHS());
  else if (namedVar(Bin->getRHS()) == Param)
    Value = integerLiteralValue(Bin->getLHS());
  if (!Value)
    return false;
  Values.push_back(*Value);
  return true;
}

} // namespace

bool narrowWindowByCondition(const clang::Expr *Cond,
                             const clang::VarDecl *Param,
                             SignedWindow &Window) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  if (applyMembershipGuard(Cond, Param, Window))
    return true;
  // A disjunction of equality leaves is a fully known member list —
  // `n == 0 || n == 1` proves n is one of {0, 1} exactly, not merely
  // inside their hull. Exact carries the members, Lo/Hi their hull, the
  // same pair a membership guard's own array already writes.
  {
    std::vector<int64_t> Values;
    if (collectEqualityDisjuncts(Stripped, Param, Values) && !Values.empty()) {
      std::sort(Values.begin(), Values.end());
      Values.erase(std::unique(Values.begin(), Values.end()), Values.end());
      if (Window.Exact) {
        std::vector<int64_t> Met;
        std::set_intersection(Window.Exact->begin(), Window.Exact->end(),
                              Values.begin(), Values.end(),
                              std::back_inserter(Met));
        Window.Exact = Met;
      } else {
        Window.Exact = Values;
      }
      if (!Window.Exact->empty()) {
        Window.Lo = std::max(Window.Lo, Window.Exact->front());
        Window.Hi = std::min(Window.Hi, Window.Exact->back());
      }
      filterExactToWindow(Window);
      return true;
    }
  }
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    bool Left = narrowWindowByCondition(Bin->getLHS(), Param, Window);
    bool Right = narrowWindowByCondition(Bin->getRHS(), Param, Window);
    return Left || Right;
  }
  const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
  if (Not && Not->getOpcode() == clang::UO_LNot)
    return narrowWindowByConditionFalse(Not->getSubExpr(), Param, Window);
  // The bare parameter as its own condition ([conv.bool]: a nonzero
  // value converts to true) — truthiness on the integer domain is
  // exactly "!= 0": a 0 edge trims; an interior 0 is a hole one
  // window cannot state and trims nothing.
  if (namedVar(Stripped) == Param) {
    if (Window.Lo == 0) {
      Window.Lo = 1;
      filterExactToWindow(Window);
      return true;
    }
    if (Window.Hi == 0) {
      Window.Hi = -1;
      filterExactToWindow(Window);
      return true;
    }
    return false;
  }
  return applyComparisonBound(Cond, Param, Window, /*Truth=*/true);
}

bool narrowWindowByConditionFalse(const clang::Expr *Cond,
                                  const clang::VarDecl *Param,
                                  SignedWindow &Window) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
  if (Bin && Bin->getOpcode() == clang::BO_LOr) {
    // ¬(a || b) proves ¬a AND ¬b — De Morgan, [expr.log.or].
    bool Left = narrowWindowByConditionFalse(Bin->getLHS(), Param, Window);
    bool Right = narrowWindowByConditionFalse(Bin->getRHS(), Param, Window);
    return Left || Right;
  }
  const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
  if (Not && Not->getOpcode() == clang::UO_LNot)
    return narrowWindowByCondition(Not->getSubExpr(), Param, Window);
  // The bare parameter as its own condition, FALSE: [conv.bool]'s
  // zero-converts-to-false is exact — the value IS 0.
  if (namedVar(Stripped) == Param) {
    Window.Lo = std::max(Window.Lo, static_cast<int64_t>(0));
    Window.Hi = std::min(Window.Hi, static_cast<int64_t>(0));
    filterExactToWindow(Window);
    return true;
  }
  // `&&` under falsity proves no single window (either conjunct alone
  // could have failed) — applyComparisonBound refuses the shape below.
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return false;
  return applyComparisonBound(Cond, Param, Window, /*Truth=*/false);
}

} // namespace clang::tidy::refined
