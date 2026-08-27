#include "WindowNarrowing/Internal.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"

namespace clang::tidy::refined {

namespace {

/// True when Then unconditionally leaves the function — the SAME
/// early-return shape GuardedDivide.cpp's/Remainder.cpp's/LoopWalk.cpp's
/// own thenAlwaysReturns each read, duplicated here rather than shared
/// (the shape is three lines, and every other unit already restates it
/// locally instead of exposing a symbol for it).
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return Compound->size() == 1 &&
           clang::isa<clang::ReturnStmt>(*Compound->body_begin());
  }
  return false;
}

/// One early-return guard `if (<cond>) { return ...; }`'s own
/// contribution to Param's fall-through window. Past the return, the
/// guard's condition is FALSE — which is exactly the question
/// narrowWindowByConditionFalse answers, so that one reader is asked
/// rather than a second, narrower negation being spelled here.
///
/// This used to negate a single `Param <op> literal` comparison by hand
/// through its own opcode table, and so read NOTHING from any condition
/// with structure: `if (x < 0 || x > 100) { return ...; }` is a
/// BO_LOr, which had no entry in that table, so the whole guard
/// narrowed nothing and x fell through at its full declared range —
/// D1.guard's own `guarded_walked_inside`, whose fall-through window
/// the disjunction states as [0, 100]. narrowWindowByConditionFalse
/// already carries De Morgan over `||` ([expr.log.or]: the disjunction
/// is false exactly when BOTH disjuncts are), `!`-inversion, the bare-
/// parameter truthiness reading, and applyComparisonBound's own
/// complemented table (which states `==`'s negation as the `!=`
/// exclusion the old table had to decline). Its own filterExactToWindow
/// keeps a scatter an earlier top-level guard proved in sync with each
/// bound applied here.
bool applyEarlyReturnFallThroughBound(const clang::Expr *Cond,
                                      const clang::VarDecl *Param,
                                      SignedWindow &Window) {
  return narrowWindowByConditionFalse(Cond, Param, Window);
}

/// True when Use sits textually inside Cond's own source range — the
/// SAME-CONDITION case guardedParamWindowAtUse's THEN-branch/early-return
/// enclosures do not cover: a use inside the `if`'s own condition
/// expression, rather than inside either branch (B1.keep.offset's own
/// `n + k <= 150` conjunct, itself part of the very `if` whose earlier
/// conjuncts establish n's and k's own bounds).
bool conditionContainsUse(const clang::Expr *Cond, clang::SourceRange UseRange) {
  return Cond->getSourceRange().fullyContains(UseRange);
}

/// Narrows Window by every `&&`-conjunct of Cond that Use's own
/// short-circuit evaluation ALREADY DEPENDS ON — every leaf strictly to
/// Use's LEFT within the same top-level `&&` chain, plus (when Use sits
/// inside one leaf rather than being a leaf boundary itself) that
/// leaf's own left siblings. `&&`'s evaluation order is left-to-right
/// with the right operand evaluated only when the left is true
/// ([expr.log.and]), so every earlier conjunct of a `&&` chain
/// genuinely holds by the time a later conjunct (or a subexpression
/// inside one) runs — the same guarantee THEN-branch enclosure states
/// for a condition that has already finished evaluating TRUE, extended
/// here to a still-evaluating condition's own later conjuncts. A
/// leaf Use sits OUTSIDE entirely (Use is not textually inside Cond at
/// all) narrows nothing, the caller's own guard against that already
/// having been checked by conditionContainsUse. An `||` (or any other
/// non-`&&` compound) stops the recursion at that node: no conjunct
/// past it is unconditionally dominated, mirroring
/// narrowOperandByCondition's own decline shape for a non-`&&` node.
void narrowByLeftConjunctsOfUse(const clang::Expr *Cond,
                                const clang::VarDecl *Param,
                                clang::SourceRange UseRange,
                                SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_LAnd)
    return;
  const clang::Expr *Left = Bin->getLHS();
  const clang::Expr *Right = Bin->getRHS();
  if (conditionContainsUse(Right, UseRange)) {
    // Use sits inside the RIGHT conjunct: the LEFT conjunct as a whole
    // already dominates (it ran and held TRUE before the right side
    // ever started), and any further left-conjunct structure nested
    // inside the right conjunct is read by recursing into it.
    narrowWindowByCondition(Left, Param, Window);
    narrowByLeftConjunctsOfUse(Right, Param, UseRange, Window);
    return;
  }
  if (conditionContainsUse(Left, UseRange)) {
    // Use sits inside the LEFT conjunct itself — recurse further left;
    // the right conjunct has not run yet and states nothing here.
    narrowByLeftConjunctsOfUse(Left, Param, UseRange, Window);
  }
}

} // namespace

std::optional<SignedWindow>
guardedVariableWindowAtUse(const clang::VarDecl &Param,
                           const clang::CompoundStmt &Body,
                           clang::SourceLocation Use) {
  clang::ASTContext &Context = Param.getASTContext();
  std::optional<SignedWindow> Declared =
      signedIntegerWindow(Context, Param.getType());
  if (!Declared)
    return std::nullopt;
  SignedWindow Window = *Declared;

  clang::SourceManager &SM = Context.getSourceManager();
  clang::SourceRange UseRange(Use, Use);
  auto dominatesUse = [&](const clang::Stmt *S) {
    return S->getSourceRange().fullyContains(UseRange);
  };
  auto precedesUse = [&](const clang::Stmt *S) {
    return SM.isBeforeInTranslationUnit(S->getEndLoc(), Use);
  };

  for (const clang::Stmt *S : Body.body()) {
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || !If->getCond())
      continue;

    // THEN-branch enclosure: Use sits textually inside this if's own
    // THEN-branch, so the condition holds wherever Use runs — the same
    // shape GuardedDivide.cpp's DivisionCollector::TraverseIfStmt
    // collects while walking down toward a division, read here
    // directly off Use's own location instead of a traversal stack
    // since this reader is called per-use rather than while walking.
    if (If->getThen() && dominatesUse(If->getThen())) {
      narrowWindowByCondition(If->getCond(), &Param, Window);
      continue;
    }

    // SAME-CONDITION enclosure: Use sits inside this if's own condition
    // expression rather than either branch — an addition inside a LATER
    // `&&`-conjunct of the same guard that establishes the fact
    // (B1.keep.offset's own `n + k <= 150`, the last conjunct of a
    // chain that bounds n and k earlier in the SAME condition). Every
    // conjunct Use's own short-circuit evaluation already depends on
    // narrows Window here, even though the condition as a whole has not
    // finished evaluating true yet.
    if (conditionContainsUse(If->getCond(), UseRange)) {
      narrowByLeftConjunctsOfUse(If->getCond(), &Param, UseRange, Window);
      continue;
    }

    // EARLY-RETURN guard: a top-level `if (...) { return ...; }` with
    // no `else`, sitting entirely before Use — LoopWalk.cpp's own
    // dominatingLowerBoundGuard scope, generalized here to every bound
    // the guard's own NEGATION states, which is what
    // applyEarlyReturnFallThroughBound asks
    // narrowWindowByConditionFalse for (a disjunction, a `!`, a
    // conjunction of comparisons, or one bare comparison alike).
    if (!If->getElse() && thenAlwaysReturns(If->getThen()) &&
        precedesUse(If)) {
      applyEarlyReturnFallThroughBound(If->getCond(), &Param, Window);
    }
  }

  return Window;
}

std::optional<SignedWindow>
guardedParamWindowAtUse(const clang::ParmVarDecl &Param,
                         const clang::CompoundStmt &Body,
                         clang::SourceLocation Use) {
  // A parameter IS a VarDecl; every narrowing above reads the decl
  // through the VarDecl-keyed narrowWindowByCondition already, so the
  // parameter and local readings are one function with two names.
  return guardedVariableWindowAtUse(Param, Body, Use);
}

} // namespace clang::tidy::refined
