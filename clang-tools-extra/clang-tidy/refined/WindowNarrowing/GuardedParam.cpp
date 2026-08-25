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

/// The negated opcode for the four ordering comparisons — `<` negates
/// to `>=`, `<=` to `>`, `>` to `<=`, `>=` to `<`. `==`/`!=` have no
/// entry here: an early-return `if (Param == literal) { return ...;
/// }`'s fall-through proves Param != literal, a POINT exclusion rather
/// than a bound applyComparisonBound's table can state (that shape is
/// GuardedDivide.cpp's/Remainder.cpp's own isEqualsZeroGuard territory,
/// read separately by the callers that already own a zero-exclusion
/// question — this reader stays scoped to the ordering bounds
/// applyComparisonBound already knows).
std::optional<clang::BinaryOperatorKind>
negatedOrderingOpcode(clang::BinaryOperatorKind Op) {
  switch (Op) {
  case clang::BO_LT: return clang::BO_GE;
  case clang::BO_LE: return clang::BO_GT;
  case clang::BO_GT: return clang::BO_LE;
  case clang::BO_GE: return clang::BO_LT;
  default: return std::nullopt;
  }
}

/// One early-return guard `if (Param <op> literal) { return ...; }`'s
/// own contribution to Param's fall-through window: the bound its
/// NEGATED condition proves true, read through the SAME
/// applyComparisonBound table StatementWalk.cpp's own loop-exit reading
/// already uses for this exact negation (a guard's condition reading
/// FALSE on the continuation is the same fact as its negation reading
/// TRUE). Declines (returns false, leaving Window untouched) for `==`/
/// `!=` and for a condition not shaped as `Param <op> literal` at all
/// — applyComparisonBound's own normalize-then-switch handles the
/// mirrored-spelling case (`literal <op> Param`) once handed the
/// negated opcode, so this only needs to negate the opcode before
/// delegating, not re-read the operand positions itself.
bool applyEarlyReturnFallThroughBound(const clang::Expr *Cond,
                                      const clang::ParmVarDecl *Param,
                                      SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<clang::BinaryOperatorKind> Negated =
      negatedOrderingOpcode(Bin->getOpcode());
  if (!Negated)
    return false;

  // Build the negated comparison's own LHS/RHS reading by delegating to
  // applyComparisonBound with a temporary BinaryOperator is not
  // possible without constructing a new AST node, so the same
  // normalize-then-switch applyComparisonBound performs is inlined
  // here directly against the negated opcode — the identical shape,
  // just without a real Expr for the negated comparison to hand off.
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();
  clang::BinaryOperatorKind Op = *Negated;
  std::optional<int64_t> Bound;
  if (signedParam(LHS) == Param) {
    Bound = integerLiteralValue(RHS);
  } else if (signedParam(RHS) == Param) {
    Bound = integerLiteralValue(LHS);
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  if (!Bound)
    return false;

  bool Narrowed = false;
  switch (Op) {
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Bound + 1);
    Narrowed = true;
    break;
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Bound);
    Narrowed = true;
    break;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Bound - 1);
    Narrowed = true;
    break;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Bound);
    Narrowed = true;
    break;
  default:
    break;
  }
  if (!Narrowed)
    return false;
  // A prior top-level guard (this same statement-list walk's own
  // THEN-branch enclosure, earlier in the loop) may have already set
  // Window.Exact via a membership guard — this bound narrows the same
  // running Window, so Exact stays in sync with it here too.
  filterExactToWindow(Window);
  return true;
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
                                const clang::ParmVarDecl *Param,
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
guardedParamWindowAtUse(const clang::ParmVarDecl &Param,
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
    // dominatingLowerBoundGuard scope, generalized here to the full
    // two-sided bound applyEarlyReturnFallThroughBound reads.
    if (!If->getElse() && thenAlwaysReturns(If->getThen()) &&
        precedesUse(If)) {
      applyEarlyReturnFallThroughBound(If->getCond(), &Param, Window);
    }
  }

  return Window;
}

} // namespace clang::tidy::refined
