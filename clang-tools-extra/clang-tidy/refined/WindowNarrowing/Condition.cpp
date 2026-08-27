#include "WindowNarrowing/Internal.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <iterator>
#include <optional>
#include <string>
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

/// True when E is a KEY-PRESENCE or NON-EMPTINESS test on a container —
/// `c.contains(k)`, `c.count(k)` (bare or compared against a literal),
/// the `c.find(k) != c.end()` spelling, or `c.empty()`.
/// [associative.reqmts.general] (containers.tex 3874-3887) specifies
/// `b.contains(k)` as "Equivalent to: return b.find(k) != b.end();" and
/// `b.count(k)` as the number of elements with key equivalent to k;
/// [container.requirements.general] (containers.tex 585-605) specifies
/// `c.empty()` as returning `c.begin() == c.end()`. Every one of them
/// says which KEYS the container holds, or that it holds SOME element,
/// never anything about the magnitude of the value a key retrieves. A
/// leaf of this shape therefore contributes NO numeric bound on a value
/// read out of the container, and leaves that value's window exactly as
/// wide as it already was.
///
/// Reading `empty` as unread is what sent A8.guard.lt's
/// `if (!m.empty() && m.count("k") > 0) { int32_t v = m.at("k"); if
/// (v >= 0 && v <= 150) ...}` undetermined: the inner guard proves
/// [0, 150] for v, but the outer conjunct's `!m.empty()` leaf named the
/// SOURCE `m` without stating a bound on it, so guardedLocalWindow
/// counted the whole outer guard unread and declined a window the
/// program fully proves. The same conjunct blocks A8.guard.truthy,
/// A8.seed.conversion, and A8.seed.library, each over its own container.
///
/// `size` is deliberately NOT here. A value derived FROM `c.size()` is
/// bounded by a `c.size() <op> literal` leaf, so calling such a leaf
/// "nothing to say" would drop a real bound; emptiness cannot bound a
/// magnitude that way, since it states only that some element exists.
bool isKeyPresenceTest(const clang::Expr *E) {
  const clang::Expr *Stripped = E->IgnoreParenImpCasts();
  // `c.find(k) != c.end()` — either operand order.
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
    if (Bin->getOpcode() == clang::BO_NE || Bin->getOpcode() == clang::BO_EQ)
      return isKeyPresenceTest(Bin->getLHS()) ||
             isKeyPresenceTest(Bin->getRHS());
    // `c.count(k) > 0` and its siblings — the count itself is the
    // presence question; the literal it is compared against adds no
    // fact about the mapped value either.
    if (Bin->isComparisonOp())
      return isKeyPresenceTest(Bin->getLHS()) ||
             isKeyPresenceTest(Bin->getRHS());
  }
  if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped))
    if ((Op->getOperator() == clang::OO_ExclaimEqual ||
         Op->getOperator() == clang::OO_EqualEqual) &&
        Op->getNumArgs() == 2)
      return isKeyPresenceTest(Op->getArg(0)) ||
             isKeyPresenceTest(Op->getArg(1));
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Stripped);
  if (!Call || !Call->getMethodDecl())
    return false;
  const std::string Name = Call->getMethodDecl()->getNameAsString();
  return Name == "contains" || Name == "count" || Name == "find" ||
         Name == "end" || Name == "empty";
}

} // namespace

/// True when Target's own name appears anywhere inside E — a whole-
/// subtree DeclRefExpr search, so a mention nested inside a cast, a
/// call argument, or an arithmetic operand counts the same as a bare
/// one. Used only to decide whether a guard leaf has anything to say
/// about Target at all; what it says is applyComparisonBound's question.
bool leafMentionsDecl(const clang::Expr *E, const clang::ValueDecl *Target) {
  if (!E || !Target)
    return false;
  if (const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts()))
    if (Ref->getDecl() == Target)
      return true;
  for (const clang::Stmt *Child : E->children()) {
    if (const auto *ChildExpr = clang::dyn_cast_or_null<clang::Expr>(Child))
      if (leafMentionsDecl(ChildExpr, Target))
        return true;
  }
  return false;
}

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
    // Either conjunct alone is a true bound ([expr.log.and]: both hold
    // when the conjunction does), so reading one and not the other
    // still leaves Window a CORRECT — merely wider — claim. Whether
    // the unread conjunct would have narrowed it further is what
    // conditionFullyRead below answers for a caller that must not
    // refuse against a window it only partly derived.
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

bool conditionFullyRead(const clang::Expr *Cond, const clang::VarDecl *Param,
                        llvm::ArrayRef<const clang::ValueDecl *> Sources) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
  if (Bin && (Bin->getOpcode() == clang::BO_LAnd ||
              Bin->getOpcode() == clang::BO_LOr))
    return conditionFullyRead(Bin->getLHS(), Param, Sources) &&
           conditionFullyRead(Bin->getRHS(), Param, Sources);
  const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
  if (Not && Not->getOpcode() == clang::UO_LNot)
    return conditionFullyRead(Not->getSubExpr(), Param, Sources);

  // A leaf that mentions neither Param nor any name Param's own value
  // was derived FROM constrains an unrelated value, and leaves Param's
  // window complete.
  //
  // Sources matters because a guard can bound Param without naming it:
  // `offset_ms = duration_cast<ms>(d - REFERENCE).count()` makes
  // `d < CUTOFF` a real bound on offset_ms even though the leaf spells
  // only `d`. Treating such a leaf as "nothing to say" is what let a
  // partly-read guard be reported as a fully derived window.
  bool MentionsParam = leafMentionsDecl(Stripped, Param);
  bool MentionsSource = false;
  for (const clang::ValueDecl *Source : Sources) {
    if (leafMentionsDecl(Stripped, Source)) {
      MentionsSource = true;
      break;
    }
  }
  if (!MentionsParam && !MentionsSource)
    return true;

  // A KEY-PRESENCE or NON-EMPTINESS test names a Source without bounding
  // it: `m.contains("k")` says which keys m holds, and
  // [associative.reqmts.general] (containers.tex 3874-3887) states it as
  // `m.find("k") != m.end()`; `!m.empty()` is `!(m.begin() == m.end())`
  // by [container.requirements.general] (containers.tex 585-605). Both
  // say something about the container's KEYS or that it holds SOME
  // element, nothing about the magnitude of the value `m.at("k")`
  // retrieves. Such a leaf contributes no bound, so the window it leaves
  // standing is already the full one the guard proves: fully read, not
  // unread.
  //
  // Only when the leaf names no Param. A leaf naming Param itself —
  // `m.count(k) == n` — DOES bound Param, whatever container call it
  // also spells, and is left to the Param readers below to state or
  // refuse.
  if (!MentionsParam && isKeyPresenceTest(Stripped))
    return true;

  // A leaf naming a SOURCE rather than Param itself is a bound this
  // unit has no transfer for: it would have to push the constraint
  // back through the derivation that produced Param. Not read.
  if (!MentionsParam)
    return false;

  // A leaf that names Param is fully read only when one of the readers
  // above can state its bound. Anything else — Param compared against
  // a non-literal, or buried in a call this unit has no transfer for —
  // leaves Param's window wider than the guard actually proves.
  SignedWindow Probe{INT64_MIN, INT64_MAX, std::nullopt};
  if (applyMembershipGuard(Stripped, Param, Probe))
    return true;
  if (namedVar(Stripped) == Param)
    return true;
  // `Param <op> literal` in either spelling — the shape
  // applyComparisonBound states a bound from, asked as a question about
  // the SHAPE rather than by running the narrowing and watching the
  // probe move. The two differ for `!=` ([expr.eq]): an excluded value
  // trims a window only at its own edges, so `x != 151` against the
  // probe's full [INT64_MIN, INT64_MAX] narrows nothing and the old
  // did-it-move test read a perfectly readable leaf as unread — which
  // sent every `!=`-guarded site undetermined. Whether the bound trims
  // THIS site's window is narrowWindowByCondition's business; this
  // function answers only whether the leaf was understood.
  if (const auto *Bin =
          clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
    if (Bin->isComparisonOp()) {
      if (namedVar(Bin->getLHS()) == Param &&
          integerLiteralValue(Bin->getRHS()))
        return true;
      if (namedVar(Bin->getRHS()) == Param &&
          integerLiteralValue(Bin->getLHS()))
        return true;
    }
  }
  return applyComparisonBound(Stripped, Param, Probe, /*Truth=*/true);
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
