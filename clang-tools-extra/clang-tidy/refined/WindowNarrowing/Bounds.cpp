#include "WindowNarrowing/Internal.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Type.h"
#include <algorithm>

namespace clang::tidy::refined {

std::optional<SignedWindow> signedIntegerWindow(clang::ASTContext &Context,
                                                 clang::QualType T) {
  T = T.getCanonicalType();
  if (!T->isIntegerType())
    return std::nullopt;

  // bool holds exactly two values ([basic.fundamental]/10), which
  // convert to 0 and 1 ([conv.prom]/6). That IS its window — the same
  // "the type is the seed" reading every other integer sort gets, and
  // the two-element domain every boolean guard below narrows over.
  // Width is 1 bit here, so the signed arm's own 2^(width-1) arithmetic
  // would read [-1, 0] instead; bool answers before it.
  if (T->isBooleanType())
    return SignedWindow{0, 1};

  unsigned Width = Context.getIntWidth(T);
  if (Width == 0)
    return std::nullopt;

  // An UNSIGNED fixed-width type's range is [0, 2^width − 1] — a
  // window this int64 representation holds up to width 63 (uint64's
  // ceiling does not fit and declines). [basic.fundamental]'s own
  // range law, the same claim the signed arm below states.
  if (T->isUnsignedIntegerType()) {
    if (Width > 63)
      return std::nullopt;
    return SignedWindow{0, (int64_t(1) << Width) - 1};
  }

  if (Width > 64)
    return std::nullopt;
  int64_t Hi = Width == 64 ? INT64_MAX : (int64_t(1) << (Width - 1)) - 1;
  int64_t Lo = Width == 64 ? INT64_MIN : -(int64_t(1) << (Width - 1));
  return SignedWindow{Lo, Hi};
}

/// Drops every value from Window.Exact that no longer sits inside
/// Window's own [Lo, Hi] — called after any bound tightens the
/// window, so a scatter set a membership guard proved stays in sync
/// with whatever ordinary bound narrowing runs after it (a later
/// conjunct's `x >= 2` trims {1, 3} down to {3}). A no-op when
/// Window.Exact is unset. An Exact set that filters down to nothing
/// is kept as an empty (not reset to nullopt) vector — the arm is
/// dead, the same "no window claim owed" reading Window.Lo > Window.Hi
/// already carries for an emptied hull.
void filterExactToWindow(SignedWindow &Window) {
  // An exclusion the window has since moved past states nothing more:
  // once `x >= 2` has trimmed [0, 200] to [2, 200], an exclusion of 1 is
  // already outside the hull, and an exclusion that lands ON a new edge
  // is that edge's own bound rather than an interior hole. Dropping both
  // keeps the spelling equal to the set and never widens it.
  if (!Window.Excluded.empty()) {
    std::vector<int64_t> KeptExclusions;
    for (int64_t Value : Window.Excluded) {
      if (Value > Window.Lo && Value < Window.Hi)
        KeptExclusions.push_back(Value);
      else if (Value == Window.Lo)
        Window.Lo++;
      else if (Value == Window.Hi)
        Window.Hi--;
    }
    Window.Excluded = std::move(KeptExclusions);
  }
  if (!Window.Exact)
    return;
  // A scatter states its members outright, so an exclusion is applied to
  // the list and then has nothing left to say.
  if (!Window.Excluded.empty()) {
    std::vector<int64_t> KeptMembers;
    for (int64_t Member : *Window.Exact) {
      if (!std::binary_search(Window.Excluded.begin(), Window.Excluded.end(),
                              Member))
        KeptMembers.push_back(Member);
    }
    *Window.Exact = std::move(KeptMembers);
    Window.Excluded.clear();
  }
  std::vector<int64_t> Kept;
  for (int64_t Member : *Window.Exact) {
    if (Member >= Window.Lo && Member <= Window.Hi)
      Kept.push_back(Member);
  }
  Window.Exact = std::move(Kept);
}

const clang::ParmVarDecl *signedParam(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
}

const clang::VarDecl *namedVar(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
}

std::optional<int64_t> integerLiteralValue(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  // A DEFAULTED argument's value is the default expression's own value —
  // [dcl.fct.default]: "this initializer-clause is used as a default
  // argument", with the clause's own example stating `point(1)` as
  // equivalent to `point(1,4)` (specifications/cpp/source/
  // declarations.tex 4329-4359). The node clang builds for it,
  // CXXDefaultArgExpr, is not a cast, so IgnoreParenImpCasts leaves it
  // in place and every literal reading below looked straight past a
  // value the declaration states exactly. Measured on
  // `std::stoi(std::string("200"))` (pnpm cpp:ast:dump,
  // A1.seed.boundary): the call carries THREE arguments, the trailing
  // two CXXDefaultArgExpr, and the base argument read here decided
  // whether the literal text was folded at all.
  if (const auto *Defaulted = clang::dyn_cast<clang::CXXDefaultArgExpr>(E))
    if (const clang::Expr *Used = Defaulted->getExpr())
      E = Used->IgnoreParenImpCasts();
  // A unary-minus/plus-wrapped literal is the literal's own value —
  // `-1` parses as UnaryOperator(Minus, IntegerLiteral 1).
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(E)) {
    if (UO->getOpcode() == clang::UO_Minus) {
      if (std::optional<int64_t> Inner = integerLiteralValue(UO->getSubExpr()))
        return -*Inner;
      return std::nullopt;
    }
    if (UO->getOpcode() == clang::UO_Plus)
      return integerLiteralValue(UO->getSubExpr());
  }
  // `true`/`false` are their own literal kind (CXXBoolLiteralExpr, not
  // IntegerLiteral) and name the values 1 and 0 ([conv.prom]/6) — the
  // same two points signedIntegerWindow seeds bool with, so `b == true`
  // and `b != false` read through the comparison table below exactly as
  // an integer bound does.
  if (const auto *BL = clang::dyn_cast<clang::CXXBoolLiteralExpr>(E))
    return BL->getValue() ? 1 : 0;
  const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E);
  if (!IL)
    return std::nullopt;
  return IL->getValue().getSExtValue();
}

namespace {

/// The operator that holds exactly when Op does not, over the total
/// integer order ([expr.rel]/[expr.eq]) — the complement a false-side
/// reading narrows by.
clang::BinaryOperatorKind complementedComparison(clang::BinaryOperatorKind Op) {
  switch (Op) {
  case clang::BO_LT: return clang::BO_GE;
  case clang::BO_LE: return clang::BO_GT;
  case clang::BO_GT: return clang::BO_LE;
  case clang::BO_GE: return clang::BO_LT;
  case clang::BO_EQ: return clang::BO_NE;
  case clang::BO_NE: return clang::BO_EQ;
  default: return Op;
  }
}

} // namespace

bool applyComparisonBound(const clang::Expr *Cond,
                          const clang::VarDecl *Param,
                          SignedWindow &Window, bool Truth) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;

  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();

  // Normalize to `param <op> literal` — the mirrored spelling states
  // the same bound with the comparison reversed (equality is its own
  // mirror). The name is read as any VarDecl, so a LOCAL guarded by
  // literal bounds narrows through the same table a parameter does.
  std::optional<int64_t> Bound;
  if (namedVar(LHS) == Param) {
    Bound = integerLiteralValue(RHS);
  } else if (namedVar(RHS) == Param) {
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

  if (!Truth)
    Op = complementedComparison(Op);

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
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Bound);
    Window.Hi = std::min(Window.Hi, *Bound);
    Narrowed = true;
    break;
  case clang::BO_NE:
    // An excluded value at an EDGE moves that edge. An Exact scatter
    // states an interior exclusion by dropping the member from the list
    // ({149, 151} minus 151 is {149}). An interior exclusion with no
    // scatter is recorded in Excluded — [0, 200] with `!= 175` is the
    // set [0, 200] \ {175}, and reporting the bare hull [0, 200] instead
    // states a set WIDER than the one derived.
    if (Window.Exact) {
      auto Excluded =
          std::find(Window.Exact->begin(), Window.Exact->end(), *Bound);
      if (Excluded != Window.Exact->end()) {
        Window.Exact->erase(Excluded);
        Narrowed = true;
      }
    }
    if (Window.Lo == *Bound) {
      Window.Lo++;
      Narrowed = true;
    } else if (Window.Hi == *Bound) {
      Window.Hi--;
      Narrowed = true;
    } else if (!Window.Exact && *Bound > Window.Lo && *Bound < Window.Hi) {
      // Strictly interior, and no scatter already states the members.
      // Kept sorted and deduplicated so the spelling is stable.
      auto At = std::lower_bound(Window.Excluded.begin(),
                                 Window.Excluded.end(), *Bound);
      if (At == Window.Excluded.end() || *At != *Bound) {
        Window.Excluded.insert(At, *Bound);
        Narrowed = true;
      }
    }
    break;
  default:
    break;
  }
  if (!Narrowed)
    return false;
  // The window just tightened, possibly past a value the incoming
  // Exact scatter still lists — a second membership guard, or an
  // ordinary bound conjunct following one, trims Exact the same way
  // it trims Lo/Hi.
  filterExactToWindow(Window);
  return true;
}

} // namespace clang::tidy::refined
