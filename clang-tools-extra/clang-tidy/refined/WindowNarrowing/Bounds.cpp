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
  if (!Window.Exact)
    return;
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
    // An excluded value narrows the WINDOW only at its own edges — an
    // interior exclusion is a hole one window cannot state. An Exact
    // scatter CAN state it: the excluded member just leaves the list
    // ({149, 151} minus 151 is {149}).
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
