#include "LoopWalk/Head.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace loop_walk {

namespace {

/// True for `++i` or `i++` on Counter — the one step shape this unit
/// reads; a compound `i += 2` or a decrementing step is NOT this
/// shape, and a loop with either falls to loop.3's naming.
bool isUnitIncrement(const clang::Stmt *Inc, const clang::VarDecl *Counter) {
  const auto *UO = clang::dyn_cast_or_null<clang::UnaryOperator>(Inc);
  if (!UO || (UO->getOpcode() != clang::UO_PreInc &&
              UO->getOpcode() != clang::UO_PostInc))
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      UO->getSubExpr()->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == Counter;
}

/// True for a counter type this unit can walk: a fixed-width SIGNED
/// integer whose declared window signedIntegerWindow reads (unchanged
/// from before), OR any width UNSIGNED integer type (`size_t`
/// included, whatever its own width). The unsigned admission is safe
/// at any width because counterWindowInBody never reads the counter's
/// own declared-type window numerically — the counter's actual
/// [Start, Hi] comes from Head.Start (an int literal) and the BOUND's
/// own window, never from this type's full representable range.
bool isCountableCounterType(clang::ASTContext &Context, clang::QualType T) {
  T = T.getCanonicalType();
  if (T->isUnsignedIntegerType())
    return true;
  return signedIntegerWindow(Context, T).has_value();
}

/// One `i <op> <bound>` leaf's own reading against Counter — either
/// spelling (`i < n` or `n > i`), the SAME normalize-then-check
/// countedHeadOf's own condition reading always performed, factored
/// out so it can be applied to EVERY conjunct of an `&&` chain
/// rather than only the loop's whole top-level condition.
std::optional<std::pair<clang::BinaryOperatorKind, const clang::Expr *>>
counterComparisonLeaf(const clang::Expr *Leaf, const clang::VarDecl *Counter) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
      Leaf->IgnoreParenImpCasts());
  if (!Bin)
    return std::nullopt;
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  auto isCounterRef = [&](const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
    return Ref && Ref->getDecl() == Counter;
  };
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *Bound = nullptr;
  if (isCounterRef(LHS)) {
    Bound = RHS;
  } else if (isCounterRef(RHS)) {
    Bound = LHS;
    // mirrored spelling: `n > i` states the same bound as `i < n`
    switch (Op) {
    case clang::BO_LT:
      Op = clang::BO_GT;
      break;
    case clang::BO_LE:
      Op = clang::BO_GE;
      break;
    case clang::BO_GT:
      Op = clang::BO_LT;
      break;
    case clang::BO_GE:
      Op = clang::BO_LE;
      break;
    default:
      break;
    }
  } else {
    return std::nullopt;
  }
  if (Op != clang::BO_LT && Op != clang::BO_LE)
    return std::nullopt;
  return std::make_pair(Op, Bound);
}

} // namespace

std::optional<CountedHead> countedHeadOf(const clang::ForStmt *For) {
  const auto *InitDecl = clang::dyn_cast_or_null<clang::DeclStmt>(For->getInit());
  if (!InitDecl || !InitDecl->isSingleDecl())
    return std::nullopt;
  const auto *Counter = clang::dyn_cast<clang::VarDecl>(InitDecl->getSingleDecl());
  if (!Counter || !Counter->hasInit())
    return std::nullopt;
  std::optional<int64_t> Start =
      integerLiteralValue(Counter->getInit()->IgnoreParenImpCasts());
  if (!Start)
    return std::nullopt;
  if (!isCountableCounterType(Counter->getASTContext(), Counter->getType()))
    return std::nullopt;
  if (!For->getCond())
    return std::nullopt;
  if (!isUnitIncrement(For->getInc(), Counter))
    return std::nullopt;

  const clang::Expr *Cond = For->getCond()->IgnoreParenImpCasts();

  // The plain (non-`&&`) shape: exactly the single-leaf reading this
  // unit always performed.
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
      !Bin || Bin->getOpcode() != clang::BO_LAnd) {
    std::optional<std::pair<clang::BinaryOperatorKind, const clang::Expr *>>
        Leaf = counterComparisonLeaf(Cond, Counter);
    if (!Leaf)
      return std::nullopt;
    return CountedHead{Counter, *Start, Leaf->first, Leaf->second};
  }

  // An `&&` chain: collect every top-level conjunct (flattening nested
  // `&&`, e.g. `a && b && c` which parses right-associated), and keep
  // the tightest counter-comparison leaf found among them. At least
  // one conjunct must be such a leaf, or this loop head is not read
  // at all.
  std::vector<const clang::Expr *> Conjuncts;
  {
    std::vector<const clang::Expr *> Stack{Cond};
    while (!Stack.empty()) {
      const clang::Expr *Next = Stack.back();
      Stack.pop_back();
      const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
          Next->IgnoreParenImpCasts());
      if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
        Stack.push_back(Bin->getRHS()->IgnoreParenImpCasts());
        Stack.push_back(Bin->getLHS()->IgnoreParenImpCasts());
      } else {
        Conjuncts.push_back(Next->IgnoreParenImpCasts());
      }
    }
  }

  std::optional<clang::BinaryOperatorKind> BestOp;
  const clang::Expr *BestBound = nullptr;
  std::optional<int64_t> BestBoundLiteral;
  for (const clang::Expr *Conjunct : Conjuncts) {
    std::optional<std::pair<clang::BinaryOperatorKind, const clang::Expr *>>
        Leaf = counterComparisonLeaf(Conjunct, Counter);
    if (!Leaf)
      continue; // not this unit's shape — dropped, never used to narrow
    std::optional<int64_t> Literal =
        integerLiteralValue(Leaf->second->IgnoreParenImpCasts());
    if (!BestOp) {
      BestOp = Leaf->first;
      BestBound = Leaf->second;
      BestBoundLiteral = Literal;
      continue;
    }
    // A LITERAL bound always wins over a non-literal (parameter) one —
    // it is unconditionally readable and, since every OTHER conjunct
    // still has to hold too (`&&`), a literal conjunct's own Hi is a
    // sound bound on the counter regardless of what the parameter
    // conjunct's own window turns out to be.
    if (Literal && !BestBoundLiteral) {
      BestOp = Leaf->first;
      BestBound = Leaf->second;
      BestBoundLiteral = Literal;
    } else if (Literal && BestBoundLiteral && Leaf->first == *BestOp &&
               *Literal < *BestBoundLiteral) {
      BestOp = Leaf->first;
      BestBound = Leaf->second;
      BestBoundLiteral = Literal;
    }
  }
  if (!BestOp || !BestBound)
    return std::nullopt;
  return CountedHead{Counter, *Start, *BestOp, BestBound};
}

} // namespace loop_walk
} // namespace clang::tidy::refined
