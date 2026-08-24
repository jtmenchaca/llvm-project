//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "RelationalFacts.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"
#include <algorithm>

namespace clang::tidy::refined {

std::optional<RelationalOperand> relationalOperandOf(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(E)) {
    const auto *Base = clang::dyn_cast<clang::DeclRefExpr>(
        Member->getBase()->IgnoreParenImpCasts());
    const auto *Field =
        clang::dyn_cast<clang::FieldDecl>(Member->getMemberDecl());
    if (!Base || !Field)
      return std::nullopt;
    return RelationalOperand{Base->getDecl(), Field};
  }
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
    if (clang::isa<clang::ParmVarDecl>(Ref->getDecl()) ||
        clang::isa<clang::VarDecl>(Ref->getDecl()))
      return RelationalOperand{Ref->getDecl(), nullptr};
  }
  return std::nullopt;
}

namespace {

/// One `A <op> B` leaf's own contribution to Facts — always spelled `A
/// <= B + Delta`, mirroring a `>`/`>=` leaf to that same upper-bound
/// shape (`a > b` proves `b < a`, i.e. `b <= a + (-1)`) so every
/// downstream reader takes one uniform table. `==` contributes both
/// directions. Anything else (a non-comparison, a literal-comparison
/// leaf narrowWindowByCondition already owns, `!=`) contributes
/// nothing.
void collectLeaf(const clang::Expr *Cond, std::vector<RelationalFact> &Facts) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return;
  std::optional<RelationalOperand> LHS = relationalOperandOf(Bin->getLHS());
  std::optional<RelationalOperand> RHS = relationalOperandOf(Bin->getRHS());
  if (!LHS || !RHS)
    return;
  switch (Bin->getOpcode()) {
  case clang::BO_LT:
    Facts.push_back({*LHS, *RHS, -1});
    return;
  case clang::BO_LE:
    Facts.push_back({*LHS, *RHS, 0});
    return;
  case clang::BO_GT:
    Facts.push_back({*RHS, *LHS, -1});
    return;
  case clang::BO_GE:
    Facts.push_back({*RHS, *LHS, 0});
    return;
  case clang::BO_EQ:
    Facts.push_back({*LHS, *RHS, 0});
    Facts.push_back({*RHS, *LHS, 0});
    return;
  default:
    return;
  }
}

/// Recurses through a TRUE condition's own `&&`-conjunction the same
/// way narrowWindowByCondition does, collecting every leaf's own
/// relational contribution. An `||` (or any other non-`&&` compound
/// shape) is read as one opaque leaf, which collectLeaf then declines
/// on (it is not a BinaryOperator comparison) — no partial fact is
/// pulled out of a disjunction's own arm.
void collectFromCondition(const clang::Expr *Cond,
                          std::vector<RelationalFact> &Facts) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    collectFromCondition(Bin->getLHS(), Facts);
    collectFromCondition(Bin->getRHS(), Facts);
    return;
  }
  collectLeaf(Cond, Facts);
}

} // namespace

std::vector<RelationalFact> collectRelationalFacts(
    const std::vector<const clang::Expr *> &EnclosingConditions) {
  std::vector<RelationalFact> Facts;
  for (const clang::Expr *Cond : EnclosingConditions)
    collectFromCondition(Cond, Facts);
  return Facts;
}

namespace {

/// True when E (already stripped) names Name — either a plain
/// DeclRefExpr matching Name's Base with no Field, or a MemberExpr
/// matching both Base and Field.
bool namesOperand(const clang::Expr *E, const RelationalOperand &Name) {
  std::optional<RelationalOperand> Read = relationalOperandOf(E);
  return Read && *Read == Name;
}

/// One `Name <op> literal` leaf's own contribution to Window when
/// TRUE — the same normalize-then-switch applyComparisonBound
/// (WindowNarrowing.cpp) runs for a ParmVarDecl, restated over the
/// wider RelationalOperand identity so a MemberExpr leaf (`r.lo >= 0`)
/// reads too. Mirrored spellings (`0 <= r.lo`) read the same bound with
/// the comparison reversed; returns false (Window untouched) for any
/// other shape.
bool applyOperandLiteralBound(const clang::Expr *Cond,
                              const RelationalOperand &Name,
                              SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();

  std::optional<int64_t> Bound;
  if (namesOperand(LHS, Name)) {
    Bound = integerLiteralValue(RHS);
  } else if (namesOperand(RHS, Name)) {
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

  switch (Op) {
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Bound + 1);
    return true;
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Bound);
    return true;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Bound - 1);
    return true;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Bound);
    return true;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Bound);
    Window.Hi = std::min(Window.Hi, *Bound);
    return true;
  default:
    return false;
  }
}

/// Recurses a TRUE condition's own `&&`-conjunction, applying every
/// leaf's own literal bound on Name — the same recursion shape
/// collectFromCondition takes.
void narrowOperandByCondition(const clang::Expr *Cond,
                              const RelationalOperand &Name,
                              SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    narrowOperandByCondition(Bin->getLHS(), Name, Window);
    narrowOperandByCondition(Bin->getRHS(), Name, Window);
    return;
  }
  applyOperandLiteralBound(Cond, Name, Window);
}

} // namespace

std::optional<SignedWindow>
relationalOperandLiteralWindow(clang::ASTContext &Context,
                               const RelationalOperand &Name,
                               const std::vector<const clang::Expr *>
                                   &EnclosingConditions) {
  const clang::ValueDecl *Typed = Name.Field ? Name.Field : Name.Base;
  if (!Typed)
    return std::nullopt;
  std::optional<SignedWindow> Declared =
      signedIntegerWindow(Context, Typed->getType());
  if (!Declared)
    return std::nullopt;
  SignedWindow Window = *Declared;
  for (const clang::Expr *Cond : EnclosingConditions)
    narrowOperandByCondition(Cond, Name, Window);
  return Window;
}

namespace {

/// One RecursiveASTVisitor answering whether Name is ever the LHS of a
/// plain/compound assignment, or an increment/decrement operand,
/// anywhere it visits — the same shape
/// ReassignmentOrAddressTakenFinder (DeclaredJudgment.cpp) reads for a
/// whole function body, restated here so nameReassignedBetween can
/// scope the search to one SourceRange instead.
class NameReassignmentFinder
    : public clang::RecursiveASTVisitor<NameReassignmentFinder> {
public:
  explicit NameReassignmentFinder(const RelationalOperand &Name) : Name(Name) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->isAssignmentOp() && namesOperand(BO->getLHS(), Name))
      Found = true;
    return true;
  }
  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Op) {
    if (Op->getOperator() == clang::OO_Equal && Op->getNumArgs() == 2 &&
        namesOperand(Op->getArg(0), Name))
      Found = true;
    return true;
  }
  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    clang::UnaryOperatorKind Op = UO->getOpcode();
    if ((Op == clang::UO_PreInc || Op == clang::UO_PostInc ||
         Op == clang::UO_PreDec || Op == clang::UO_PostDec) &&
        namesOperand(UO->getSubExpr(), Name))
      Found = true;
    return true;
  }

  bool Found = false;

private:
  const RelationalOperand &Name;
};

} // namespace

bool nameReassignedBetween(const clang::CompoundStmt *Body,
                           const RelationalOperand &Name,
                           clang::SourceLocation SearchFrom,
                           clang::SourceLocation UseLoc) {
  if (!Body)
    return false;
  clang::SourceManager &SM =
      Name.Base->getASTContext().getSourceManager();
  for (const clang::Stmt *S : Body->body()) {
    if (!S)
      continue;
    clang::SourceLocation Begin = S->getBeginLoc();
    if (SearchFrom.isValid() && SM.isBeforeInTranslationUnit(Begin, SearchFrom))
      continue;
    if (UseLoc.isValid() && !SM.isBeforeInTranslationUnit(Begin, UseLoc))
      break;
    NameReassignmentFinder Finder(Name);
    Finder.TraverseStmt(const_cast<clang::Stmt *>(S));
    if (Finder.Found)
      return true;
  }
  return false;
}

SignedWindow relationallyTightenedWindow(
    const RelationalOperand &Name, const SignedWindow &Base,
    const std::vector<RelationalFact> &Facts,
    const std::function<std::optional<SignedWindow>(const RelationalOperand &)>
        &OperandWindow,
    const std::function<bool(const RelationalOperand &)> &Reassigned) {
  SignedWindow Window = Base;

  // One substitution step per fact naming Name on either side, skipping
  // a fact whose OTHER operand was reassigned since the guard.
  for (const RelationalFact &Fact : Facts) {
    if (Fact.A == Name && !(Fact.B == Name)) {
      if (Reassigned && Reassigned(Fact.B))
        continue;
      if (std::optional<SignedWindow> BWindow = OperandWindow(Fact.B))
        Window.Hi = std::min(Window.Hi, BWindow->Hi + Fact.Delta);
    }
    if (Fact.B == Name && !(Fact.A == Name)) {
      if (Reassigned && Reassigned(Fact.A))
        continue;
      if (std::optional<SignedWindow> AWindow = OperandWindow(Fact.A))
        Window.Lo = std::max(Window.Lo, AWindow->Lo - Fact.Delta);
    }
  }

  // One transitivity step: Name <= B + D1 and B <= C + D2 chain to
  // Name <= C + D1 + D2; symmetrically on the lower-bound side.
  for (const RelationalFact &First : Facts) {
    if (!(First.A == Name) || First.B == Name)
      continue;
    for (const RelationalFact &Second : Facts) {
      if (!(Second.A == First.B) || Second.B == Name || Second.B == First.B)
        continue;
      if (Reassigned && (Reassigned(First.B) || Reassigned(Second.B)))
        continue;
      if (std::optional<SignedWindow> CWindow = OperandWindow(Second.B))
        Window.Hi = std::min(Window.Hi, CWindow->Hi + First.Delta + Second.Delta);
    }
  }
  for (const RelationalFact &First : Facts) {
    if (!(First.B == Name) || First.A == Name)
      continue;
    for (const RelationalFact &Second : Facts) {
      if (!(Second.B == First.A) || Second.A == Name || Second.A == First.A)
        continue;
      if (Reassigned && (Reassigned(First.A) || Reassigned(Second.A)))
        continue;
      if (std::optional<SignedWindow> CWindow = OperandWindow(Second.A))
        Window.Lo = std::max(Window.Lo, CWindow->Lo - First.Delta - Second.Delta);
    }
  }

  return Window;
}

namespace {

/// True when A and B are the identical expression by AST shape: both
/// strip to a DeclRefExpr naming the same ValueDecl, or both strip to
/// an IntegerLiteral of the same value — the "same offset K" test
/// offsetRelationWindow needs (a syntactic identity, not a value-window
/// equality: two DIFFERENT parameters that happen to share a window are
/// not the same K, since nothing forces them to move together).
bool sameOffsetExpr(const clang::Expr *A, const clang::Expr *B) {
  A = A->IgnoreParenImpCasts();
  B = B->IgnoreParenImpCasts();
  if (const auto *RefA = clang::dyn_cast<clang::DeclRefExpr>(A))
    if (const auto *RefB = clang::dyn_cast<clang::DeclRefExpr>(B))
      return RefA->getDecl() == RefB->getDecl();
  std::optional<int64_t> LitA = integerLiteralValue(A);
  std::optional<int64_t> LitB = integerLiteralValue(B);
  return LitA && LitB && *LitA == *LitB;
}

/// One `B + K <op> literal` leaf's own contribution: the literal bound
/// on the compound expression `B + K` when TRUE (B a RelationalOperand,
/// K matched by sameOffsetExpr against Offset). std::nullopt when Cond
/// is not that shape.
std::optional<int64_t> literalBoundOnSumWith(const clang::Expr *Cond,
                                             const RelationalOperand &B,
                                             const clang::Expr *Offset) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return std::nullopt;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();

  auto matchesSum = [&](const clang::Expr *E) {
    const auto *Add = clang::dyn_cast<clang::BinaryOperator>(E);
    if (!Add || Add->getOpcode() != clang::BO_Add)
      return false;
    std::optional<RelationalOperand> Left =
        relationalOperandOf(Add->getLHS());
    return Left && *Left == B && sameOffsetExpr(Add->getRHS(), Offset);
  };

  const clang::Expr *LiteralSide = nullptr;
  if (matchesSum(LHS)) {
    LiteralSide = RHS;
  } else if (matchesSum(RHS)) {
    LiteralSide = LHS;
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  } else {
    return std::nullopt;
  }
  std::optional<int64_t> Literal = integerLiteralValue(LiteralSide);
  if (!Literal)
    return std::nullopt;
  if (Op == clang::BO_LE)
    return *Literal;
  if (Op == clang::BO_LT)
    return *Literal - 1;
  return std::nullopt;
}

/// literalBoundOnSumWith, tried against every `&&`-conjunct of Cond —
/// the same recursion collectFromCondition and narrowOperandByCondition
/// already take over an enclosing condition's own top-level structure.
/// A caller-supplied EnclosingConditions entry is the WHOLE `if`'s
/// condition expression as one Expr (e.g. `i>=0 && i<=150 && ... &&
/// n+k<=150`, B1.keep.offset's own row) — literalBoundOnSumWith itself
/// only matches ONE `<op>` leaf, so without this recursion a literal
/// bound on a same-guard conjunct sitting anywhere but the condition's
/// own top level would never be found. An `||` (or any other non-`&&`
/// compound shape) is read as one opaque leaf, mirroring
/// collectFromCondition's own decline.
std::optional<int64_t> literalBoundOnSumWithinCondition(
    const clang::Expr *Cond, const RelationalOperand &B,
    const clang::Expr *Offset) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    if (std::optional<int64_t> Left =
            literalBoundOnSumWithinCondition(Bin->getLHS(), B, Offset))
      return Left;
    return literalBoundOnSumWithinCondition(Bin->getRHS(), B, Offset);
  }
  return literalBoundOnSumWith(Cond, B, Offset);
}

} // namespace

std::optional<int64_t>
offsetRelationUpperBound(const clang::Expr *Root,
                         const std::vector<const clang::Expr *> &EnclosingConditions,
                         const std::vector<RelationalFact> &Facts) {
  const auto *Add = clang::dyn_cast<clang::BinaryOperator>(Root);
  if (!Add || Add->getOpcode() != clang::BO_Add)
    return std::nullopt;
  std::optional<RelationalOperand> A = relationalOperandOf(Add->getLHS());
  if (!A)
    return std::nullopt;
  const clang::Expr *Offset = Add->getRHS();

  for (const RelationalFact &Fact : Facts) {
    if (!(Fact.A == *A))
      continue;
    for (const clang::Expr *Cond : EnclosingConditions) {
      if (std::optional<int64_t> Bound =
              literalBoundOnSumWithinCondition(Cond, Fact.B, Offset))
        return *Bound + Fact.Delta;
    }
  }
  return std::nullopt;
}

} // namespace clang::tidy::refined
