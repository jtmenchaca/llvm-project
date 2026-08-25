#include "LoopWalk/Consumption.h"
#include "WindowNarrowing.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace loop_walk {

namespace {

/// Collects every local VarDecl WRITTEN anywhere inside Body — a plain
/// assignment's LHS, a compound assignment's LHS, or an increment/
/// decrement's operand, each peeled to a DeclRefExpr naming a local.
class WrittenLocalsCollector
    : public clang::RecursiveASTVisitor<WrittenLocalsCollector> {
public:
  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Assign &&
        !clang::BinaryOperator::isCompoundAssignmentOp(BO->getOpcode()))
      return true;
    addIfLocal(BO->getLHS());
    return true;
  }
  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() != clang::UO_PreInc && UO->getOpcode() != clang::UO_PostInc &&
        UO->getOpcode() != clang::UO_PreDec && UO->getOpcode() != clang::UO_PostDec)
      return true;
    addIfLocal(UO->getSubExpr());
    return true;
  }

  std::vector<const clang::VarDecl *> Written;

private:
  void addIfLocal(const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        E->IgnoreParenImpCasts());
    if (!Ref)
      return;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->isLocalVarDecl())
      return;
    for (const clang::VarDecl *Already : Written)
      if (Already == Var)
        return;
    Written.push_back(Var);
  }
};

/// True when Var is READ (any DeclRefExpr naming it) anywhere inside
/// Stmts — the consumption test this unit's own refusal is gated on.
class LocalReadCollector
    : public clang::RecursiveASTVisitor<LocalReadCollector> {
public:
  explicit LocalReadCollector(const clang::VarDecl *Var) : Var(Var) {}
  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == Var)
      Found = true;
    return true;
  }
  bool Found = false;

private:
  const clang::VarDecl *Var;
};

bool isReadAnywhere(const clang::Stmt *S, const clang::VarDecl *Var) {
  LocalReadCollector Collector(Var);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(S));
  return Collector.Found;
}

/// True when Counter is read anywhere inside Expression AS A VALUE —
/// every DeclRefExpr naming Counter EXCEPT one sitting inside an
/// ArraySubscriptExpr's own INDEX position or a `.at(...)`/`operator[]`
/// call's own argument.
class CounterValueReadVisitor
    : public clang::RecursiveASTVisitor<CounterValueReadVisitor> {
public:
  explicit CounterValueReadVisitor(const clang::VarDecl *Counter)
      : Counter(Counter) {}

  bool TraverseArraySubscriptExpr(clang::ArraySubscriptExpr *Sub) {
    // Descend into the BASE but skip the INDEX entirely: a counter
    // named only as `[i]` selects an element, it does not hand the
    // element's own binding `i`'s numeric value.
    if (Sub->getBase() && !TraverseStmt(Sub->getBase()))
      return false;
    return true;
  }

  bool TraverseCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Call) {
    if (Call->getOperator() != clang::OO_Subscript)
      return clang::RecursiveASTVisitor<
          CounterValueReadVisitor>::TraverseCXXOperatorCallExpr(Call);
    // `v[i]` lowered as operator[] — same carve-out as the plain
    // ArraySubscriptExpr arm: descend into the receiver (arg 0), skip
    // the index (arg 1).
    if (Call->getNumArgs() > 0 && !TraverseStmt(Call->getArg(0)))
      return false;
    return true;
  }

  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == Counter)
      Found = true;
    return true;
  }

  bool Found = false;

private:
  const clang::VarDecl *Counter;
};

bool expressionReadsCounter(const clang::Expr *Expression,
                            const clang::VarDecl *Counter) {
  CounterValueReadVisitor Visitor(Counter);
  Visitor.TraverseStmt(const_cast<clang::Expr *>(Expression));
  return Visitor.Found;
}

/// True when a plain (or compound) assignment somewhere inside Body
/// writes a LOCAL whose own RHS reads Counter directly — the counter's
/// VALUE, not merely its presence in the loop, flows into that local.
class CounterFlowCollector
    : public clang::RecursiveASTVisitor<CounterFlowCollector> {
public:
  CounterFlowCollector(const clang::VarDecl *Counter,
                       const std::vector<const clang::Stmt *> &Top,
                       size_t StartAfter)
      : Counter(Counter), Top(Top), StartAfter(StartAfter) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Assign &&
        !clang::BinaryOperator::isCompoundAssignmentOp(BO->getOpcode()))
      return true;
    if (!expressionReadsCounter(BO->getRHS(), Counter))
      return true;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    if (!Ref)
      return true;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->isLocalVarDecl())
      return true;
    for (size_t J = StartAfter; J < Top.size(); ++J) {
      if (isReadAnywhere(Top[J], Var)) {
        Found = true;
        return false; // stop early — one confirmed consumer is enough
      }
    }
    return true;
  }

  bool Found = false;

private:
  const clang::VarDecl *Counter;
  const std::vector<const clang::Stmt *> &Top;
  size_t StartAfter;
};

/// One `Var = Var + <literal>;` RHS's own literal step (either operand
/// order), or std::nullopt — StatementWalk.cpp's own addStepOf,
/// duplicated here so this gate can recognize EXACTLY the shape
/// StatementWalk.cpp's loop-carried-window member reads.
std::optional<int64_t> statementWalkAddStepOf(const clang::Expr *RHS,
                                               const clang::VarDecl &Var) {
  const auto *Add =
      clang::dyn_cast<clang::BinaryOperator>(RHS->IgnoreParenImpCasts());
  if (!Add || Add->getOpcode() != clang::BO_Add)
    return std::nullopt;
  auto namesVar = [&](const clang::Expr *E) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == &Var;
  };
  if (namesVar(Add->getLHS()))
    return integerLiteralValue(Add->getRHS());
  if (namesVar(Add->getRHS()))
    return integerLiteralValue(Add->getLHS());
  return std::nullopt;
}

/// True when S is `Var = Var + <literal>;` or `Var += <literal>;` —
/// StatementWalk.cpp's own stepStatementOf shape, duplicated for the
/// same reason statementWalkAddStepOf is.
bool isStatementWalkStepShape(const clang::Stmt *S, const clang::VarDecl &Var) {
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
    if (BO->getOpcode() != clang::BO_Assign)
      return false;
    const auto *LHS = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    if (!LHS || LHS->getDecl() != &Var)
      return false;
    return statementWalkAddStepOf(BO->getRHS(), Var).has_value();
  }
  if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S)) {
    if (CAO->getOpcode() != clang::BO_AddAssign)
      return false;
    const auto *LHS = clang::dyn_cast<clang::DeclRefExpr>(
        CAO->getLHS()->IgnoreParenImpCasts());
    if (!LHS || LHS->getDecl() != &Var)
      return false;
    return integerLiteralValue(CAO->getRHS()).has_value();
  }
  return false;
}

} // namespace

bool aBodyWrittenLocalIsReadAfter(const clang::Stmt *LoopBody,
                                   const std::vector<const clang::Stmt *> &Top,
                                   size_t StartAfter) {
  WrittenLocalsCollector Writes;
  Writes.TraverseStmt(const_cast<clang::Stmt *>(LoopBody));
  if (Writes.Written.empty())
    return false;
  for (const clang::VarDecl *Var : Writes.Written) {
    for (size_t J = StartAfter; J < Top.size(); ++J) {
      if (isReadAnywhere(Top[J], Var))
        return true;
    }
  }
  return false;
}

bool counterFlowsIntoConsumedLocal(const clang::Stmt *LoopBody,
                                    const clang::VarDecl *Counter,
                                    const std::vector<const clang::Stmt *> &Top,
                                    size_t StartAfter) {
  CounterFlowCollector Collector(Counter, Top, StartAfter);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(LoopBody));
  return Collector.Found;
}

bool counterMatchesStatementWalkStepShape(const clang::ForStmt *For) {
  const auto *InitDecl =
      clang::dyn_cast_or_null<clang::DeclStmt>(For->getInit());
  if (!InitDecl || !InitDecl->isSingleDecl())
    return false;
  const auto *Counter =
      clang::dyn_cast<clang::VarDecl>(InitDecl->getSingleDecl());
  if (!Counter)
    return false;
  if (For->getInc() && isStatementWalkStepShape(For->getInc(), *Counter))
    return true;
  const auto *Compound = clang::dyn_cast_or_null<clang::CompoundStmt>(For->getBody());
  if (!Compound)
    return false;
  for (const clang::Stmt *S : Compound->body())
    if (isStatementWalkStepShape(S, *Counter))
      return true;
  return false;
}

} // namespace loop_walk
} // namespace clang::tidy::refined
