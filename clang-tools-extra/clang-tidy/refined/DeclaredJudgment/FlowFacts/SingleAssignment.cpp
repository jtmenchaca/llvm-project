#include "DeclaredJudgment/FlowFacts/SingleAssignment.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Decl.h"
#include "llvm/Support/Casting.h"
#include <algorithm>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// Whether Var is ever the LHS of a plain or compound assignment, an
/// increment/decrement operand, an argument to a non-const
/// lvalue-reference parameter, or has its address taken inside Body —
/// the same shapes WindowNarrowing.h's localVarWindowAtUse doc names as
/// making its assignment-list read untrustworthy.
class ReassignmentOrAddressTakenFinder
    : public clang::RecursiveASTVisitor<ReassignmentOrAddressTakenFinder> {
public:
  explicit ReassignmentOrAddressTakenFinder(const clang::VarDecl &Var)
      : Var(Var) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (!BO->isAssignmentOp())
      return true;
    if (names(BO->getLHS()))
      Found = true;
    return true;
  }
  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() == clang::UO_AddrOf && names(UO->getSubExpr())) {
      Found = true;
      return true;
    }
    if ((UO->getOpcode() == clang::UO_PreInc ||
         UO->getOpcode() == clang::UO_PostInc ||
         UO->getOpcode() == clang::UO_PreDec ||
         UO->getOpcode() == clang::UO_PostDec) &&
        names(UO->getSubExpr()))
      Found = true;
    return true;
  }

  /// A call passing Var to a non-const lvalue-reference parameter can
  /// store through that reference, so the declaration initializer is no
  /// longer Var's only value — `double parsed = 0;
  /// std::from_chars(first, last, parsed);` sets parsed to the parsed
  /// value ([charconv.from.chars]: "value is set to the parsed value").
  /// Reading Var as still holding its initializer there would answer a
  /// value the program never has. A const& parameter only reads Var and
  /// is left alone, the same distinction UninitializedRead.cpp's own
  /// by-reference arm draws.
  bool VisitCallExpr(clang::CallExpr *Call) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!Callee)
      return true;
    unsigned Count = std::min<unsigned>(Call->getNumArgs(), Callee->getNumParams());
    for (unsigned I = 0; I != Count; ++I) {
      clang::QualType ParamType = Callee->getParamDecl(I)->getType();
      if (!ParamType->isLValueReferenceType())
        continue;
      if (ParamType.getNonReferenceType().isConstQualified())
        continue;
      if (names(Call->getArg(I)))
        Found = true;
    }
    return true;
  }

  bool Found = false;

private:
  bool names(const clang::Expr *E) const {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == &Var;
  }

  const clang::VarDecl &Var;
};

} // namespace

bool isSingleAssignmentLocal(const clang::VarDecl &Var,
                             const clang::CompoundStmt &Body) {
  ReassignmentOrAddressTakenFinder Finder(Var);
  Finder.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return !Finder.Found;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
