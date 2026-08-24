//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "LambdaCaptureWindow.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/Lambda.h"
#include "llvm/Support/Casting.h"
#include <optional>

namespace clang::tidy::refined {

namespace {

/// True when Body (the lambda's own closure body) contains a plain `=`
/// or compound assignment whose LHS names Var — the SAME
/// mentionsCompoundAssignmentOn shape CompoundAssignmentWindow.cpp
/// already reads for a straight-line local, generalized here to plain
/// assignment too (a by-reference capture can be reassigned outright,
/// not only compound-assigned).
bool isMutatedInBody(const clang::VarDecl &Var, const clang::Stmt *Body) {
  class MutationFinder : public clang::RecursiveASTVisitor<MutationFinder> {
  public:
    explicit MutationFinder(const clang::VarDecl &Var) : Var(Var) {}

    bool VisitBinaryOperator(clang::BinaryOperator *BO) {
      if (BO->getOpcode() != clang::BO_Assign)
        return true;
      checkLHS(BO->getLHS());
      return true;
    }

    bool VisitCompoundAssignOperator(clang::CompoundAssignOperator *CAO) {
      checkLHS(CAO->getLHS());
      return true;
    }

    bool VisitUnaryOperator(clang::UnaryOperator *UO) {
      if (UO->getOpcode() == clang::UO_PreInc ||
          UO->getOpcode() == clang::UO_PreDec ||
          UO->getOpcode() == clang::UO_PostInc ||
          UO->getOpcode() == clang::UO_PostDec)
        checkLHS(UO->getSubExpr());
      return true;
    }

    const clang::VarDecl &Var;
    bool Found = false;

  private:
    void checkLHS(const clang::Expr *LHS) {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          LHS->IgnoreParenImpCasts());
      if (Ref && Ref->getDecl() == &Var)
        Found = true;
    }
  };
  MutationFinder Finder(Var);
  Finder.TraverseStmt(const_cast<clang::Stmt *>(Body));
  return Finder.Found;
}

/// One RecursiveASTVisitor over the enclosing function's own body,
/// reading every LambdaExpr's own capture list. Carries the enclosing
/// function's ASTContext/CompoundStmt body so a by-value/read-only-
/// by-reference capture's own window can be read through
/// localVarWindowAtUse at the CAPTURE'S OWN LOCATION — the same
/// Context/Body pair AggregateMemberShape.cpp's own AggregateCollector
/// already carries for the identical reason.
class LambdaCaptureCollector
    : public clang::RecursiveASTVisitor<LambdaCaptureCollector> {
public:
  LambdaCaptureCollector(
      clang::ASTContext &Context, const clang::CompoundStmt *EnclosingBody,
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Context(Context), EnclosingBody(EnclosingBody), Report(Report) {}

  bool VisitLambdaExpr(clang::LambdaExpr *Lambda) {
    for (const clang::LambdaCapture &Capture : Lambda->captures()) {
      if (!Capture.capturesVariable())
        continue; // `this`/`*this`/a VLA type — not this unit's scope

      const auto *Var =
          clang::dyn_cast<clang::VarDecl>(Capture.getCapturedVar());
      if (!Var || !Var->isLocalVarDecl())
        continue;

      if (Capture.getCaptureKind() == clang::LCK_ByRef &&
          isMutatedInBody(*Var, Lambda->getBody())) {
        Report(Capture.getLocation(),
               "undetermined: lambda-byref-capture-mutated-not-derived (" +
                   Var->getName().str() +
                   " is captured by reference and reassigned inside the "
                   "closure's own body)");
        continue;
      }

      // By-value, or an unmutated by-reference capture — both read
      // through the SAME straight-line window at the capture's own
      // location, since neither one's value can differ from that
      // window by the time the closure's body runs (a copy is frozen
      // at capture time; an unmutated reference never changes).
      if (!EnclosingBody)
        continue;
      std::optional<SignedWindow> Window = localVarWindowAtUse(
          Context, *EnclosingBody, *Var, Capture.getLocation());
      if (!Window)
        continue; // localVarWindowAtUse's own decline — not a site this unit reports

      recordRefinedWindow(
          clang::SourceRange(Capture.getLocation(), Capture.getLocation()),
          *Window, Var->getType().getAsString());
    }
    return true;
  }

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt *EnclosingBody;
  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
};

} // namespace

void checkLambdaCaptureWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  LambdaCaptureCollector Collector(Function->getASTContext(), Body, Report);
  Collector.TraverseStmt(Function->getBody());
}

} // namespace clang::tidy::refined
