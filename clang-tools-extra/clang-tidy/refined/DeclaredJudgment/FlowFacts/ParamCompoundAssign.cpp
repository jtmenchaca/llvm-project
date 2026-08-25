#include "DeclaredJudgment/FlowFacts/ParamCompoundAssign.h"
#include "CompoundAssignmentWindow.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/Support/Casting.h"
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

bool foldParamCompoundAssignmentsUpTo(const clang::VarDecl &Param,
                                      const clang::Stmt &Stmts,
                                      clang::SourceLocation UseLoc,
                                      clang::ASTContext &Context,
                                      SignedWindow &Window) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(&Stmts);
  if (!Compound)
    return true;
  clang::SourceManager &SM = Context.getSourceManager();
  std::optional<SignedWindow> DeclaredOpt =
      signedIntegerWindow(Context, Param.getType());
  if (!DeclaredOpt)
    return !mentionsCompoundAssignmentOn(Param, Compound);
  SignedWindow DeclaredWindow = *DeclaredOpt;
  for (const clang::Stmt *S : Compound->body()) {
    if (!SM.isBeforeInTranslationUnit(S->getBeginLoc(), UseLoc))
      break;
    if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S)) {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          CAO->getLHS()->IgnoreParenImpCasts());
      if (!Ref || Ref->getDecl() != &Param)
        continue;
      std::optional<int64_t> Literal =
          integerLiteralValue(CAO->getRHS()->IgnoreParenImpCasts());
      if (!Literal)
        return false;
      std::optional<SignedWindow> Folded =
          foldCompoundStep(CAO->getOpcode(), Window, *Literal);
      if (!Folded)
        continue;
      if (!(Folded->Lo >= DeclaredWindow.Lo && Folded->Hi <= DeclaredWindow.Hi))
        return false;
      Window = *Folded;
      continue;
    }
    if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(S)) {
      clang::UnaryOperatorKind Op = UO->getOpcode();
      if (Op == clang::UO_PreInc || Op == clang::UO_PostInc ||
          Op == clang::UO_PreDec || Op == clang::UO_PostDec) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            UO->getSubExpr()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Param) {
          clang::BinaryOperatorKind Opcode =
              (Op == clang::UO_PreInc || Op == clang::UO_PostInc)
                  ? clang::BO_AddAssign
                  : clang::BO_SubAssign;
          std::optional<SignedWindow> Folded =
              foldCompoundStep(Opcode, Window, 1);
          if (!Folded ||
              !(Folded->Lo >= DeclaredWindow.Lo &&
                Folded->Hi <= DeclaredWindow.Hi))
            return false;
          Window = *Folded;
        }
      }
      continue;
    }
    if (clang::isa<clang::ForStmt>(S) || clang::isa<clang::WhileStmt>(S) ||
        clang::isa<clang::DoStmt>(S)) {
      if (mentionsCompoundAssignmentOn(Param, S))
        return true;
      continue;
    }
    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      clang::SourceRange UseRange(UseLoc, UseLoc);
      if (If->getThen() &&
          If->getThen()->getSourceRange().fullyContains(UseRange)) {
        return foldParamCompoundAssignmentsUpTo(Param, *If->getThen(), UseLoc,
                                                Context, Window);
      }
      if (If->getElse() &&
          If->getElse()->getSourceRange().fullyContains(UseRange)) {
        return foldParamCompoundAssignmentsUpTo(Param, *If->getElse(), UseLoc,
                                                Context, Window);
      }
      if (mentionsCompoundAssignmentOn(Param, If))
        return false;
      continue;
    }
  }
  return true;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
