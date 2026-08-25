#include "DeclaredJudgment/FlowFacts/SwitchArms.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace declared_judgment {

std::optional<int64_t> caseLabelValue(clang::ASTContext &Context,
                                      const clang::Expr *Label) {
  if (!Label || Label->isValueDependent())
    return std::nullopt;
  clang::Expr::EvalResult Result;
  if (!Label->EvaluateAsInt(Result, Context))
    return std::nullopt;
  const llvm::APSInt &Value = Result.Val.getInt();
  if (Value.isSigned() ? !Value.isSignedIntN(64) : !Value.isIntN(63))
    return std::nullopt;
  return Value.getExtValue();
}

bool armStatementTerminates(const clang::Stmt *S) {
  if (!S)
    return false;
  if (clang::isa<clang::ReturnStmt>(S) || clang::isa<clang::BreakStmt>(S) ||
      clang::isa<clang::ContinueStmt>(S))
    return true;
  if (const auto *E = clang::dyn_cast<clang::Expr>(S))
    return clang::isa<clang::CXXThrowExpr>(E->IgnoreParenImpCasts());
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(S))
    return !Compound->body_empty() &&
           armStatementTerminates(Compound->body_back());
  return false;
}

std::map<const clang::SwitchCase *, bool>
armNarrowingApplicable(const clang::SwitchStmt *Switch) {
  std::map<const clang::SwitchCase *, bool> Applicable;
  const auto *Body =
      clang::dyn_cast_or_null<clang::CompoundStmt>(Switch->getBody());
  if (!Body)
    return Applicable;
  bool AllPrecedingTerminate = true;
  const clang::Stmt *SegmentLast = nullptr;
  bool InSegment = false;
  for (const clang::Stmt *Child : Body->body()) {
    if (const auto *Label = clang::dyn_cast<clang::SwitchCase>(Child)) {
      if (InSegment)
        AllPrecedingTerminate =
            AllPrecedingTerminate && armStatementTerminates(SegmentLast);
      Applicable[Label] = AllPrecedingTerminate;
      const clang::Stmt *Sub = Label->getSubStmt();
      while (const auto *Inner =
                 clang::dyn_cast_or_null<clang::SwitchCase>(Sub)) {
        Applicable[Inner] = AllPrecedingTerminate;
        Sub = Inner->getSubStmt();
      }
      SegmentLast = Sub;
      InSegment = true;
      continue;
    }
    SegmentLast = Child;
  }
  return Applicable;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
