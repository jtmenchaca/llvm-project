#include "DeclaredJudgment/Collect/Sites.h"
#include "DeclaredJudgment/Collect/Absence.h"
#include "DeclaredJudgment/Collect/DeadGuard.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/SwitchArms.h"
#include "DeclaredRefinement.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

class ConstructionCollector
    : public clang::RecursiveASTVisitor<ConstructionCollector> {
public:
  ConstructionCollector(clang::ASTContext &Context, KernelSeam *Seam)
      : Context(Context), Seam(Seam) {}

  bool TraverseIfStmt(clang::IfStmt *If) {
    if (If->getCond() && If->getThen()) {
      // A dead arm holds no value, so nothing inside it is judged: the
      // then-branch is not traversed at all when the condition is
      // provably false. The one error the defect earns already sits at
      // the condition.
      bool Dead = reportDeadGuard(Context, Seam, ActiveConditions,
                                  If->getCond(), CurrentBody, Declines);
      if (!Dead) {
        ActiveConditions.push_back({If->getCond(), /*Truth=*/true});
        bool Continue = TraverseStmt(If->getThen());
        ActiveConditions.pop_back();
        if (!Continue)
          return false;
      }
    }
    if (If->getElse()) {
      if (If->getCond()) {
        ActiveConditions.push_back({If->getCond(), /*Truth=*/false});
        bool Continue = TraverseStmt(If->getElse());
        ActiveConditions.pop_back();
        return Continue;
      }
      return TraverseStmt(If->getElse());
    }
    return true;
  }

  bool TraverseCompoundStmt(clang::CompoundStmt *Compound) {
    size_t Pushed = 0;
    bool Continue = true;
    for (clang::Stmt *Child : Compound->body()) {
      if (!TraverseStmt(Child)) {
        Continue = false;
        break;
      }
      if (const auto *If = clang::dyn_cast<clang::IfStmt>(Child)) {
        if (If->getCond() && !If->getElse() &&
            armStatementTerminates(If->getThen())) {
          ActiveConditions.push_back({If->getCond(), /*Truth=*/false});
          ++Pushed;
        }
      }
    }
    for (; Pushed; --Pushed)
      ActiveConditions.pop_back();
    return Continue;
  }

  bool TraverseSwitchStmt(clang::SwitchStmt *Switch) {
    ActiveSwitches.push_back(Switch);
    std::map<const clang::SwitchCase *, bool> Applicable =
        armNarrowingApplicable(Switch);
    ArmApplicability.insert(Applicable.begin(), Applicable.end());
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseSwitchStmt(
            Switch);
    ActiveSwitches.pop_back();
    return Continue;
  }

  bool TraverseCaseStmt(clang::CaseStmt *Case) {
    std::optional<int64_t> Value =
        Case->getRHS() ? std::nullopt : caseLabelValue(Context, Case->getLHS());
    return traverseSwitchArm(Case, Value, /*IsDefault=*/false);
  }

  bool TraverseDefaultStmt(clang::DefaultStmt *Default) {
    return traverseSwitchArm(Default, std::nullopt, /*IsDefault=*/true);
  }

  bool traverseSwitchArm(clang::SwitchCase *Arm, std::optional<int64_t> Value,
                         bool IsDefault) {
    using Base = clang::RecursiveASTVisitor<ConstructionCollector>;
    const clang::SwitchStmt *Switch =
        ActiveSwitches.empty() ? nullptr : ActiveSwitches.back();
    if (!Switch || !Switch->getCond()) {
      return IsDefault
                 ? Base::TraverseDefaultStmt(clang::cast<clang::DefaultStmt>(Arm))
                 : Base::TraverseCaseStmt(clang::cast<clang::CaseStmt>(Arm));
    }
    auto Ruled = ArmApplicability.find(Arm);
    bool Applicable = Ruled != ArmApplicability.end() && Ruled->second &&
                      (IsDefault || Value.has_value());
    bool Stacked =
        !ActiveCaseArms.empty() && ActiveCaseArms.back().Switch == Switch;
    if (Stacked) {
      CaseArmContext &Top = ActiveCaseArms.back();
      if (!Applicable || IsDefault || Top.IsDefault)
        Top.Valid = false;
      else if (Top.Valid)
        Top.LabelValues.push_back(*Value);
      bool Continue =
          IsDefault
              ? Base::TraverseDefaultStmt(clang::cast<clang::DefaultStmt>(Arm))
              : Base::TraverseCaseStmt(clang::cast<clang::CaseStmt>(Arm));
      return Continue;
    }
    ActiveCaseArms.push_back(
        {Switch->getCond(), Switch,
         Value ? std::vector<int64_t>{*Value} : std::vector<int64_t>{},
         IsDefault, Applicable});
    bool Continue =
        IsDefault
            ? Base::TraverseDefaultStmt(clang::cast<clang::DefaultStmt>(Arm))
            : Base::TraverseCaseStmt(clang::cast<clang::CaseStmt>(Arm));
    ActiveCaseArms.pop_back();
    return Continue;
  }

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->hasInit())
      return true;
    visitTarget(Var->getType(), Var->getNameAsString(),
                Var->getInit()->IgnoreParenImpCasts());
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Assign)
      return true;
    const clang::Expr *LHS = BO->getLHS()->IgnoreParenImpCasts();
    visitTarget(LHS->getType(), assignmentTargetName(LHS),
                BO->getRHS()->IgnoreParenImpCasts());
    return true;
  }

  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Op) {
    if (Op->getOperator() != clang::OO_Equal || Op->getNumArgs() != 2)
      return true;
    const clang::Expr *LHS = Op->getArg(0)->IgnoreParenImpCasts();
    visitTarget(LHS->getType(), assignmentTargetName(LHS),
                Op->getArg(1)->IgnoreParenImpCasts());
    return true;
  }

  bool VisitInitListExpr(clang::InitListExpr *List) {
    const clang::CXXRecordDecl *RD = List->getType()->getAsCXXRecordDecl();
    if (!RD)
      return true;
    llvm::SmallVector<const clang::FieldDecl *, 8> Fields(RD->fields());
    for (unsigned Index = 0;
         Index < List->getNumInits() && Index < Fields.size(); ++Index) {
      const clang::FieldDecl *Field = Fields[Index];
      const clang::Expr *Init = List->getInit(Index)->IgnoreParenImpCasts();
      if (llvm::isa<clang::ImplicitValueInitExpr>(Init))
        continue;
      visitTarget(Field->getType(), Field->getNameAsString(), Init);
    }
    return true;
  }

  /// A call ARGUMENT flowing into a Validator-typed PARAMETER is a
  /// construction site on the same terms an aggregate-init member is:
  /// [dcl.init]/[expr.call] initializes the parameter object from the
  /// argument, so the argument's own set must sit inside what the
  /// parameter declares. The parameter's declared type is read off the
  /// CALLEE's own ParmVarDecl, never the argument's.
  bool VisitCallExpr(clang::CallExpr *Call) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!Callee)
      return true;
    unsigned Count =
        std::min<unsigned>(Call->getNumArgs(), Callee->getNumParams());
    for (unsigned Index = 0; Index != Count; ++Index) {
      const clang::ParmVarDecl *Param = Callee->getParamDecl(Index);
      visitTarget(Param->getType(), Param->getNameAsString(),
                  Call->getArg(Index)->IgnoreParenImpCasts());
    }
    return true;
  }

  /// A `return E;` whose enclosing function DECLARES a Validator return
  /// type is the same initialization ([stmt.return]/2: the returned
  /// object is copy-initialized from the operand), so the operand's set
  /// is judged against the declared return set. The target is named by
  /// the return type's own spelling, the way a CXXTemporaryObjectExpr
  /// site already names its type rather than a field.
  bool VisitReturnStmt(clang::ReturnStmt *Return) {
    if (!Return->getRetValue() || !CurrentReturnType)
      return true;
    visitTarget(*CurrentReturnType, CurrentReturnName,
                Return->getRetValue()->IgnoreParenImpCasts());
    return true;
  }

  bool VisitCXXTemporaryObjectExpr(clang::CXXTemporaryObjectExpr *Temp) {
    if (Temp->getNumArgs() != 1)
      return true;
    std::string Spelled = Temp->getTypeSourceInfo()
                              ? Temp->getTypeSourceInfo()->getType().getAsString()
                              : Temp->getType().getAsString();
    visitTarget(Temp->getType(), Spelled,
                Temp->getArg(0)->IgnoreParenImpCasts());
    return true;
  }

  bool TraverseFunctionDecl(clang::FunctionDecl *Function) {
    const clang::CompoundStmt *Saved = CurrentBody;
    std::optional<clang::QualType> SavedReturn = CurrentReturnType;
    std::string SavedName = CurrentReturnName;
    CurrentBody = Function->hasBody()
                      ? clang::dyn_cast<clang::CompoundStmt>(Function->getBody())
                      : nullptr;
    enterReturnType(Function->getReturnType());
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseFunctionDecl(
            Function);
    CurrentBody = Saved;
    CurrentReturnType = SavedReturn;
    CurrentReturnName = SavedName;
    return Continue;
  }

  bool TraverseLambdaExpr(clang::LambdaExpr *Lambda) {
    const clang::CompoundStmt *Saved = CurrentBody;
    std::optional<clang::QualType> SavedReturn = CurrentReturnType;
    std::string SavedName = CurrentReturnName;
    const clang::CXXMethodDecl *CallOperator = Lambda->getCallOperator();
    CurrentBody = CallOperator && CallOperator->hasBody()
                      ? clang::dyn_cast<clang::CompoundStmt>(
                            CallOperator->getBody())
                      : nullptr;
    if (CallOperator)
      enterReturnType(CallOperator->getReturnType());
    else
      CurrentReturnType.reset();
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseLambdaExpr(
            Lambda);
    CurrentBody = Saved;
    CurrentReturnType = SavedReturn;
    CurrentReturnName = SavedName;
    return Continue;
  }

  std::vector<ConstructionSite> Sites;
  std::vector<std::pair<clang::SourceLocation, std::string>> Declines;

private:
  /// Records the return type a `return E;` inside this function
  /// initializes, and the name the diagnostic uses for it — the return
  /// type's own spelled alias ("TrueLiteral"), the same way a
  /// CXXTemporaryObjectExpr site names its type rather than a field. A
  /// non-Validator return type is still recorded; visitTarget's own
  /// readDeclaredValidator declines it, so no site is collected.
  void enterReturnType(clang::QualType ReturnType) {
    if (ReturnType.isNull()) {
      CurrentReturnType.reset();
      return;
    }
    CurrentReturnType = ReturnType;
    CurrentReturnName = ReturnType.getAsString();
  }

  void visitTarget(clang::QualType TargetType, const std::string &TargetName,
                   const clang::Expr *RawInit) {
    const clang::Expr *Init = peelConvertingConstruction(RawInit);
    std::optional<DeclaredRefinement> DeclaredForAbsence =
        readDeclaredValidator(Context, TargetType, RawInit->getSourceRange());
    if (DeclaredForAbsence && DeclaredForAbsence->Absent &&
        isExplicitAbsence(Init))
      return;

    std::optional<DeclaredRefinement> Declared =
        readDeclaredValidator(Context, TargetType, Init->getSourceRange());
    if (!Declared)
      return;

    Sites.push_back({Init, TargetName, *Declared, ActiveConditions,
                     ActiveCaseArms, CurrentBody});
  }

  static std::string assignmentTargetName(const clang::Expr *LHS) {
    if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(LHS)) {
      if (const auto *Field =
              clang::dyn_cast<clang::FieldDecl>(Member->getMemberDecl()))
        return Field->getNameAsString();
    }
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(LHS))
      return Ref->getDecl()->getNameAsString();
    return "<assignment target>";
  }

  clang::ASTContext &Context;
  KernelSeam *Seam = nullptr;
  const clang::CompoundStmt *CurrentBody = nullptr;
  std::optional<clang::QualType> CurrentReturnType;
  std::string CurrentReturnName;
  std::vector<GuardFact> ActiveConditions;
  std::vector<const clang::SwitchStmt *> ActiveSwitches;
  std::vector<CaseArmContext> ActiveCaseArms;
  std::map<const clang::SwitchCase *, bool> ArmApplicability;
};

} // namespace

CollectedSites collectConstructionSites(clang::ASTContext &Context,
                                        KernelSeam *Seam,
                                        const clang::TranslationUnitDecl *TU) {
  ConstructionCollector Collector(Context, Seam);
  Collector.TraverseDecl(const_cast<clang::TranslationUnitDecl *>(TU));
  return CollectedSites{std::move(Collector.Sites),
                        std::move(Collector.Declines)};
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
