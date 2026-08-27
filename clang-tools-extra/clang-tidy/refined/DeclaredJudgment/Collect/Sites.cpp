#include "DeclaredJudgment/Collect/Sites.h"
#include "DeclaredJudgment/Collect/Absence.h"
#include "DeclaredJudgment/Collect/DeadGuard.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/OptionalDeref.h"
#include "DeclaredJudgment/FlowFacts/SwitchArms.h"
#include "NullDereference/Guards.h"
#include "DeclaredRefinement.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/Basic/SourceManager.h"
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

  // A loop body's own presence premises can be the LOOP's, not a
  // guard's — a `views::filter(..., has_value)` range-for's own element
  // is proven present by [range.filter.view], a fact OptionalNarrowing
  // .cpp's isFilteredPresentLoopVar reads and this collector does not.
  // The presence-gated site suppression below (visitTarget's optional/
  // iterator arms) answers only from ActiveConditions, so it stays OFF
  // inside any loop rather than risk dropping a site a loop-only
  // premise still proves — the ten rows this gate exists for
  // (A5.guard.eq et al.) are all straight-line/if-shaped and unaffected.
  bool TraverseCXXForRangeStmt(clang::CXXForRangeStmt *Loop) {
    ++LoopDepth;
    bool Continue = clang::RecursiveASTVisitor<
        ConstructionCollector>::TraverseCXXForRangeStmt(Loop);
    --LoopDepth;
    return Continue;
  }

  bool TraverseForStmt(clang::ForStmt *Loop) {
    ++LoopDepth;
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseForStmt(
            Loop);
    --LoopDepth;
    return Continue;
  }

  bool TraverseWhileStmt(clang::WhileStmt *Loop) {
    ++LoopDepth;
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseWhileStmt(
            Loop);
    --LoopDepth;
    return Continue;
  }

  bool TraverseDoStmt(clang::DoStmt *Loop) {
    ++LoopDepth;
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseDoStmt(
            Loop);
    --LoopDepth;
    return Continue;
  }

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
    return traverseInsideFunction(Function, [&] {
      return clang::RecursiveASTVisitor<
          ConstructionCollector>::TraverseFunctionDecl(Function);
    });
  }

  // RecursiveASTVisitor reaches a MEMBER function through
  // TraverseCXXMethodDecl (and the constructor/destructor/conversion
  // twins), each of which calls TraverseFunctionHelper directly — none
  // of them routes through TraverseFunctionDecl. So the body binding
  // above never ran inside a method: every site in a method body was
  // collected with Body == nullptr, and the numeric judgment's
  // "a single windowed local" arm keys on Site.Body, so a flowing local
  // in a method reported "flowing-value-shape-not-read" and the transfer
  // ladder's own local arm (which keys on Site.Body too) declined with
  // no reader beneath it. Each member kind gets the same binding.
  bool TraverseCXXMethodDecl(clang::CXXMethodDecl *Method) {
    return traverseInsideFunction(Method, [&] {
      return clang::RecursiveASTVisitor<
          ConstructionCollector>::TraverseCXXMethodDecl(Method);
    });
  }

  bool TraverseCXXConstructorDecl(clang::CXXConstructorDecl *Constructor) {
    return traverseInsideFunction(Constructor, [&] {
      return clang::RecursiveASTVisitor<
          ConstructionCollector>::TraverseCXXConstructorDecl(Constructor);
    });
  }

  bool TraverseCXXDestructorDecl(clang::CXXDestructorDecl *Destructor) {
    return traverseInsideFunction(Destructor, [&] {
      return clang::RecursiveASTVisitor<
          ConstructionCollector>::TraverseCXXDestructorDecl(Destructor);
    });
  }

  bool TraverseCXXConversionDecl(clang::CXXConversionDecl *Conversion) {
    return traverseInsideFunction(Conversion, [&] {
      return clang::RecursiveASTVisitor<
          ConstructionCollector>::TraverseCXXConversionDecl(Conversion);
    });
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
  /// Binds CurrentBody and the return type to Function for the duration
  /// of Walk, then restores what was there. One body for every function
  /// kind — a free function, a method, a constructor, a destructor, a
  /// conversion operator — so a site inside any of them carries the
  /// enclosing body the window readers need.
  template <typename WalkFn>
  bool traverseInsideFunction(clang::FunctionDecl *Function, WalkFn Walk) {
    const clang::CompoundStmt *Saved = CurrentBody;
    std::optional<clang::QualType> SavedReturn = CurrentReturnType;
    std::string SavedName = CurrentReturnName;
    CurrentBody = Function->hasBody()
                      ? clang::dyn_cast<clang::CompoundStmt>(Function->getBody())
                      : nullptr;
    enterReturnType(Function->getReturnType());
    bool Continue = Walk();
    CurrentBody = Saved;
    CurrentReturnType = SavedReturn;
    CurrentReturnName = SavedName;
    return Continue;
  }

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

    // The three presence-gated site suppressions below answer only from
    // ActiveConditions (if-shaped guards); a loop's own premise (a
    // `views::filter(..., has_value)` range-for's element, an
    // iterator's own `!=`-bounded traversal) is a DIFFERENT, richer
    // presence source neither reads, so they stay off inside any loop
    // rather than risk dropping a site a loop-only premise still
    // proves. The ten rows these gates exist for are all straight-line
    // or if-shaped.
    if (LoopDepth == 0) {
      // `*opt` / `opt.value()` on a std::optional whose presence the
      // enclosing conditions do NOT establish — either unknown (no
      // guard at all) or provably ABSENT (a true `!opt`/
      // `!opt.has_value()` fact): there is no contained object here to
      // hold any set at all, so no membership claim is owed. The
      // presence refusal OptionalNarrowing.cpp reports at this same
      // read is the site's complete answer — collecting a numeric site
      // here would judge a value that never flows, the same defect a
      // dead guard's then-branch avoids by not being traversed at all.
      if (optionalPresenceNotEstablished(optionalDerefTarget(Init),
                                         ActiveConditions))
        return;

      // `opt->member` — the arrow twin of the deref case above, gated
      // the same way and only for an actual std::optional receiver: a
      // container iterator's `it->second` takes the not-end premise
      // below instead ([optional.observe] again gives has_value() its
      // exact truth).
      if (OptionalArrowRead Arrow = optionalArrowTarget(Init);
          Arrow.Opt && isOptionalRecordType(Arrow.Opt->getType()) &&
          optionalPresenceNotEstablished(Arrow.Opt, ActiveConditions))
        return;

      // `*it` / `it->member` on a container iterator (a class receiver
      // that is NOT std::optional) whose enclosing conditions do not
      // establish it is off the end: [iterator.requirements.general]
      // defines `*i` only for i != end, so an unproven iterator has no
      // established element to judge either, the same gap the
      // raw-deref arm above closes for std::optional.
      // NullDereference/Guards.h owns the not-end premise (an `if (it
      // != end)` guard; the loop-condition reading is unreachable here
      // since LoopDepth == 0 means Init sits outside every loop);
      // reused here rather than re-derived, matching the presence read
      // NullDereference/Check.cpp performs at the SAME read for the
      // uninitialized-read/end-iterator refusal.
      if (CurrentBody) {
        const clang::ValueDecl *Iterator = overloadedStarTarget(Init);
        // `*opt` on a std::optional is NOT an iterator read: its presence
        // premise is has_value(), already answered by the deref arm at the
        // top of this block, and it has no `it != end` guard to find. The
        // arrow arm above excludes std::optional the same way; without the
        // same exclusion here every `*opt` site is dropped by the not-end
        // reading, which no optional fixture can satisfy.
        if (Iterator && isOptionalRecordType(Iterator->getType()))
          Iterator = nullptr;
        else if (!Iterator) {
          if (OptionalArrowRead Arrow = optionalArrowTarget(Init);
              Arrow.Opt && !isOptionalRecordType(Arrow.Opt->getType()))
            Iterator = Arrow.Opt;
        }
        if (Iterator) {
          clang::SourceManager &SM = Context.getSourceManager();
          if (!null_dereference::hasDominatingIteratorNotEndGuard(
                  CurrentBody, Init, Iterator, SM))
            return;
        }
      }
    }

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
  unsigned LoopDepth = 0;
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
