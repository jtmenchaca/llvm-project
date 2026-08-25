#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "DeclaredJudgment/FlowFacts/ParamCompoundAssign.h"
#include "DeclaredJudgment/FlowFacts/RawPointerDeref.h"
#include "DeclaredJudgment/FlowFacts/SwitchArms.h"
#include "DeclaredRefinement.h"
#include "RelationalFacts.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

std::optional<SignedWindow>
flowingWindow(clang::ASTContext &Context, const clang::Expr *Init,
              const std::vector<GuardFact> &EnclosingConditions,
              const std::vector<CaseArmContext> &EnclosingCaseArms,
              const clang::CompoundStmt *Body) {
  if (std::optional<int64_t> Literal = integerLiteralValue(Init))
    return SignedWindow{*Literal, *Literal};

  if (const auto *Deref = clang::dyn_cast<clang::UnaryOperator>(
          Init->IgnoreParenImpCasts());
      Deref && Deref->getOpcode() == clang::UO_Deref) {
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Deref->getSubExpr()->IgnoreParenImpCasts()))
      if (const auto *PointerVar =
              clang::dyn_cast<clang::ValueDecl>(Ref->getDecl()))
        if (PointerVar->getType()->isPointerType())
          return rawPointerDerefWindow(Context, PointerVar,
                                       EnclosingConditions);
  }

  const clang::ParmVarDecl *Param = signedParam(Init);
  if (!Param)
    return std::nullopt;
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, Param->getType());
  if (!Window) {
    if (std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
            Context, Param->getType(), Param->getSourceRange()))
      if (!Declared->UnderlyingType.isNull() &&
          Declared->UnderlyingType->isIntegerType())
        Window = declaredNumericWindow(Context, Declared->UnderlyingType,
                                       Declared->Constraints);
  }
  if (!Window)
    return std::nullopt;
  for (const GuardFact &Fact : EnclosingConditions) {
    if (Fact.Truth)
      narrowWindowByCondition(Fact.Cond, Param, *Window);
    else
      narrowWindowByConditionFalse(Fact.Cond, Param, *Window);
  }
  if (std::optional<RelationalOperand> ParamOperand =
          relationalOperandOf(Init)) {
    std::vector<const clang::Expr *> TrueConditions;
    for (const GuardFact &Fact : EnclosingConditions)
      if (Fact.Truth)
        TrueConditions.push_back(Fact.Cond);
    std::vector<RelationalFact> Facts = collectRelationalFacts(TrueConditions);
    auto OtherOperandWindow =
        [&](const RelationalOperand &Other) -> std::optional<SignedWindow> {
      return relationalOperandLiteralWindow(Context, Other, TrueConditions);
    };
    auto OtherReassigned = [&](const RelationalOperand &Other) -> bool {
      return nameReassignedBetween(Body, Other, {}, Init->getBeginLoc());
    };
    *Window = relationallyTightenedWindow(*ParamOperand, *Window, Facts,
                                          OtherOperandWindow, OtherReassigned);
  }
  if (Body && !foldParamCompoundAssignmentsUpTo(*Param, *Body,
                                                Init->getBeginLoc(), Context,
                                                *Window))
    return std::nullopt;
  for (const CaseArmContext &Arm : EnclosingCaseArms) {
    if (!Arm.Valid || !Arm.SwitchCond)
      continue;
    if (signedParam(Arm.SwitchCond->IgnoreParenImpCasts()) != Param)
      continue;
    if (!Arm.IsDefault) {
      int64_t ArmLo = Arm.LabelValues.front();
      int64_t ArmHi = Arm.LabelValues.front();
      for (int64_t Value : Arm.LabelValues) {
        if (Value < ArmLo)
          ArmLo = Value;
        if (Value > ArmHi)
          ArmHi = Value;
      }
      if (ArmLo > Window->Lo)
        Window->Lo = ArmLo;
      if (ArmHi < Window->Hi)
        Window->Hi = ArmHi;
    } else {
      bool Changed = true;
      while (Changed && Window->Lo <= Window->Hi) {
        Changed = false;
        for (const clang::SwitchCase *Listed = Arm.Switch->getSwitchCaseList();
             Listed; Listed = Listed->getNextSwitchCase()) {
          const auto *Case = clang::dyn_cast<clang::CaseStmt>(Listed);
          if (!Case || Case->getRHS())
            continue;
          std::optional<int64_t> Value =
              caseLabelValue(Context, Case->getLHS());
          if (!Value)
            continue;
          if (*Value == Window->Lo) {
            Window->Lo++;
            Changed = true;
          }
          if (*Value == Window->Hi) {
            Window->Hi--;
            Changed = true;
          }
        }
      }
    }
    if (Window->Lo > Window->Hi)
      return std::nullopt;
  }
  return Window;
}

std::optional<SignedWindow>
guardedLocalWindow(clang::ASTContext &Context, const clang::VarDecl &Var,
                   const std::vector<GuardFact> &EnclosingConditions,
                   const clang::CompoundStmt *Body,
                   clang::SourceLocation UseLoc) {
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, Var.getType());
  if (!Window)
    return std::nullopt;
  for (const GuardFact &Fact : EnclosingConditions) {
    if (Fact.Truth)
      narrowWindowByCondition(Fact.Cond, &Var, *Window);
    else
      narrowWindowByConditionFalse(Fact.Cond, &Var, *Window);
  }
  // A guard relating the local to ANOTHER name (`decoded == v`) states
  // no literal bound, so the loop above reads nothing from it — but the
  // relational ledger does, and it already names a local as an operand
  // (RelationalOperand covers any ValueDecl). This is the same
  // tightening block the parameter path above runs, over the same
  // Facts, so a local guarded against a windowed parameter inherits
  // that parameter's window exactly as one parameter guarded against
  // another already does.
  RelationalOperand LocalOperand{&Var, nullptr};
  std::vector<const clang::Expr *> TrueConditions;
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth)
      TrueConditions.push_back(Fact.Cond);
  std::vector<RelationalFact> Facts = collectRelationalFacts(TrueConditions);
  auto OtherOperandWindow =
      [&](const RelationalOperand &Other) -> std::optional<SignedWindow> {
    return relationalOperandLiteralWindow(Context, Other, TrueConditions);
  };
  auto OtherReassigned = [&](const RelationalOperand &Other) -> bool {
    return nameReassignedBetween(Body, Other, {}, UseLoc);
  };
  *Window = relationallyTightenedWindow(LocalOperand, *Window, Facts,
                                        OtherOperandWindow, OtherReassigned);
  return Window;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
