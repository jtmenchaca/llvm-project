//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "SwitchEnumWindow.h"
#include "EnumWindow.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// One RecursiveASTVisitor collecting every `switch` whose condition
/// is a bare (cast/paren-peeled) read of a ParmVarDecl of enum type,
/// and that carries at least one `default` arm — the shape this unit
/// reads. Every other switch shape (no default arm, a non-enum
/// condition, a condition that is not a bare parameter read) is left
/// uncollected rather than approximated. Each case label's own integer
/// value is read via constant evaluation (Expr::EvaluateAsInt), which
/// handles however clang wraps an enumerator reference in a case label
/// (DeclRefExpr to the EnumConstantDecl, possibly under a ConstantExpr
/// node) without this unit needing to enumerate that wrapping itself.
/// A case label that does not evaluate to a constant int drops the
/// whole switch from collection: the label recognition needed to build
/// the enumerator oneOf is incomplete, so this unit declines rather
/// than stating a partial oneOf.
class SwitchCollector : public clang::RecursiveASTVisitor<SwitchCollector> {
public:
  struct Found {
    const clang::SwitchStmt *Switch;
    const clang::EnumDecl *Enum;
    std::vector<int64_t> CaseValues;
    const clang::Expr *Condition;
  };

  explicit SwitchCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitSwitchStmt(clang::SwitchStmt *Switch) {
    const clang::Expr *Cond = Switch->getCond();
    if (!Cond)
      return true;
    Cond = Cond->IgnoreParenImpCasts();
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Cond);
    if (!Ref || !clang::isa<clang::ParmVarDecl>(Ref->getDecl()))
      return true;

    const auto *EnumTy = Ref->getType()->getAs<clang::EnumType>();
    if (!EnumTy)
      return true;
    const clang::EnumDecl *Enum = EnumTy->getDecl();

    bool HasDefault = false;
    bool EveryLabelEvaluated = true;
    std::vector<int64_t> CaseValues;
    for (const clang::SwitchCase *SC = Switch->getSwitchCaseList(); SC;
         SC = SC->getNextSwitchCase()) {
      if (clang::isa<clang::DefaultStmt>(SC)) {
        HasDefault = true;
        continue;
      }
      const auto *Case = clang::dyn_cast<clang::CaseStmt>(SC);
      if (!Case) {
        EveryLabelEvaluated = false;
        continue;
      }
      clang::Expr::EvalResult Result;
      if (Case->getLHS()->isValueDependent() ||
          !Case->getLHS()->EvaluateAsInt(Result, Context)) {
        EveryLabelEvaluated = false;
        continue;
      }
      CaseValues.push_back(Result.Val.getInt().getSExtValue());
    }

    if (!HasDefault || !EveryLabelEvaluated || CaseValues.empty())
      return true;

    Switches.push_back({Switch, Enum, std::move(CaseValues), Cond});
    return true;
  }

  std::vector<Found> Switches;

private:
  clang::ASTContext &Context;
};

} // namespace

void checkSwitchEnumWindows(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  SwitchCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const SwitchCollector::Found &Found : Collector.Switches) {
    clang::SourceLocation Loc = Found.Switch->getBeginLoc();

    std::optional<SignedWindow> Window =
        enumUnderlyingWindow(Function->getASTContext(), *Found.Enum);
    if (!Window) {
      Report(Loc,
             "undetermined: enum-underlying-window-not-derived (the enum's "
             "underlying type is not fixed, or its width is not one "
             "signedIntegerWindow reads — enum.5's minimal-width rule is "
             "not modeled)");
      continue;
    }

    if (!Seam || !Seam->IsLive()) {
      Report(Loc,
             "undetermined: enum-underlying-window-not-derived (the kernel "
             "seam did not answer — the case labels' oneOf could not be "
             "confirmed to sit inside the derived window)");
      continue;
    }

    // The default arm's residual window is stated as "the derived
    // window minus the case-label oneOf" (windowMinusOneOfWire) — a
    // sound statement only if the case-label values actually sit
    // inside the derived window in the first place (a case label
    // outside the enum's own derived window would make "window minus
    // labels" describe the wrong set). kernel_scalar_subset(labels,
    // window) asks exactly that containment question; a confirmed
    // subset:true is what licenses treating the difference wire as the
    // default arm's real residual admissible set.
    std::string LabelsWire = oneOfWire(Found.CaseValues);
    std::string WindowWire = windowWire(Window->Lo, Window->Hi);
    std::optional<std::string> Answer =
        Seam->Ask2("kernel_scalar_subset", LabelsWire, WindowWire);
    if (!Answer) {
      Report(Loc,
             "undetermined: enum-underlying-window-not-derived (the kernel "
             "seam did not answer — the subset question returned nothing)");
      continue;
    }
    if (Answer->find(R"("subset":true)") == std::string::npos) {
      Report(Loc,
             "undetermined: enum-underlying-window-not-derived (the kernel "
             "did not confirm the case labels sit inside the derived "
             "window)");
      continue;
    }

    // subset:true — the case-label oneOf is confirmed to sit inside the
    // derived underlying-type window, so the default arm's residual is
    // now a sound, stated set: the derived window minus that oneOf.
    // ResidualWire is that statement (unused beyond construction today —
    // nothing downstream reads a per-arm window yet — but building it is
    // what "the construct is modeled" means for this unit: the residual
    // CAN be spelled, not merely asserted). The construct is modeled:
    // emit no diagnostic, mirroring GuardedDivide's
    // satisfied-premise shape. The determined interval fact the position
    // store can carry is *Window itself — the switch condition's own
    // confirmed admissible range. The residual (Window minus the
    // case-label oneOf) is a difference form, not an interval, so it
    // stays a wire string rather than folding into a SignedWindow —
    // the same reasoning GuardedDivide.cpp's determined-path comment
    // gives for its own excluded-value case.
    std::string ResidualWire =
        windowMinusOneOfWire(Window->Lo, Window->Hi, Found.CaseValues);
    (void)ResidualWire;
    recordRefinedWindow(Found.Condition->getSourceRange(), *Window,
                        Found.Enum->getIntegerType().getAsString());
  }
}

} // namespace clang::tidy::refined
