#include "DeclaredJudgment/Numeric/Integer.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts.h"
#include "DeclaredJudgment/Numeric/Float.h"
#include "DeclaredJudgment/Numeric/FloatToInt.h"
#include "DeclaredJudgment/Numeric/Transfer.h"
#include "DeclaredJudgment/Numeric/TruncGuard.h"
#include "DeclaredRefinement.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <variant>

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgeNumericSite(clang::ASTContext &Context, KernelSeam *Seam,
                      const ConstructionSite &Site, const ReportFn &Report) {
  // An rfl::EqualTo/NotEqualTo constraint states a window the same way a
  // Minimum/Maximum pair does (declaredNumericWindow folds all three
  // into one [Lo, Hi]), so a declared set built from them is judged by
  // this same window ladder — `TrueLiteral` is bool's [0, 1] pinned to
  // [1, 1].
  bool WindowOnly = true;
  for (const DeclaredConstraint &Constraint : Site.Declared.Constraints) {
    if (!std::holds_alternative<NumericBound>(Constraint) &&
        !std::holds_alternative<EqualityConstraint>(Constraint)) {
      WindowOnly = false;
      break;
    }
  }
  if (!WindowOnly || Site.Declared.Constraints.empty())
    return false;

  clang::SourceLocation Loc = Site.Value->getBeginLoc();
  if (Site.Declared.UnderlyingType.isNull()) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s underlying type is not an integer type — this "
                    "unit's window judgment is scoped to integer sorts, "
                    "the same floor DeclaredRefinement.cpp's own "
                    "window-seeding draws)");
    return true;
  }
  if (!Site.Declared.UnderlyingType->isIntegerType()) {
    if (isBinaryFloatType(Site.Declared.UnderlyingType)) {
      if (judgeFloatWindowSite(Context, Seam, Site, Report))
        return true;
      Report(Loc, "undetermined: declared-refinement-judgment-not-attempted "
                  "(" +
                      Site.TargetName +
                      "'s flowing value is not a recognized <cmath> or "
                      "std::pow call, literal, guarded parameter, or "
                      "straight-line local with a derivable finite float "
                      "window)");
      return true;
    }
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s underlying type is not an integer type — this "
                    "unit's window judgment is scoped to integer sorts, "
                    "the same floor DeclaredRefinement.cpp's own "
                    "window-seeding draws)");
    return true;
  }
  std::optional<SignedWindow> DeclaredWindow = declaredNumericWindow(
      Context, Site.Declared.UnderlyingType, Site.Declared.Constraints);
  if (!DeclaredWindow) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s declared set carries no bound or equality "
                    "constraint to judge against)");
    return true;
  }

  const clang::VarDecl *FlowingLocal = nullptr;
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Site.Value->IgnoreParenImpCasts()))
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
      if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var))
        FlowingLocal = Var;

  TransferredImage FirstPass =
      computeTransferred(Context, Site, Site.Value);
  std::optional<SignedWindow> Transferred = FirstPass.Window;

  if (!isLiteralExpr(Site.Value) && !signedParam(Site.Value) &&
      !(FlowingLocal && Site.Body) && !Transferred &&
      !isRawPointerDerefExpr(Site.Value)) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing value is neither a literal nor a single "
                    "windowed local — this unit reads only those two "
                    "straight-line shapes)");
    return true;
  }

  if (std::optional<int64_t> Literal = integerLiteralValue(Site.Value)) {
    if (*Literal < DeclaredWindow->Lo || *Literal > DeclaredWindow->Hi) {
      Report(Loc, "declared-refinement-value-out-of-range: " +
                      Site.TargetName + "'s value " + std::to_string(*Literal) +
                      " is outside its declared window " +
                      windowSpelling(*DeclaredWindow) +
                      " (a decided defect, not an open question — both the "
                      "value and the declared window are compile-time "
                      "constants)");
    }
    return true;
  }

  std::optional<SignedWindow> Flowing;
  if (Transferred) {
    Flowing = Transferred;
  } else if (FlowingLocal && Site.Body && !isLiteralExpr(Site.Value) &&
             !signedParam(Site.Value)) {
    Flowing = localVarWindowAtUse(Context, *Site.Body, *FlowingLocal,
                                  Site.Value->getBeginLoc());
    if (!Flowing)
      Flowing = loopCounterWindowAt(Context, *Site.Body, *FlowingLocal,
                                    Site.Value->getBeginLoc(),
                                    Site.EnclosingConditions,
                                    Site.EnclosingCaseArms);
    if (!Flowing)
      Flowing = loopAccumulatorWindowAfter(Context, *Site.Body, *FlowingLocal,
                                           Site.Value->getBeginLoc(),
                                           Site.EnclosingConditions,
                                           Site.EnclosingCaseArms);
    if (!Flowing && FlowingLocal->hasInit() &&
        isSingleAssignmentLocal(*FlowingLocal, *Site.Body) &&
        !localNamedInAnyCondition(*FlowingLocal, Site.EnclosingConditions)) {
      TransferredImage SecondPass = computeTransferred(
          Context, Site, FlowingLocal->getInit()->IgnoreParenImpCasts());
      Flowing = SecondPass.Window;
    }
    // Nothing above read where the local's value came FROM. The guards
    // enclosing the use still say what it is HERE — `if (decoded >= 0
    // && decoded <= 150)` proves [0, 150] for `decoded` inside the arm
    // whether the value arrived from a call, a join of two branch
    // assignments, or anywhere else, and an unguarded local still
    // carries its declared type's own range ([basic.fundamental]).
    // Last, so every tighter derivation above wins when it answers.
    //
    // Skipped when the two arms below (a trunc-equality-guarded cast
    // from an unbounded double, a float-to-integer conversion) name the
    // flowing set: each states the operand's OWN set — 'ℤ within
    // double's range', the destination type by name — which is the
    // truer sentence for that value than the destination type's own
    // numeric range this fallback would spell.
    if (!Flowing &&
        !truncEqualityGuardedUnboundedCast(Context, Site.Value, *FlowingLocal,
                                           Site.EnclosingConditions) &&
        !floatToIntOutcome(Context, Site, Site.Value))
      Flowing = guardedLocalWindow(Context, *FlowingLocal,
                                   Site.EnclosingConditions, Site.Body,
                                   Site.Value->getBeginLoc());
  } else {
    Flowing = flowingWindow(Context, Site.Value, Site.EnclosingConditions,
                            Site.EnclosingCaseArms, Site.Body);
  }
  if (!Flowing) {
    if (FlowingLocal && Site.Body &&
        truncEqualityGuardedUnboundedCast(Context, Site.Value, *FlowingLocal,
                                          Site.EnclosingConditions)) {
      Report(Loc, "declared-refinement-containment-refuted: a value of type "
                  "'ℤ within double's range' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      windowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }
    // A float-to-integer conversion the truncated-window arm did not
    // answer ([conv.fpint]). Two outcomes it can still name: the
    // truncated value provably cannot be represented, so no value set
    // exists at all; or the operand is an unbounded double, so nothing
    // narrower than the destination type's own range is claimable and
    // that range escapes every declared window narrower than it.
    if (std::optional<FloatToIntOutcome> Conversion =
            floatToIntOutcome(Context, Site, Site.Value)) {
      if (Conversion->Undefined) {
        Report(Loc, "the conversion of " + Conversion->OperandText + " to " +
                        Conversion->DestinationName +
                        " is undefined behavior ([conv.fpint]) — no value set "
                        "exists");
        return true;
      }
      Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                      Conversion->DestinationName +
                      "' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      windowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }

    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing local's window could not be derived)");
    return true;
  }
  if (Flowing->Lo > Flowing->Hi)
    return true;
  if (Flowing->Exact) {
    bool AllAdmitted = true;
    for (int64_t Member : *Flowing->Exact) {
      if (Member < DeclaredWindow->Lo || Member > DeclaredWindow->Hi) {
        AllAdmitted = false;
        break;
      }
    }
    if (!AllAdmitted) {
      Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                      exactSetSpelling(*Flowing->Exact) +
                      "' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      windowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
    }
    return true;
  }
  if (!Seam || !Seam->IsLive()) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — containment in " +
                    Site.TargetName + "'s declared window " +
                    windowSpelling(*DeclaredWindow) + " could not be asked)");
    return true;
  }
  std::string FlowingWire = windowWire(Flowing->Lo, Flowing->Hi);
  std::string DeclaredWire =
      windowWire(DeclaredWindow->Lo, DeclaredWindow->Hi);
  std::optional<std::string> Answer =
      Seam->Ask2("kernel_scalar_subset", FlowingWire, DeclaredWire);
  if (!Answer) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — the subset question "
                "returned nothing)");
    return true;
  }
  if (Answer->find(R"("subset":true)") == std::string::npos) {
    Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                    windowSpelling(*Flowing) + "' is not assignable to type '" +
                    declaredTypeName(Site.Declared) + "' (" +
                    windowSpelling(*DeclaredWindow) +
                    ") — the flowing set admits values outside the declared "
                    "set");
    return true;
  }
  return true;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
