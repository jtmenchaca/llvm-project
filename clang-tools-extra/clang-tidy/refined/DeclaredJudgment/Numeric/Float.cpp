#include "DeclaredJudgment/Numeric/Float.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/GuardNaming.h"
#include "DeclaredJudgment/FlowFacts/SingleAssignment.h"
#include "DeclaredJudgment/Numeric/FloatGuards.h"
#include "DeclaredJudgment/Numeric/FloatTransfer.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
#include "FloatPremise.h"
#include "MathSuite.h"
#include "Powers.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// The set's own name at a diagnostic: the operation's SYMBOLIC
/// spelling when it states one the endpoints do not ("a k-ulp window
/// around 2"), the exact member list when the image reader proved one
/// ("{2, 3}"), and the plain interval otherwise.
std::string floatImageSpelling(const FloatImage &Image) {
  if (Image.Spelling)
    return *Image.Spelling;
  if (Image.Exact) {
    std::string Spelling = "{";
    for (std::size_t I = 0; I < Image.Exact->size(); ++I) {
      if (I != 0)
        Spelling += ", ";
      Spelling += floatEndpointSpelling((*Image.Exact)[I]);
    }
    return Spelling + "}";
  }
  return floatWindowSpelling(Image.Window);
}

std::optional<FloatImage> flowingFloatImage(clang::ASTContext &Context,
                                            KernelSeam *Seam,
                                            const ConstructionSite &Site) {
  const clang::Expr *Peeled = Site.Value->IgnoreParenImpCasts();
  std::vector<const clang::Expr *> TrueConditions;
  for (const GuardFact &Fact : Site.EnclosingConditions)
    if (Fact.Truth)
      TrueConditions.push_back(Fact.Cond);
  // pow first (Powers.cpp owns its own spec-pinned corners and its
  // repeated-multiplication window), then the <cmath> suite's image
  // reader, which now answers EVERY recognized name rather than
  // sin/cos/sqrt alone — so no operand-window pre-gate stands between
  // this judge and the answer. A name the suite does not read, or an
  // operand whose window it cannot derive, declines here and falls
  // through to the arms below.
  auto TryCall = [&](const clang::CallExpr *Call) -> std::optional<FloatImage> {
    if (std::optional<FloatImage> Pow =
            powCallImage(Context, Site.Body, Call, TrueConditions))
      return Pow;
    return mathCallImage(Context, Seam, Site.Body, Call, TrueConditions);
  };
  if (const auto *DirectCall = clang::dyn_cast<clang::CallExpr>(Peeled))
    if (std::optional<FloatImage> Image = TryCall(DirectCall))
      return Image;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled);
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || clang::isa<clang::ParmVarDecl>(Var) ||
      !Var->hasInit())
    return std::nullopt;
  if (localNamedInAnyCondition(*Var, Site.EnclosingConditions))
    return std::nullopt;
  const auto *Call =
      clang::dyn_cast<clang::CallExpr>(Var->getInit()->IgnoreParenImpCasts());
  if (!Call)
    return std::nullopt;
  return TryCall(Call);
}

/// True when some call in Body passes Var to a non-const lvalue-reference
/// parameter — the callee writes Var's storage through that reference, so
/// Var's declaration initializer is not its value at a later read.
/// `double parsed = 0; std::from_chars(first, last, parsed);` is the
/// shape: [charconv.from.chars] (specifications/cpp/source/text.tex line
/// 276) says "value is set to the parsed value," so parsed holds whatever
/// the text spelled, not the 0 it was declared with.
class ReferenceWrittenFinder
    : public clang::RecursiveASTVisitor<ReferenceWrittenFinder> {
public:
  explicit ReferenceWrittenFinder(const clang::VarDecl &Var) : Var(Var) {}
  bool VisitCallExpr(clang::CallExpr *Call) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!Callee)
      return true;
    unsigned Count =
        std::min<unsigned>(Call->getNumArgs(), Callee->getNumParams());
    for (unsigned I = 0; I != Count; ++I) {
      clang::QualType ParamType = Callee->getParamDecl(I)->getType();
      if (!ParamType->isLValueReferenceType())
        continue;
      if (ParamType.getNonReferenceType().isConstQualified())
        continue;
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Call->getArg(I)->IgnoreParenImpCasts());
      if (Ref && Ref->getDecl() == &Var)
        Found = true;
    }
    return true;
  }
  bool Found = false;

private:
  const clang::VarDecl &Var;
};

bool isReferenceWrittenLocal(const clang::VarDecl &Var,
                             const clang::CompoundStmt &Body) {
  ReferenceWrittenFinder Finder(Var);
  Finder.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return Finder.Found;
}

/// The `value` argument of a std::to_chars call in Body, when Body also
/// holds a std::from_chars writing Var — the source whose value a
/// to_chars/from_chars round trip recovers EXACTLY.
///
/// [charconv.to.chars] (specifications/cpp/source/text.tex lines 113-126):
/// the floating-point to_chars overloads taking no precision "ensure that
/// the string representation consists of the smallest number of characters
/// such that ... parsing the representation using the corresponding
/// from_chars function recovers value exactly." So `parsed` after the
/// round trip holds exactly what `x` held, and every window proved about
/// `x` transfers to `parsed` unchanged. The note pins the premise this
/// relies on — the guarantee holds when both calls run on the same
/// implementation, which one translation unit's two adjacent calls do.
///
/// Returns nothing unless the shape is unambiguous: exactly one to_chars
/// and one from_chars in Body, the from_chars writing Var. Anything else
/// (two round trips, a from_chars over text from elsewhere) declines, and
/// the caller falls back to the opaque-write refutation.
const clang::Expr *roundTripSourceFor(const clang::VarDecl &Var,
                                      const clang::CompoundStmt &Body) {
  class RoundTripFinder
      : public clang::RecursiveASTVisitor<RoundTripFinder> {
  public:
    explicit RoundTripFinder(const clang::VarDecl &Var) : Var(Var) {}
    bool VisitCallExpr(clang::CallExpr *Call) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      if (!Callee || !Callee->getIdentifier())
        return true;
      llvm::StringRef Name = Callee->getIdentifier()->getName();
      if (Name == "to_chars" && Call->getNumArgs() >= 3) {
        ++ToChars;
        Source = Call->getArg(2);
        return true;
      }
      if (Name == "from_chars" && Call->getNumArgs() >= 3) {
        ++FromChars;
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Call->getArg(2)->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Var)
          WritesVar = true;
      }
      return true;
    }
    unsigned ToChars = 0;
    unsigned FromChars = 0;
    bool WritesVar = false;
    const clang::Expr *Source = nullptr;

  private:
    const clang::VarDecl &Var;
  };
  RoundTripFinder Finder(Var);
  Finder.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  if (Finder.ToChars != 1 || Finder.FromChars != 1 || !Finder.WritesVar)
    return nullptr;
  return Finder.Source;
}

} // namespace

std::optional<FloatWindow>
declaredFloatWindow(const std::vector<DeclaredConstraint> &Constraints) {
  std::optional<double> Lo;
  std::optional<double> Hi;
  bool Found = false;
  for (const DeclaredConstraint &Constraint : Constraints) {
    const NumericBound *Bound = std::get_if<NumericBound>(&Constraint);
    if (!Bound)
      continue;
    Found = true;
    if (Bound->Open)
      return std::nullopt;
    double Threshold = static_cast<double>(Bound->Threshold);
    if (Bound->BoundSide == NumericBound::Side::Lower)
      Lo = Lo ? std::max(*Lo, Threshold) : Threshold;
    else
      Hi = Hi ? std::min(*Hi, Threshold) : Threshold;
  }
  if (!Found)
    return std::nullopt;
  return FloatWindow{Lo.value_or(-std::numeric_limits<double>::infinity()),
                     Hi.value_or(std::numeric_limits<double>::infinity())};
}

bool judgeFloatWindowSite(clang::ASTContext &Context, KernelSeam *Seam,
                          const ConstructionSite &Site, const ReportFn &Report) {
  clang::SourceLocation Loc = Site.Value->getBeginLoc();
  std::optional<FloatWindow> DeclaredWindow =
      declaredFloatWindow(Site.Declared.Constraints);
  if (!DeclaredWindow) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s declared set carries no closed NumericBound window "
                    "to judge against — an open (Exclusive) float bound is "
                    "not read by this unit, the same no-invented-epsilon "
                    "floor DeclaredRefinement.h states for its own int-only "
                    "window seeding)");
    return true;
  }

  if (std::optional<FloatImage> Image =
          flowingFloatImage(Context, Seam, Site)) {
    if (Image->NaNOnly) {
      Report(Loc, "declared-refinement-containment-refuted: a value of type "
                  "'{NaN}' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      floatWindowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }
    // An EXACT member list decides membership member by member: the
    // hull can escape the declared window while every member sits
    // inside it (std::floor over [0, 1] is exactly {0, 1}, both inside
    // Unit, and the hull [0, 1] agrees here — but the members are what
    // the claim is about, so they are what is judged).
    bool Escapes = Image->AdmitsNaN;
    if (!Escapes && Image->Exact) {
      for (double Member : *Image->Exact)
        if (Member < DeclaredWindow->Lo || Member > DeclaredWindow->Hi)
          Escapes = true;
    } else if (!Escapes) {
      Escapes = Image->Window.Lo < DeclaredWindow->Lo ||
                Image->Window.Hi > DeclaredWindow->Hi;
    }
    if (Escapes) {
      Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                      floatImageSpelling(*Image) +
                      "' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      floatWindowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }
    return true;
  }

  if (Site.Body) {
    std::vector<const clang::Expr *> TrueConditions;
    for (const GuardFact &Fact : Site.EnclosingConditions)
      if (Fact.Truth)
        TrueConditions.push_back(Fact.Cond);
    if (std::optional<FloatWindow> Flowing = floatOperandWindow(
            Context, *Site.Body, Site.Value, TrueConditions)) {
      if (Flowing->Lo >= DeclaredWindow->Lo &&
          Flowing->Hi <= DeclaredWindow->Hi)
        return true;
      Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                      floatWindowSpelling(*Flowing) +
                      "' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      floatWindowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }
  }

  // The transfer ladder: the flowing expression's own value set, derived
  // through binary arithmetic, the conversion casts, and the recognized
  // seed calls (FloatTransfer.h). This is the arm that answers a value
  // built from other values rather than read straight off a literal, a
  // parameter, or a single call — `x + y`, `x / 4`, `1e308 * 10`,
  // `static_cast<double>(static_cast<float>(x))`, `std::stod("0.5")`, a
  // uniform draw. It carries the three non-finite binary64 members a
  // FloatWindow cannot, so a division by a zero-admitting set refuses
  // with the infinities named rather than declining.
  if (std::optional<FloatSet> Flowing = transferFloat(Context, Site, Site.Value)) {
    if (Flowing->Undefined) {
      Report(Loc, "the conversion is undefined behavior ([conv.fpint]) — no "
                  "value set exists");
      return true;
    }
    // A set with no members at all: the expression producing it never
    // returns (std::stod of text holding no number always throws), so no
    // value reaches this construction and nothing is owed — the same
    // dead-arm rule the guard-family composition below applies.
    if (!Flowing->HasFinite && !Flowing->PlusInfinity &&
        !Flowing->MinusInfinity && !Flowing->NaN)
      return true;
    // An exact member list decides member by member, the same rule the
    // FloatImage arm above already applies: the hull can escape a
    // declared window while every member sits inside it, and the members
    // are what the claim is about.
    bool Admitted = Flowing->onlyFinite();
    if (Admitted && Flowing->Exact) {
      for (double Member : *Flowing->Exact)
        if (Member < DeclaredWindow->Lo || Member > DeclaredWindow->Hi)
          Admitted = false;
    } else if (Admitted) {
      Admitted = Flowing->Window.Lo >= DeclaredWindow->Lo &&
                 Flowing->Window.Hi <= DeclaredWindow->Hi;
    }
    if (Admitted)
      return true;
    Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                    floatSetSpelling(*Flowing) +
                    "' is not assignable to type '" +
                    declaredTypeName(Site.Declared) + "' (" +
                    floatWindowSpelling(*DeclaredWindow) +
                    ") — the flowing set admits values outside the "
                    "declared set");
    return true;
  }

  // A local whose one initializer is a double-returning call NO reader
  // models (std::stod of unread text, an external function) carries that
  // call's whole return sort — every finite double, both infinities, and
  // NaN. No window derivation is needed to refuse it: the full sort
  // escapes every finite declared window, the same reasoning the bare
  // parameter arm below applies one hop earlier. The sentence says
  // 'double' rather than spelling the sort out, because what is known
  // here is the DECLARED RETURN TYPE and nothing narrower — an unread
  // call is opaque, not a set this unit derived.
  if (Site.Body) {
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Site.Value->IgnoreParenImpCasts())) {
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
        if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var) &&
            Var->hasInit() && isBinaryFloatType(Var->getType()) &&
            isSingleAssignmentLocal(*Var, *Site.Body) &&
            !localNamedInAnyCondition(*Var, Site.EnclosingConditions)) {
          const auto *Call = clang::dyn_cast<clang::CallExpr>(
              Var->getInit()->IgnoreParenImpCasts());
          // Only an UNMODELED call: a recognized <cmath> call already
          // answered through flowingFloatImage above, and a call whose
          // window floatOperandWindow reads answered through the arm
          // above that. Reaching here means no reader claimed it.
          if (Call && Call->getType()->isFloatingType()) {
            Report(Loc,
                   "declared-refinement-containment-refuted: a value of type "
                   "'" +
                       Var->getType().getAsString() +
                       "' is not assignable to type '" +
                       declaredTypeName(Site.Declared) + "' (" +
                       floatWindowSpelling(*DeclaredWindow) +
                       ") — the flowing set admits values outside the "
                       "declared set");
            return true;
          }
        }
      }
    }
  }

  // A local written through a non-const reference by a call no reader
  // models carries that call's whole output sort — every finite double,
  // both infinities, and NaN — for the same reason the call-initialized
  // arm above does: the write is opaque, so nothing narrower than the
  // variable's own declared sort is known. `double parsed = 0;
  // std::from_chars(first, last, parsed);` then `Unit u = parsed;` is the
  // shape; the initializer 0 is NOT the answer, because
  // [charconv.from.chars] sets parsed to the parsed value. Ungarded reads
  // only: a two-sided guard on the local is read by the arm below.
  if (Site.Body) {
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Site.Value->IgnoreParenImpCasts())) {
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
        if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var) &&
            isBinaryFloatType(Var->getType()) &&
            isReferenceWrittenLocal(*Var, *Site.Body) &&
            !localNamedInAnyCondition(*Var, Site.EnclosingConditions)) {
          // A to_chars/from_chars round trip recovers its source EXACTLY
          // ([charconv.to.chars]), so the local carries the source's own
          // window rather than the opaque full sort. When the source is a
          // guarded parameter, that window is what decides this site.
          if (const clang::Expr *Source =
                  roundTripSourceFor(*Var, *Site.Body)) {
            std::vector<const clang::Expr *> TrueConditions;
            for (const GuardFact &Fact : Site.EnclosingConditions)
              if (Fact.Truth)
                TrueConditions.push_back(Fact.Cond);
            if (const auto *SourceRef = clang::dyn_cast<clang::DeclRefExpr>(
                    Source->IgnoreParenImpCasts())) {
              if (const auto *SourceVar =
                      clang::dyn_cast<clang::VarDecl>(SourceRef->getDecl())) {
                if (std::optional<FloatFacts> Facts = floatGuardFacts(
                        *SourceVar, Site.EnclosingConditions)) {
                  if (Facts->Exact && Facts->Exact->empty())
                    return true;
                  if (!Facts->AdmitsNaN && Facts->Lo >= DeclaredWindow->Lo &&
                      Facts->Hi <= DeclaredWindow->Hi)
                    return true;
                }
              }
            }
          }
          bool IsSingle =
              Var->getType().getCanonicalType()->isSpecificBuiltinType(
                  clang::BuiltinType::Float);
          Report(Loc,
                 std::string("declared-refinement-containment-refuted: a value "
                             "of type '") +
                     (IsSingle ? "ℝ₃₂" : "ℝ₆₄") +
                     " ∪ {+∞, −∞, NaN}' is not assignable to type '" +
                     declaredTypeName(Site.Declared) + "' (" +
                     floatWindowSpelling(*DeclaredWindow) +
                     ") — the flowing set admits values outside the "
                     "declared set");
          return true;
        }
      }
    }
  }

  // The guard-family composition: a bare double/float parameter OR LOCAL
  // whose enclosing guards — equality, inequality, truthiness, membership,
  // the sort predicates, ordering bounds on either truth side, and the
  // early-exit fall-throughs Collect already records as {C, false} —
  // fold into one FloatFacts carrier. That carrier states things the
  // closed finite FloatWindow above cannot: an exact member list, a
  // half-infinite interval, whether NaN survived, whether ±0 was
  // subtracted. Judged against the declared window here; declined whole
  // (floatGuardFacts returns nothing) when any leaf naming the variable
  // is a shape FloatGuards.cpp does not read, since a wrong refusal
  // costs more than an undetermined.
  //
  // A LOCAL is read here on the same terms as a parameter: a two-sided
  // band guard proves the same window either way, and it is what the
  // guard arm owes a local whose value arrived opaquely (through a
  // reference write, say) and was then guarded — the unguarded twin of
  // that local is refuted by the reference-write arm above.
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Site.Value->IgnoreParenImpCasts())) {
    if (const auto *Param = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (isBinaryFloatType(Param->getType()) &&
          localNamedInAnyCondition(*Param, Site.EnclosingConditions)) {
        if (std::optional<FloatFacts> Facts =
                floatGuardFacts(*Param, Site.EnclosingConditions)) {
          bool IsSingle =
              Param->getType().getCanonicalType()->isSpecificBuiltinType(
                  clang::BuiltinType::Float);
          std::string SortName = IsSingle ? "float" : "double";
          if (Facts->Exact && Facts->Exact->empty())
            // Every member the guards named was already excluded — the
            // arm is dead, so no value reaches this construction and
            // nothing is owed.
            return true;
          // An infinite endpoint fails its own comparison here (-inf is
          // never >= a finite declared Lo), so an unbounded side refutes
          // without a separate test. NaN is checked outright: no
          // declared NumericBound window admits it.
          bool Admitted = !Facts->AdmitsNaN &&
                          Facts->Lo >= DeclaredWindow->Lo &&
                          Facts->Hi <= DeclaredWindow->Hi;
          if (Admitted)
            return true;
          Report(Loc,
                 "declared-refinement-containment-refuted: a value of type '" +
                     floatFactsSpelling(*Facts, SortName) +
                     "' is not assignable to type '" +
                     declaredTypeName(Site.Declared) + "' (" +
                     floatWindowSpelling(*DeclaredWindow) +
                     ") — the flowing set admits values outside the "
                     "declared set");
          return true;
        }
      }
    }
  }

  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Site.Value->IgnoreParenImpCasts())) {
    if (const auto *Param =
            clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl())) {
      if (isBinaryFloatType(Param->getType()) &&
          !localNamedInAnyCondition(*Param, Site.EnclosingConditions)) {
        bool IsSingle = Param->getType()
                            .getCanonicalType()
                            ->isSpecificBuiltinType(clang::BuiltinType::Float);
        Report(Loc,
               std::string("declared-refinement-containment-refuted: a value "
                           "of type '") +
                   (IsSingle ? "ℝ₃₂" : "ℝ₆₄") +
                   " ∪ {+∞, −∞, NaN}' is not assignable to type '" +
                   declaredTypeName(Site.Declared) + "' (" +
                   floatWindowSpelling(*DeclaredWindow) +
                   ") — the flowing set admits values outside the "
                   "declared set");
        return true;
      }
    }
  }

  return false;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
