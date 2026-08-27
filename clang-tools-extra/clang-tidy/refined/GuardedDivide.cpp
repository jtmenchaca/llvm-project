#include "GuardedDivide.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Peels casts/parens down to a DeclRefExpr naming a ParmVarDecl, or
/// nullptr — signedParam (WindowNarrowing.h) restricted here to the
/// divisor position, the same "read the parameter a set rides on"
/// shape PLAN.md's no-notation path assumes (a plain type IS the
/// seed, no notation needed).
const clang::ParmVarDecl *divisorParam(const clang::Expr *E) {
  return signedParam(E);
}

/// True when Cond is `divisor == 0` or `0 == divisor` — the guard
/// shape d-ub-axis.cpp's guarded_divide row states: "if (divisor ==
/// 0) { return 0; }".
bool isEqualsZeroGuard(const clang::Expr *Cond, const clang::ParmVarDecl *Divisor) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_EQ)
    return false;

  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();

  auto isZeroLiteral = [](const clang::Expr *E) {
    if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E))
      return IL->getValue() == 0;
    return false;
  };

  if (divisorParam(LHS) == Divisor && isZeroLiteral(RHS))
    return true;
  if (divisorParam(RHS) == Divisor && isZeroLiteral(LHS))
    return true;
  return false;
}

// integerLiteralValue, applyComparisonBound, and narrowWindowByCondition
// moved to WindowNarrowing.h/.cpp (names and doc comments unchanged)
// once SignedOverflow.cpp and GuardedIndex.cpp needed the same window
// arithmetic this unit first built.

/// True when S is (or, for a CompoundStmt, ends in) a `throw` —
/// [except.throw]'s own control-transfer, the same terminates-the-arm
/// reading DeclaredJudgment.cpp's own armStatementTerminates and
/// CallResultWindow.cpp's own statementIsThrow already give a switch
/// arm / a callee's own branch. Restated here (rather than shared)
/// since this file owns no header those two already include.
bool isThrowStatement(const clang::Stmt *S) {
  if (!S)
    return false;
  if (const auto *E = clang::dyn_cast<clang::Expr>(S))
    return clang::isa<clang::CXXThrowExpr>(E->IgnoreParenImpCasts());
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(S))
    return !Compound->body_empty() &&
           isThrowStatement(Compound->body_back());
  return false;
}

/// True when Then unconditionally leaves the CONTINUATION below the
/// guard — a `return` as the sole statement (or the sole statement of
/// a compound `{ return ...; }`), OR a `throw` (E1.branch.cpp's own
/// guarded_zero_check row: `if (x == 0) { throw ...; }` —
/// [except.throw]: a thrown branch never falls through to the
/// division below, discharging the SAME "this arm never reaches the
/// continuation" premise a `return` does, so the fall-through's own
/// divisor window is narrowed by the guard exactly as it would be
/// after an early return). Anything else (the branch falls through)
/// does not discharge the premise for the CONTINUATION, so this stays
/// narrow rather than approximating.
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then) || isThrowStatement(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return Compound->size() == 1 &&
           (clang::isa<clang::ReturnStmt>(*Compound->body_begin()) ||
            isThrowStatement(*Compound->body_begin()));
  }
  return false;
}

/// Walks the statements preceding Division inside Body's own top-level
/// compound statement (the function body itself — the fixture's
/// guard sits directly in the function, not nested in an unrelated
/// block) for an `if (divisor == 0) { return ...; }` guard that
/// dominates Division. Mirrors the fixture's own shape rather than a
/// general dominance computation: the first statement-list walk the
/// other adapters' condition-tree folds start from.
bool hasDominatingZeroGuard(const clang::CompoundStmt *Body,
                             const clang::Expr *Division,
                             const clang::ParmVarDecl *Divisor) {
  for (const clang::Stmt *S : Body->body()) {
    if (S == Division || S->getSourceRange().fullyContains(Division->getSourceRange())) {
      // Reached the division's own statement (or the statement
      // containing it) without finding a guard before it.
      return false;
    }
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse())
      continue;
    if (isEqualsZeroGuard(If->getCond(), Divisor) && thenAlwaysReturns(If->getThen()))
      return true;
  }
  return false;
}

// windowWire moved to WindowNarrowing.h/.cpp (verbatim) once
// EnumWindow.cpp needed the same wire shape.

/// The wire literal for the single-element set {0} — the forbidden
/// divisor value the division axis excludes, as a `oneOf` singleton
/// (encodeForm's `.OneOf w` ⇒ `{"form":"oneOf","w":[...]}` spelling,
/// boundary/encode_sets.lean). WindowNarrowing.h's oneOfWire(0) states
/// the same wire; this constant stays a plain string since GuardedDivide's
/// forbidden value is always exactly {0}, never a caller-supplied list.
const char *const ZeroSetWire = R"({"forms":[{"form":"oneOf","w":[{"num":0,"exp":0}]}]})";

/// The wire literal for Lo..Hi MINUS {0} — the guard-narrowed divisor
/// window the fall-through past `if (divisor == 0) { return ...; }`
/// carries, as a `difference` form wrapping the plain window and the
/// same `oneOf` singleton at 0 (encodeForm's `.Difference A B` ⇒
/// `{"form":"difference","A":...,"B":...}` spelling,
/// boundary/encode_sets.lean). WindowNarrowing.h's windowMinusOneOfWire
/// generalizes this to an arbitrary value list; this wrapper pins that
/// list to {0} for the division axis's own forbidden value.
std::string windowMinusZeroWire(int64_t Lo, int64_t Hi) {
  return windowMinusOneOfWire(Lo, Hi, {0});
}

/// One RecursiveASTVisitor collecting every BinaryOperator(BO_Div)
/// whose RHS names a signed-integer-typed ParmVarDecl, alongside the
/// enclosing function's top-level CompoundStmt so the guard search
/// has a statement list to walk.
class DivisionCollector : public clang::RecursiveASTVisitor<DivisionCollector> {
public:
  struct Found {
    const clang::BinaryOperator *Division;
    const clang::ParmVarDecl *Divisor;
    SignedWindow Window;
    /// The conditions of every `if` whose THEN-branch encloses this
    /// division — each one holds wherever the division runs, so each
    /// may narrow the divisor's window.
    std::vector<const clang::Expr *> EnclosingConditions;
  };

  explicit DivisionCollector(clang::ASTContext &Context) : Context(Context) {}

  /// Tracks the then-branch conditions on the way down so a division
  /// found below knows which guards hold where it runs. The else-branch
  /// is walked without the condition: the condition is FALSE there, and
  /// this reads only the true-side narrowing.
  bool TraverseIfStmt(clang::IfStmt *If) {
    if (If->getCond() && If->getThen()) {
      ActiveConditions.push_back(If->getCond());
      bool Continue = TraverseStmt(If->getThen());
      ActiveConditions.pop_back();
      if (!Continue)
        return false;
    }
    if (If->getElse())
      return TraverseStmt(If->getElse());
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Div)
      return true;
    const clang::ParmVarDecl *Divisor = divisorParam(BO->getRHS());
    if (!Divisor)
      return true;
    std::optional<SignedWindow> Window =
        signedIntegerWindow(Context, Divisor->getType());
    if (!Window)
      return true;
    Divisions.push_back({BO, Divisor, *Window, ActiveConditions});
    return true;
  }

  std::vector<Found> Divisions;

private:
  clang::ASTContext &Context;
  std::vector<const clang::Expr *> ActiveConditions;
};

} // namespace

void checkGuardedDivides(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  DivisionCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const DivisionCollector::Found &Found : Collector.Divisions) {
    // The DISPATCH seam for this reader's own answer about Found,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // division rather than per function, since without a span open
    // declineSpan writes onto no span at all — the two
    // division-by-a-window-admitting-zero Reports below then reported
    // an undetermined whose trace carried no declined span, a reported
    // undetermined always naming a blocking construct that this span
    // is where it gets written down.
    SpanScope Span("guarded-divide", Found.Division);
    clang::SourceLocation Loc = Found.Division->getBeginLoc();
    // A guard the division sits INSIDE narrows the divisor's window by
    // its own comparisons — `if (divisor >= 1 && divisor <= 100)` puts
    // the division on [1, 100]. That narrowed window is a plain window,
    // asked of the kernel exactly as the difference-form window below
    // is: the walk states the bounds the guard proves and lets the
    // disjointness decider say whether 0 survives.
    SignedWindow Narrowed = Found.Window;
    bool NarrowedByEnclosure = false;
    for (const clang::Expr *Cond : Found.EnclosingConditions) {
      if (narrowWindowByCondition(Cond, Found.Divisor, Narrowed))
        NarrowedByEnclosure = true;
    }
    bool Guarded =
        hasDominatingZeroGuard(Body, Found.Division, Found.Divisor);
    if (!Guarded && !NarrowedByEnclosure) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(),
                     "division-by-a-window-admitting-zero", Found.Division,
                     Found.Division->getRHS(),
                     "no dominating guard excludes 0 from the divisor's "
                     "window")));
      continue;
    }

    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "division axis's definedness premise could not be asked)");
      continue;
    }

    // The guard's own shape (`if (divisor == 0) { return ...; }`)
    // fixes what the fall-through's divisor window is: the plain
    // type window with the single equality it tested excluded — the
    // `difference` wire windowMinusZeroWire spells. The kernel ask
    // that actually determines something is whether THAT narrowed
    // window still admits 0 — kernel_scalar_disjoint against {0},
    // the direct wire-level statement of "does the divisor's window
    // admit the forbidden value" (findings/resource-and-layout-domains.md
    // §2). The walk does not assume the difference construction
    // discharges the premise by construction; the kernel's own
    // disjointness decider is asked to confirm it, so a refusal or an
    // unanswered seam still surfaces as undetermined.
    // An enclosing comparison guard states plain bounds, so its window
    // wires as the plain window. An early-return equality guard removes
    // one value from the whole type window, which is the difference
    // form. A body carrying both narrows by the bounds and then removes
    // the tested value.
    std::string NarrowedWire =
        NarrowedByEnclosure
            ? (Guarded ? windowMinusZeroWire(Narrowed.Lo, Narrowed.Hi)
                       : windowWire(Narrowed.Lo, Narrowed.Hi))
            : windowMinusZeroWire(Found.Window.Lo, Found.Window.Hi);
    std::optional<std::string> Answer =
        Seam->Ask2("kernel_scalar_disjoint", NarrowedWire, ZeroSetWire);
    if (!Answer) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "disjointness question returned nothing)");
      continue;
    }
    // A refusal (an {"error": ...} object) or a returned false both
    // mean the premise was not proven discharged — undetermined,
    // naming the same blocking construct as the no-guard case, since
    // from the walk's point of view the definedness premise is still
    // open either way.
    if (Answer->find(R"("disjoint":true)") == std::string::npos) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(),
                     "division-by-a-window-admitting-zero", Found.Division,
                     Found.Division->getRHS(),
                     "the kernel did not confirm the guarded window "
                     "excludes 0")));
      continue;
    }
    // disjoint:true — the guard is confirmed to discharge the
    // division axis's definedness premise. Determined defined: emit no diagnostic,
    // mirroring checkBandPremises' satisfied-premise
    // shape. What the position store records is the plain enclosure
    // window the walk itself proved (Narrowed, when a comparison guard
    // narrowed it, else the parameter's own type window) — the interval
    // SignedWindow can state exactly. The confirmed "and 0 is excluded"
    // fact is a difference-form statement (windowMinusZeroWire), not an
    // interval, so it is not folded into this [Lo, Hi] record; the
    // store carries only what a plain window can say soundly.
    SignedWindow Determined = NarrowedByEnclosure ? Narrowed : Found.Window;
    Span.answered(declared_judgment::windowSpelling(Determined));
    recordRefinedWindow(Found.Divisor->getSourceRange(), Determined,
                        Found.Divisor->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
