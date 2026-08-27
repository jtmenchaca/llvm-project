#include "ForeignEdge.h"
#include "ForeignEdge/Internal.h"
#include "DeclaredRefinement.h"
#include "DerivationTrace.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/* ── cross.3: recording the crossed window ───────────────────────────── */

/// Records the crossed [Lo, Hi] window at Site's scanned variable —
/// RefinedWindows.h's SignedWindow sink when the variable's own
/// declared type is a fixed-width signed integer (signedIntegerWindow
/// recognizes it), or FloatPremise.h's FloatWindow sink when it is
/// double/float (isBinaryFloatType) — the same sort-dispatch
/// FactExport.cpp's own numberCaseJson overload pair applies on the
/// PRODUCER side, mirrored here on the CONSUMER side. A scanned
/// variable of neither sort (an int the fact's own window does not fit
/// exactly, a non-arithmetic type, ...) records nothing — this unit's
/// own scan-site scope (a %lf format string reading a `double`, or an
/// integer scan reading a fixed-width int) already restricts which
/// variables reach this call, so an unreached sort here would be a
/// defect in that gate, not a case this function itself declines by
/// name.
void recordScannedWindow(const ForeignPopenSite &Site,
                          clang::ASTContext &Context, double Lo, double Hi) {
  clang::QualType T = Site.ScannedVar->getType();
  if (signedIntegerWindow(Context, T)) {
    recordRefinedWindow(Site.ScannedVar->getSourceRange(),
                         SignedWindow{static_cast<int64_t>(Lo),
                                      static_cast<int64_t>(Hi)},
                         T.getAsString());
    return;
  }
  if (isBinaryFloatType(T)) {
    recordRefinedFloatWindow(Site.ScannedVar->getSourceRange(),
                              FloatWindow{Lo, Hi}, T.getAsString());
  }
}

} // namespace

std::string ForeignFactPath(llvm::StringRef TargetPath) {
  return (TargetPath + ".facts.json").str();
}

void checkForeignEdges(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  clang::ASTContext &Context = Function->getASTContext();
  std::vector<ForeignPopenSite> Sites =
      collectForeignPopenSites(Context, *const_cast<clang::CompoundStmt *>(Body));

  for (const ForeignPopenSite &Site : Sites) {
    // The DISPATCH seam for this reader's own answer about Site,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // popen site rather than per function, since without a span open
    // declineSpan writes onto no span at all — the fact-unreadable
    // Report below then reported an undetermined whose trace carried
    // no declined span, a reported undetermined always naming a
    // blocking construct that this span is where it gets written down.
    // Opened at Site.PopenCall (Site.Loc's own construct), not
    // Site.ScanCall: DerivationTrace::open's own root-level line-scope
    // gate (touchesRequestedLine) refuses a span that does not touch
    // the traced line, and the fact-unreadable Report below fires at
    // Site.Loc — the popen() call's own line — while ScanCall is the
    // fscanf() several statements later, on a different line.
    SpanScope Span("foreign-edge", Site.PopenCall);

    // cross.6: read the sibling fact file — missing vs. unreadable are
    // told apart by readForeignFact's own two distinct Reason prefixes.
    std::string FactPath = ForeignFactPath(Site.TargetPath);
    std::string DisplayFactPath = ForeignFactPath(Site.DisplayTargetPath);
    std::string Reason;
    std::optional<ForeignFunctionFact> Fact =
        readForeignFact(FactPath, DisplayFactPath, Reason);
    if (!Fact) {
      // Reason's own leading token, up to its first colon, is the gate
      // ("foreign-edge-fact-missing" or "foreign-edge-fact-unreadable")
      // readForeignFact already named; the text after it is what this
      // site's own fact read held.
      size_t ColonAt = Reason.find(':');
      std::string Gate =
          ColonAt == std::string::npos ? Reason : Reason.substr(0, ColonAt);
      std::string Held = ColonAt == std::string::npos
                              ? Reason
                              : Reason.substr(ColonAt + 2);
      Report(Site.Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(Context, Gate, Site.ScanCall,
                                               Site.ScanCall, Held)));
      continue;
    }

    // cross.3/cross.4/cross.5: the return cases determine what the
    // scanned variable's own window is. This unit's own scan-site scope
    // (a %lf format string) reads a `double` — a number-cased return is
    // the shape cross.3 lowers; a return that ALSO carries a null case
    // is cross.5's absence arm, judged against the scanned variable's
    // OWN declared type (std::optional<double> admits it; a bare
    // `double` local does not, since a %lf scan into a bare double has
    // no representation for "the target returned nothing").
    bool HasNull = false;
    bool HasNumber = false;
    double NumberLo = 0.0, NumberHi = 0.0;
    bool MultipleNumberCases = false;
    for (const ForeignCase &Case : Fact->ReturnCases) {
      if (Case.CaseSort == ForeignCase::Sort::Null) {
        HasNull = true;
        continue;
      }
      if (Case.CaseSort == ForeignCase::Sort::Number) {
        if (HasNumber) {
          // more than one present number case — the hull IS the union,
          // but this unit reads only a single window per fact
          // (cross.3's own scope, mirroring FactExport.cpp's own
          // hull-on-write); union them here the same way, rather than
          // decline outright, since a union of windows is still a
          // window this unit's own subset asks can state.
          NumberLo = std::min(NumberLo, Case.Lo);
          NumberHi = std::max(NumberHi, Case.Hi);
          MultipleNumberCases = true;
          continue;
        }
        HasNumber = true;
        NumberLo = Case.Lo;
        NumberHi = Case.Hi;
        continue;
      }
      // a string/boolean/object present case: this unit's own popen/
      // fscanf %lf scope has no lowering for it — declined by name
      // below once every case has been walked, so a mixed
      // number-and-object return still names the unread arm rather
      // than silently dropping it.
      Report(Site.Loc,
             "undetermined: foreign-edge-return-sort-not-derived: " +
                 Fact->Name +
                 " states a return case this unit's popen/fscanf scan "
                 "does not lower (string/boolean/object)");
      HasNumber = false;
      break;
    }
    (void)MultipleNumberCases;
    if (!HasNumber && !HasNull) {
      continue; // the decline above already reported this site
    }
    if (!HasNumber && HasNull) {
      Report(Site.Loc,
             "undetermined: foreign-edge-return-sort-not-derived: " +
                 Fact->Name +
                 " states a return of null alone — no number case for "
                 "this unit's %lf scan to bind a window from");
      continue;
    }

    // cross.5: the absence arm. The BINDING that actually represents
    // the target's None/Some duality decides the verdict —
    // std::optional<T> admits the null case (determined fitting, no
    // report); a bare scalar refuses it (determined fire). fscanf's
    // own third argument is always a plain scalar's AddrOf ([cstdio.
    // syn]'s own contract — never a std::optional<T>*), so the
    // representing binding is not always Site.ScannedVar itself:
    // optionalBindingAfterScan looks forward in the same statement
    // list for a std::optional<T> local assigned directly FROM the
    // scanned scalar (the fixture's own `std::optional<double> result
    // = level;` shape) and, when found, judges THAT binding's type
    // instead — the scanned scalar's own type is the fallback only
    // when no such forward flow exists.
    const clang::VarDecl *OptionalBinding =
        optionalBindingAfterScan(Body, Site.ScanCall, Site.ScannedVar);
    const clang::VarDecl *RepresentingVar =
        OptionalBinding ? OptionalBinding : Site.ScannedVar;
    const clang::CXXRecordDecl *ScannedRecord =
        RepresentingVar->getType().getCanonicalType()->getAsCXXRecordDecl();
    bool ScannedIsOptional = isStdOptionalRecord(ScannedRecord);
    if (HasNull && !ScannedIsOptional) {
      Report(Site.Loc,
             "foreign-edge-absence-refused: " + Fact->Name +
                 " states a null return case, and the scanned binding "
                 "declares no std::optional<T> to represent it");
      continue;
    }
    // HasNull && ScannedIsOptional: determined fitting for that arm —
    // no report; the number arm (the has_value()==true case) still
    // proceeds through cross.3/cross.4 below over NumberLo/NumberHi.

    // cross.2: the OUTBOUND leg. Recognized here as a second literal
    // argument on the SAME popen() command line beyond the interpreter/
    // script words this unit already consumed for TargetPath — the
    // fixture corpus's own popen rows carry no such literal (the two
    // v-cross.cpp/consume_from_python.cpp shapes both read stdout only,
    // no argv-scalar/stdin write), so this unit's own outbound leg is
    // UNCONDITIONALLY the "no outbound channel" no-fire case today: no
    // value crosses OUT through popen's own argv-only interface in any
    // recognized row, so there is nothing here to fit-check or fire on
    // — mirrored on execFileSyncEdgeOf's own "no payload, no second
    // argv element" branch (fileCrossingOf), which is likewise not a
    // decline. A future row writing a literal into the command string
    // (or into the target's stdin before the popen call) is this
    // unit's own stated remainder for cross.2's fire path — the
    // fit-check machinery (kernelConfirmsSubset) already exists above
    // for cross.4 and is the same call cross.2's outbound ask would
    // make once such a row is recognized.

    // cross.4: a too-narrow declared return fires. Two independent
    // sources of a caller-side ceiling apply, tried in turn — an
    // early-return GUARD reading the scanned variable's own bounds
    // right after the scan (consume_from_python.cpp's own
    // too_narrow_call_designed_to_fire shape: `if (level < 0.0 || level
    // > 0.5) { return failure; }` immediately following the fscanf,
    // mirroring hasDominatingZeroGuard's own "statement immediately
    // following the construct" reading, restated for a two-sided
    // ceiling rather than a single excluded value) OR a declared
    // rfl::Validator<T, C...> (DeclaredRefinement.h::
    // readDeclaredValidator, C++'s own declared-refinement notation),
    // when the scanned binding carries one instead. This detection
    // runs REGARDLESS of the seam's own liveness — a found ceiling
    // with a dead seam is undetermined (the premise exists but cannot
    // be asked), never silently skipped the way "no ceiling at all"
    // is.
    std::optional<FloatWindow> Ceiling =
        guardCeilingAfterScan(Body, Site.ScanCall, Site.ScannedVar);
    if (!Ceiling) {
      std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
          Context, Site.ScannedVar->getType(), Site.ScannedVar->getSourceRange());
      if (Declared) {
        std::optional<SignedWindow> DeclaredWindow;
        for (const DeclaredConstraint &C : Declared->Constraints) {
          if (const auto *Bound = std::get_if<NumericBound>(&C)) {
            if (!DeclaredWindow)
              DeclaredWindow = SignedWindow{INT64_MIN, INT64_MAX};
            int64_t Threshold =
                Bound->Threshold +
                (Bound->Open
                     ? (Bound->BoundSide == NumericBound::Side::Lower ? 1 : -1)
                     : 0);
            if (Bound->BoundSide == NumericBound::Side::Lower)
              DeclaredWindow->Lo = std::max(DeclaredWindow->Lo, Threshold);
            else
              DeclaredWindow->Hi = std::min(DeclaredWindow->Hi, Threshold);
          }
        }
        if (DeclaredWindow)
          Ceiling = FloatWindow{static_cast<double>(DeclaredWindow->Lo),
                                 static_cast<double>(DeclaredWindow->Hi)};
      }
    }
    if (Ceiling) {
      if (!Seam || !Seam->IsLive()) {
        Report(Site.Loc,
               "undetermined: foreign-edge-return-too-narrow-not-derived: "
               "the kernel seam did not answer (the scanned binding states "
               "a ceiling, but the too-narrow premise could not be asked)");
        continue;
      }
      std::string CrossedWire = floatWindowWire(NumberLo, NumberHi);
      std::string CeilingWire = floatWindowWire(Ceiling->Lo, Ceiling->Hi);
      if (!kernelConfirmsSubset(*Seam, CrossedWire, CeilingWire)) {
        Report(Site.Loc,
               "foreign-edge-return-too-narrow: " + Fact->Name +
                   "'s crossed return does not sit inside the scanned "
                   "binding's own stated ceiling");
        continue;
      }
    }

    Span.answered("[" + std::to_string(NumberLo) + ", " +
                  std::to_string(NumberHi) + "]");
    recordScannedWindow(Site, Context, NumberLo, NumberHi);
  }
}

} // namespace clang::tidy::refined
