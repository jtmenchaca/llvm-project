//
// The RefinedTS/RefinedCpp mount point: a clang-tidy check that runs
// under both clangd (live) and standalone clang-tidy (batch) with no
// duplicated analysis, per packages/cpp/PLAN.md. This is the mount
// skeleton only — the walk that determines refinement facts is not
// wired in yet.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDCHECK_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDCHECK_H

#include "../ClangTidyCheck.h"
#include "DerivationTrace.h"
#include <memory>
#include <string>

namespace clang::tidy::refined {

/// Reads the IEEE-754 band premises off the translation unit's
/// LangOptions and, when any premise the kernel's binary64 theory
/// relies on is refused, names the flag responsible. Also walks every
/// FunctionDecl body with a counting visitor — the mount point the
/// walk itself grows into; nothing is determined from that walk yet.
/// When the KernelPath option is set, also asks the kernel one real
/// question (kernel_scalar_empty) to prove the seam loads, owns the
/// dylib on its owner thread, and answers in-process.
class RefinedCheck : public ClangTidyCheck {
public:
  RefinedCheck(StringRef Name, ClangTidyContext *Context)
      : ClangTidyCheck(Name, Context),
        KernelPath(Options.get("KernelPath", "")),
        FactExportPath(Options.get("FactExportPath", "")),
        FactExportCalls(Options.get("FactExportCalls", "")),
        ProjectRoot(Options.get("ProjectRoot", "")),
        TraceVerdict(Options.get("TraceVerdict", "")),
        Timing(Options.get("Timing", false)) {
    if (!Options.get("Explain", "").empty())
      this->configurationDiag(
          "option 'refined-check.Explain' was renamed: use "
          "'refined-check.TraceVerdict'");
  }

  void registerMatchers(ast_matchers::MatchFinder *Finder) override;
  void check(const ast_matchers::MatchFinder::MatchResult &Result) override;
  void storeOptions(ClangTidyOptions::OptionMap &Opts) override;

  /// When the Timing option is set, prints one stderr line with the
  /// kernel seam's process-wide totals (construction time, time inside
  /// asks, ask count) after all matches for the TU have run — the
  /// granular split clang-tidy's own --enable-check-profile cannot see
  /// inside this check.
  void onEndOfTranslationUnit() override;

private:
  /// Reads FastMath/UnsafeFPMath/NoHonorNaNs/NoHonorInfs off LangOpts
  /// and emits one diagnostic per refused IEEE premise. The
  /// finite-math condition is FastMath || (NoHonorInfs && NoHonorNaNs),
  /// the exact expression InitPreprocessor.cpp uses for
  /// __FINITE_MATH_ONLY__ (LangOptions has no FiniteMathOnly field).
  void checkBandPremises(const LangOptions &LangOpts);

  /// Traverses every FunctionDecl body with a stub visitor that counts
  /// what it visits. Determines nothing; the walk mounts here later.
  void countFunctionBody(const FunctionDecl *Function);

  /// Calls into the guarded-divide unit (GuardedDivide.h::
  /// checkGuardedDivides): finds every integer division whose divisor
  /// is a fixed-width signed parameter and determines whether a
  /// dominating `if (divisor == 0) { return ...; }` guard discharges
  /// the division axis's definedness premise, asking the kernel seam
  /// when KernelPath is set. Emits a diagnostic naming the blocking
  /// construct when undetermined; emits no diagnostic when the guard is confirmed
  /// to exclude 0.
  void runGuardedDivideCheck(const FunctionDecl *Function);

  /// Calls into the signed-overflow unit (SignedOverflow.h::
  /// checkSignedOverflows): finds every addition of two fixed-width
  /// signed integer parameters and determines whether the operands'
  /// windows admit a sum outside the addition's own result type
  /// window. Emits a diagnostic naming signed-overflow-on-addition when
  /// the derived window does not fit; emits no diagnostic when it does. No kernel
  /// seam is asked — the fits/doesn't-fit comparison is two int64
  /// comparisons the walk reads locally today.
  void runSignedOverflowCheck(const FunctionDecl *Function);

  /// Calls into the guarded-index unit (GuardedIndex.h::
  /// checkGuardedIndices): finds every subscript of a local fixed-size
  /// array by a fixed-width signed integer parameter and determines
  /// whether the index's window (narrowed by any enclosing if-guard
  /// comparisons) is a subset of the array's valid [0, size-1] window.
  /// Emits a diagnostic naming out-of-bounds-array-index when it is
  /// not; emits no diagnostic when it is.
  void runGuardedIndexCheck(const FunctionDecl *Function);

  /// Calls into the switch-enum-window unit (SwitchEnumWindow.h::
  /// checkSwitchEnumWindows): finds every `switch` over a fixed-width
  /// signed-integer-underlying-type enum parameter with a `default`
  /// arm, derives the enum's underlying-type window (EnumWindow.h::
  /// enumUnderlyingWindow, cpp-pins.md enum.2), and asks the kernel
  /// seam's `kernel_scalar_subset` whether the switch's own case-label
  /// oneOf sits inside that derived window — the premise that licenses
  /// stating the default arm's residual (the derived window minus the
  /// case-label oneOf). Emits a diagnostic naming
  /// enum-underlying-window-not-derived when the enum's underlying
  /// type is not fixed or the kernel does not confirm the containment;
  /// emits no diagnostic when it does.
  void runSwitchEnumWindowCheck(const FunctionDecl *Function);

  /// Calls into the use-after-move unit (UseAfterMove.h::
  /// checkUseAfterMove): finds a single, no-aliasing local
  /// (value-typed, no pointers/fields) moved via `std::move` and then
  /// read again later in the same statement list, and asks the kernel
  /// seam whether the moved-from tag is disjoint from the live state.
  /// Emits a diagnostic naming use-after-move when confirmed, or a
  /// kernel-seam failure reason when Seam is null/not live/does not
  /// answer for a recognized move+use pair.
  void runUseAfterMoveCheck(const FunctionDecl *Function);

  /// Calls into the lock-discipline unit (LockDiscipline.h::
  /// checkLockDiscipline): runs clang's own Thread Safety Analysis over
  /// the function's CFG and relays every fact it reports (mutex not
  /// held, double lock, unmatched unlock, and the other
  /// ThreadSafetyHandler categories) as a diagnostic. No kernel seam is
  /// asked — the fact is fully determined by clang's own
  /// annotation-driven capability analysis, per
  /// findings/resource-and-layout-domains.md §5's ranking, unit 3.
  void runLockDisciplineCheck(const FunctionDecl *Function);

  /// Calls into the integral-conversion unit (IntegralConversion.h::
  /// checkIntegralConversions): recognizes the narrowing static_cast,
  /// unsigned wraparound subtraction, and mixed-signedness addition
  /// shapes and reports each designed undetermined by its construct
  /// name; a widening cast or bool→int conversion is derived as a fit
  /// (the identity / {0,1} window) and stays silent. No kernel seam is
  /// asked — recognition and naming only, per cpp-pins.md's conv rows.
  void runIntegralConversionCheck(const FunctionDecl *Function);

  /// Calls into the bool-sort-crossing unit (BoolSortCrossing.h::
  /// checkBoolSortCrossings): finds every bool-typed VarDecl whose
  /// initializer reads straight off a fixed-width signed integer
  /// ParmVarDecl and fires bool-sort-crossing-assignment — the sort law
  /// that an int-sorted value, narrowed or not, is never a subset of
  /// the boolean sort absent a named int-to-bool refinement fold. No
  /// kernel seam is asked; no enclosing guard narrowing is read (the
  /// verdict does not depend on the source's window).
  void runBoolSortCrossingCheck(const FunctionDecl *Function);

  /// Calls into the enumerator-set unit (EnumeratorSet.h::
  /// checkEnumeratorSets): the closed-enumerator-set axis (cpp-pins.md
  /// enum.1), distinct from runSwitchEnumWindowCheck's underlying-type
  /// window. A constant cast into an enum type asks the kernel seam's
  /// membership against the declared enumerators' oneOf; a
  /// default-less switch over an enum with an unconsumed declared
  /// enumerator fires missing-enumerator-arm, decided locally from the
  /// EnumDecl and the case list.
  void runEnumeratorSetCheck(const FunctionDecl *Function);

  /// Calls into the string-index-bounds unit (StringIndexBounds.h::
  /// checkStringIndexBounds): std::string element access whose index
  /// window is not provably inside [0, length) — a literal receiver's
  /// exact length decides exactly; a parameter receiver is decided by
  /// the i >= 0 && i < s.size() guard shape over the same receiver.
  /// The alphabet axis (cpp-pins.md str.1, ruled open) is not touched.
  /// No kernel seam is asked.
  void runStringIndexBoundsCheck(const FunctionDecl *Function);

  /// Calls into the float-premise unit (FloatPremise.h::
  /// checkFloatPremises): recognizes four float-axis shapes (a plain
  /// addition, division by a literal zero, a NaN-admitting comparison,
  /// and the same addition under a refused fast-math band) and reports
  /// which of the two premise-blocking names or two not-yet-built-
  /// member names applies. No kernel seam is asked.
  void runFloatPremiseCheck(const FunctionDecl *Function);

  /// Calls into the local-escape unit (LocalEscape.h::checkLocalEscapes):
  /// a returned pointer/reference that designates the function's own
  /// automatic storage is a decided fire ([basic.stc.auto]); escape
  /// shapes the unit does not read are named per construct. No kernel
  /// seam is asked.
  void runLocalEscapeCheck(const FunctionDecl *Function);

  /// Calls into the uninitialized-read unit (UninitializedRead.h::
  /// checkUninitializedReads): a scalar/pointer local read before any
  /// assignment on straight-line or both-arms-join paths is a decided
  /// fire ([dcl.init], [basic.indet]); arrays, statics, aggregates, and
  /// address-taken locals are named per construct. No kernel seam is
  /// asked.
  void runUninitializedReadCheck(const FunctionDecl *Function);

  /// Calls into the null-dereference unit (NullDereference.h::
  /// checkNullDereferences): a dereference of a provably-null local is
  /// a decided fire ([expr.unary.op]); an unknown-null-state pointer is
  /// undetermined unless a dominating guard excludes null; smart
  /// pointers, pointer arithmetic, and aliasing are named per
  /// construct. No kernel seam is asked.
  void runNullDereferenceCheck(const FunctionDecl *Function);

  /// Calls into the heap-discipline unit (HeapDiscipline.h::
  /// checkHeapDiscipline): after delete, a use is a decided
  /// use-after-free and a second delete a decided double-free
  /// ([expr.delete], [basic.life]); reassignment clears the dead mark;
  /// escapes are named per construct. No kernel seam is asked.
  void runHeapDisciplineCheck(const FunctionDecl *Function);

  /// Calls into the iterator-invalidation unit (IteratorInvalidation.h::
  /// checkIteratorInvalidation): over a local std::vector, an
  /// unconditionally-invalidating mutator (erase/clear/shrinking
  /// resize) followed by an iterator use is a decided fire
  /// ([vector.modifiers], [sequence.reqmts]); growth mutators are
  /// undetermined (reallocation-not-excluded); other containers are
  /// named per construct. No kernel seam is asked.
  void runIteratorInvalidationCheck(const FunctionDecl *Function);

  /// Surface rows h/i/j/p (AggregateMemberShape, CompoundAssignmentWindow,
  /// ChronoDurationWindow, WeakPointerLock, BinaryDataWindow): per-function
  /// value derivations over brace-init members, compound assignment,
  /// chrono durations, weak_ptr locks, and byte arrays. No kernel seam.
  void runAggregateMemberShapeCheck(const FunctionDecl *Function);
  void runCompoundAssignmentWindowCheck(const FunctionDecl *Function);
  void runChronoDurationWindowCheck(const FunctionDecl *Function);
  void runWeakPointerLockCheck(const FunctionDecl *Function);
  void runBinaryDataWindowCheck(const FunctionDecl *Function);

  /// Surface row s (LanguageSurface): recognition of templates,
  /// constexpr/consteval, and concept constraints, once per TU.
  void runLanguageSurfaceCheck(const TranslationUnitDecl *TU);

  /// Calls into the declared-refinement unit (DeclaredRefinement.h::
  /// checkDeclaredRefinements): finds every field/parameter/local whose
  /// declared type reads as `rfl::Validator<T, C...>` (directly, or
  /// through the `rfl::Pattern` alias shape, or as a bare
  /// `rfl::Literal<...>`), reads each constraint's own template
  /// arguments (Minimum/Maximum/ExclusiveMinimum/ExclusiveMaximum/
  /// EqualTo/NotEqualTo, Size, Pattern, Literal), and reports what it
  /// recognized. A numeric bound constraint also seeds
  /// RefinedWindows.h's sink with the field's derived [Lo, Hi] (integer
  /// underlying types only). AnyOf/AllOf/OneOf composition is named as
  /// a decline (composition-not-read) rather than read. No kernel seam
  /// is asked — this unit's floor is recognition, not judgment. Unlike
  /// the other six runX Check methods, this one is called ONCE PER TU
  /// (alongside checkBandPremises/probeKernelSeam in check()), not once
  /// per FunctionDecl: reflect-cpp's own fields sit at namespace/class
  /// scope, never inside a function body, so the per-function matcher
  /// would never reach them.
  void runDeclaredRefinementCheck(const TranslationUnitDecl *TU);

  /// Loads the seam at KernelPath (lazily, once per process per
  /// distinct path, guarded by a mutex in RefinedCheck.cpp) and asks
  /// kernel_scalar_empty over a fixed wire literal. Emits one
  /// diagnostic naming the failing stage if the load or the ask does
  /// not answer; stays quiet otherwise.
  void probeKernelSeam();

  /// Calls into the fact-export unit (FactExport.h::exportFacts) when
  /// FactExportPath is set: derives entry/return windows for the TU's
  /// qualifying functions through WindowNarrowing's existing readers
  /// (fixed-width signed integers only — a function any reader cannot
  /// fully derive is omitted, and a TU whose named entry function does
  /// not qualify writes no file at all) and writes the ruled
  /// cases-schema fact artifact to FactExportPath. FactExportCalls
  /// names the harness's entry-point function for the surface's own
  /// calls field. Called once per TU; disabled (the default) when
  /// FactExportPath is empty.
  void runFactExport(const TranslationUnitDecl *TU);

  /// Ext rows 1–3 (ExternalModule.h::checkExternalCalls): a call to a
  /// bodiless function declared outside ProjectRoot is an external
  /// crossing — judged against a sibling <library>.manifest.json and
  /// served by a <producer>.facts.json in the checked file's directory,
  /// else named. ProjectRoot defaults to the main file's directory.
  void runExternalModuleCheck(const FunctionDecl *Function);

  /// Cross rows 1/3/4/5/6 (ForeignEdge.h::checkForeignEdges): a
  /// popen()+fscanf crossing reads its target's sibling facts.json,
  /// carries the return window back to the scanned binding, fires a
  /// too-narrow ceiling by kernel subset, and judges the absence arm.
  void runForeignEdgeCheck(const FunctionDecl *Function);

  /// Math rows 1–3 (MathSuite.h::checkMathSuite) and loop rows 1–3
  /// (LoopWalk.h::checkLoopWalk): the <cmath> suite's exact/bracketed
  /// images and domain-error fires; counted accumulation loops lowered
  /// to the kernel's loop IR. Both ask the seam when KernelPath is set.
  void runMathSuiteCheck(const FunctionDecl *Function);
  void runLoopWalkCheck(const FunctionDecl *Function);

  /// String rows 1/2/5 (StringSets.h, StringMethodWindows.h,
  /// IsoDatetimeOutput.h): regex membership through the seam; substr/
  /// find/toupper/tolower windows; ISO grammars on std::format output.
  void runStringSetsCheck(const FunctionDecl *Function);
  void runStringMethodWindowsCheck(const FunctionDecl *Function);

  /// Arith rows 1–3, 5–7 (Arithmetic.h, Remainder.h,
  /// ExactValueArithmetic.h, Bitwise.h, Shifts.h, Powers.h); arith.8's
  /// congruence derivation is consumed inside IntegralConversion.cpp.
  void runArithmeticChecks(const FunctionDecl *Function);

  /// Declare rows 1–9 (DeclaredJudgment.h): construction-site judgment
  /// against reflect-cpp declared sets through the seam. Once per TU.
  void runDeclaredJudgmentCheck(const TranslationUnitDecl *TU);

  /// Surface rows a–g (StatementWalk.h, CallResultWindow.h,
  /// FunctionValueRecognition.h, OptionalNarrowing.h,
  /// StaticMemberWindow.h, PairConstructionWindow.h). No kernel seam.
  void runSurfaceValueChecks(const FunctionDecl *Function);

  /// Date rows 1–6 (ChronoInstant.h, ChronoCalendar.h): <chrono> instants,
  /// durations, calendar validity/arithmetic/weekday, literal parsing.
  void runChronoChecks(const FunctionDecl *Function);

  const std::string KernelPath;
  const std::string FactExportPath;
  const std::string FactExportCalls;
  const std::string ProjectRoot;

  /// `refined-check.TraceVerdict: "<path>:<line>"` — when set, the whole TU
  /// walk runs under an active derivation trace scoped to that line,
  /// and the schema-valid trace JSON is written to stderr at end of
  /// translation unit (packages/tests/DERIVATION-TRACE.md, "Entry
  /// points"). Empty (the default) leaves the trace pointer null and
  /// the walk unaffected — the gating is a null test, not a branch
  /// through every seam.
  const std::string TraceVerdict;

  const bool Timing;

  /// The trace built under the TraceVerdict option, or null. Built on the
  /// first match for the TU and emitted at end of translation unit.
  std::unique_ptr<DerivationTrace> Trace;
};

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDCHECK_H
