#include "RefinedCheck.h"
#include "AggregateMemberShape.h"
#include "Arithmetic.h"
#include "BinaryDataWindow.h"
#include "Bitwise.h"
#include "BoolSortCrossing.h"
#include "CallResultWindow.h"
#include "ChronoCalendar.h"
#include "ChronoInstant.h"
#include "DeclaredJudgment.h"
#include "ExactValueArithmetic.h"
#include "FunctionValueRecognition.h"
#include "OptionalNarrowing.h"
#include "PairConstructionWindow.h"
#include "StatementWalk.h"
#include "StaticMemberWindow.h"
#include "Powers.h"
#include "Remainder.h"
#include "Shifts.h"
#include "ChronoDurationWindow.h"
#include "CompoundAssignmentWindow.h"
#include "DeclaredRefinement.h"
#include "ExternalModule.h"
#include "ForeignEdge.h"
#include "LanguageSurface.h"
#include "LoopWalk.h"
#include "MathSuite.h"
#include "WeakPointerLock.h"
#include "EnumeratorSet.h"
#include "FactExport.h"
#include "FloatPremise.h"
#include "GuardedDivide.h"
#include "GuardedIndex.h"
#include "HeapDiscipline.h"
#include "IntegralConversion.h"
#include "IsoDatetimeOutput.h"
#include "IteratorInvalidation.h"
#include "KernelSeam.h"
#include "LambdaCaptureWindow.h"
#include "LocalEscape.h"
#include "LockDiscipline.h"
#include "NullDereference.h"
#include "SignedOverflow.h"
#include "StringIndexBounds.h"
#include "StringMethodWindows.h"
#include "StringSets.h"
#include "SwitchEnumWindow.h"
#include "UninitializedRead.h"
#include "UseAfterMove.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/ASTMatchers/ASTMatchFinder.h"
#include "clang/Basic/LangOptions.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/Support/Format.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/raw_ostream.h"
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <unordered_map>

using namespace clang::ast_matchers;

namespace clang::tidy::refined {

namespace {

/// Counts what it visits per FunctionDecl body. This is the mount
/// point the walk grows into; it determines nothing on its own.
class CountingVisitor : public RecursiveASTVisitor<CountingVisitor> {
public:
  unsigned StmtCount = 0;

  bool VisitStmt(Stmt *S) {
    ++StmtCount;
    return true;
  }
};

/// The one-tuple emptiness question, lifted verbatim from the `impossible`
/// wire literal in
/// refined-ts-go/internal/refinedts/kernelbridge/instantiate_kernel_test.go
/// (TestEmptinessOnTheOneTupleLayer): z.intersection(z.number().max(5),
/// z.number().min(10)) — the empty set, so the answer's "empty" field is
/// true whenever the kernel decides it correctly.
const char *const ProbeWire =
    R"({"forms":[{"form":"atMost","a":{"num":5,"exp":0}},)"
    R"({"form":"atLeast","a":{"num":10,"exp":0}}]})";

/// One KernelSeam per distinct KernelPath, shared across every
/// RefinedCheck instance and translation unit in the process — a
/// fresh ClangTidyCheck is constructed per TU, but the owner thread
/// and its dlopen'd dylib are process-lifetime state, the same
/// sharing contract kernelbridge.LoadKernel keeps for the Go bridge's
/// callers. Guarded by SeamsMutex; built lazily on first use.
std::mutex SeamsMutex;
/// DELIBERATELY LEAKED at process exit: a seam owns a live Lean
/// runtime (owner thread + dlopen'd dylib), and that runtime registers
/// thread- and process-lifetime state whose teardown is outside its
/// contract — destroying the map at static destruction stopped the
/// owner thread, whose exit ran Lean's thread-specific destructors
/// against the system allocator and aborted the whole process
/// (measured under the dylib-linked build; the static link only
/// masked it). The OS reclaims everything at exit; the Go bridge
/// keeps the same never-unload contract for its own kernel handle.
auto &Seams = *new std::unordered_map<std::string, std::unique_ptr<KernelSeam>>();

/// Returns the seam for Path, constructing it under SeamsMutex the
/// first time this process asks for that path.
KernelSeam &seamForPath(const std::string &Path) {
  std::lock_guard<std::mutex> Lock(SeamsMutex);
  auto It = Seams.find(Path);
  if (It == Seams.end())
    It = Seams.emplace(Path, std::make_unique<KernelSeam>(Path)).first;
  return *It->second;
}

} // namespace

void RefinedCheck::registerMatchers(MatchFinder *Finder) {
  // One match per TU for the band premises, one match per function
  // body for the counting walk — the premises are a per-TU fact, not
  // a per-function one, so they are read once regardless of how many
  // functions the TU declares.
  Finder->addMatcher(translationUnitDecl().bind("refined-tu"), this);
  Finder->addMatcher(
      functionDecl(hasBody(stmt())).bind("refined-function"), this);
}

void RefinedCheck::check(const MatchFinder::MatchResult &Result) {
  // The TraceVerdict option installs the trace for the whole walk. Every
  // dispatch seam's SpanScope reads it; unset, activeTrace() stays null
  // and each scope is one null test. `<path>:<line>` — the path names
  // the position the trace explains and the line scopes which spans are
  // recorded; a bare line number is accepted and scopes to the main
  // file.
  if (!TraceVerdict.empty() && !Trace) {
    llvm::StringRef Spec(TraceVerdict);
    llvm::StringRef LineText = Spec;
    std::size_t Colon = Spec.rfind(':');
    if (Colon != llvm::StringRef::npos)
      LineText = Spec.substr(Colon + 1);
    unsigned Line = 0;
    if (!LineText.getAsInteger(10, Line))
      // Timing rides the SAME spans: passed together with TraceVerdict,
      // every span carries durationNs; TraceVerdict alone leaves the
      // field absent.
      Trace = std::make_unique<DerivationTrace>(*Result.Context, TraceVerdict,
                                                Line, Timing);
  }
  ActiveTrace Installed(Trace.get());

  if (const auto *TU =
          Result.Nodes.getNodeAs<TranslationUnitDecl>("refined-tu")) {
    checkBandPremises(Result.Context->getLangOpts());
    probeKernelSeam();
    runDeclaredRefinementCheck(TU);
    runFactExport(TU);
    runLanguageSurfaceCheck(TU);
    runDeclaredJudgmentCheck(TU);
  }

  if (const auto *Function =
          Result.Nodes.getNodeAs<FunctionDecl>("refined-function")) {
    countFunctionBody(Function);
    runGuardedDivideCheck(Function);
    runSignedOverflowCheck(Function);
    runGuardedIndexCheck(Function);
    runSwitchEnumWindowCheck(Function);
    runUseAfterMoveCheck(Function);
    runLockDisciplineCheck(Function);
    runIntegralConversionCheck(Function);
    runBoolSortCrossingCheck(Function);
    runEnumeratorSetCheck(Function);
    runStringIndexBoundsCheck(Function);
    runFloatPremiseCheck(Function);
    runLocalEscapeCheck(Function);
    runUninitializedReadCheck(Function);
    runNullDereferenceCheck(Function);
    runHeapDisciplineCheck(Function);
    runIteratorInvalidationCheck(Function);
    runAggregateMemberShapeCheck(Function);
    runCompoundAssignmentWindowCheck(Function);
    runChronoDurationWindowCheck(Function);
    runWeakPointerLockCheck(Function);
    runBinaryDataWindowCheck(Function);
    runExternalModuleCheck(Function);
    runForeignEdgeCheck(Function);
    runMathSuiteCheck(Function);
    runLoopWalkCheck(Function);
    runStringSetsCheck(Function);
    runStringMethodWindowsCheck(Function);
    runArithmeticChecks(Function);
    runSurfaceValueChecks(Function);
    runChronoChecks(Function);
  }
}

void RefinedCheck::runDeclaredJudgmentCheck(const TranslationUnitDecl *TU) {
  // Construction sites of Validator-typed positions judged against their
  // declared sets: literals decide locally, windowed locals and string
  // literals ask kernel_scalar_subset / kernel_member when KernelPath is
  // set. Once per TU, the DeclaredRefinement cadence.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkDeclaredJudgments(TU, Seam, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runSurfaceValueChecks(const FunctionDecl *Function) {
  // Surface rows a–g: statement-level windows (switch arms, stepped
  // loops, try/catch), in-TU call summaries, function-value casts,
  // std::optional narrowing, static member windows, std::pair slots and
  // structured bindings. All decide from the AST; no kernel seam.
  auto Report = [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  };
  checkStatementWalk(Function, Report);
  checkCallResultWindows(Function, Report);
  checkFunctionValueRecognition(Function, Report);
  checkOptionalNarrowing(Function, Report);
  checkStaticMemberWindows(Function, Report);
  checkPairConstructionWindows(Function, Report);
  checkStructuredBindings(Function, Report);
  checkLambdaCaptureWindows(Function, Report);
  // Surface row s: a template instantiation whose result is consumed
  // (initializer/return) names the unread instantiation; TU-level
  // recognition itself is silent.
  checkTemplateInstantiationCalls(Function, Report);
}

void RefinedCheck::runChronoChecks(const FunctionDecl *Function) {
  // Date rows 1–6: clock reads and duration counts decide locally;
  // calendar validity, shifts, weekdays, and literal parses decide
  // locally or ask kernel_calendar when KernelPath is set.
  auto Report = [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  };
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkChronoInstants(Function, Report);
  checkChronoCalendars(Function, Seam, Report);
}

void RefinedCheck::runArithmeticChecks(const FunctionDecl *Function) {
  // Arith rows 1–3, 5–7: mathematical +−× windows, pointwise enum
  // arithmetic, unsigned bitwise windows, shifts ([expr.shift]), and
  // std::pow with integer exponents decide locally; the remainder row
  // asks kernel_scalar_disjoint for zero-exclusion when KernelPath is
  // set ([expr.mul]'s sign-of-dividend rule).
  auto Report = [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  };
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkArithmeticWindows(Function, Report);
  checkRemainders(Function, Seam, Report);
  checkExactValueArithmetic(Function, Report);
  checkBitwiseWindows(Function, Report);
  checkShifts(Function, Report);
  checkPowers(Function, Report);
}

void RefinedCheck::runStringSetsCheck(const FunctionDecl *Function) {
  // std::regex_match over literal receiver and pattern: the pattern
  // compiles to the kernel's wire form over the str.1 byte alphabet and
  // kernel_member decides membership when KernelPath is set.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkStringSets(Function, Seam, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runStringMethodWindowsCheck(const FunctionDecl *Function) {
  // No kernel seam: substr/find over literal receivers evaluate exactly
  // ([string.substr], [string.find]); toupper/tolower derive under the
  // "C"-locale premise read per TU ([locale.global]); std::format of a
  // chrono value records its ISO grammar ([time.format.spec]).
  checkStringMethodWindows(Function,
                           [this](SourceLocation Loc, StringRef Message) {
                             diag(Loc, "%0") << Message;
                           });
  checkToupperTolowerPremise(Function,
                             [this](SourceLocation Loc, StringRef Message) {
                               diag(Loc, "%0") << Message;
                             });
  checkIsoDatetimeOutput(Function,
                         [this](SourceLocation Loc, StringRef Message) {
                           diag(Loc, "%0") << Message;
                         });
}

void RefinedCheck::runMathSuiteCheck(const FunctionDecl *Function) {
  // sqrt/min/max/abs/rounding decide locally under the is_iec559
  // premise; exp/log/trig/hypot ask kernel_transfer for a certified
  // bracket when KernelPath is set, and report undetermined otherwise.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkMathSuite(Function, Seam, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runLoopWalkCheck(const FunctionDecl *Function) {
  // A counted accumulate-then-divide loop lowers to the kernel's loop IR
  // and asks kernel_walk when KernelPath is set; the guard-bounded
  // counter inside the body is recorded without a seam.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkLoopWalk(Function, Seam, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runForeignEdgeCheck(const FunctionDecl *Function) {
  // The crossing's fact file is read without a seam; the too-narrow
  // ceiling judgment asks kernel_scalar_subset when KernelPath is set,
  // and reports undetermined otherwise — the GuardedDivide posture.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkForeignEdges(Function, Seam,
                    [this](SourceLocation Loc, StringRef Message) {
                      diag(Loc, "%0") << Message;
                    });
}

void RefinedCheck::storeOptions(ClangTidyOptions::OptionMap &Opts) {
  Options.store(Opts, "KernelPath", KernelPath);
  Options.store(Opts, "FactExportPath", FactExportPath);
  Options.store(Opts, "FactExportCalls", FactExportCalls);
  Options.store(Opts, "ProjectRoot", ProjectRoot);
  Options.store(Opts, "TraceVerdict", TraceVerdict);
  Options.store(Opts, "Timing", Timing);
}

void RefinedCheck::onEndOfTranslationUnit() {
  // The explained position's trace, schema-valid, to stderr — one JSON
  // document, so a caller reads it whole without parsing diagnostics.
  // Printed before the timing line so the two never interleave.
  if (Trace) {
    llvm::errs() << Trace->toJson();
    Trace.reset();
  }
  if (!Timing)
    return;
  // Process-wide seam totals; the sweep runs one TU per process, so
  // these are this TU's numbers. Printed to stderr in the same
  // key=value shape refinedpy-check --timing uses.
  llvm::errs() << llvm::format(
      "timing: kernel_init_ms=%.2f kernel_ms=%.2f asks=%llu\n",
      KernelSeam::TotalInitNanos() / 1e6, KernelSeam::TotalAskNanos() / 1e6,
      static_cast<unsigned long long>(KernelSeam::TotalAskCount()));
}

void RefinedCheck::runExternalModuleCheck(const FunctionDecl *Function) {
  // The entry directory is the checked file's own directory — where the
  // sibling manifest and fact files live. ProjectRoot is an explicit
  // opt-out only: unset, every bodiless non-system declaration reads as
  // external (its definition lives in another TU or a library, and the
  // in-process fact consumer is what serves same-project definitions).
  const SourceManager &SM = Function->getASTContext().getSourceManager();
  llvm::StringRef MainFile =
      SM.getFileEntryRefForID(SM.getMainFileID())
          ? SM.getFileEntryRefForID(SM.getMainFileID())->getName()
          : llvm::StringRef();
  if (MainFile.empty())
    return;
  llvm::StringRef EntryDirectory = llvm::sys::path::parent_path(MainFile);
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkExternalCalls(Function, ProjectRoot, EntryDirectory, Seam,
                     [this](SourceLocation Loc, StringRef Message) {
                       diag(Loc, "%0") << Message;
                     });
}

void RefinedCheck::runFactExport(const TranslationUnitDecl *TU) {
  // Disabled by default: exporting is an explicit, per-invocation ask
  // (FactExportPath set), never a side effect of an ordinary check run.
  if (FactExportPath.empty())
    return;
  exportFacts(TU, FactExportCalls, FactExportPath);
}

void RefinedCheck::checkBandPremises(const LangOptions &LangOpts) {
  // The exact condition InitPreprocessor.cpp uses to define
  // __FINITE_MATH_ONLY__ — there is no FiniteMathOnly field in
  // LangOptions, so this is derived, not looked up directly.
  const bool FiniteMathOnly =
      LangOpts.FastMath || (LangOpts.NoHonorInfs && LangOpts.NoHonorNaNs);

  // These three diag() calls stay in the locationless
  // diag(StringRef, Level) form deliberately: the fact is a per-TU
  // compiler-flag premise (-ffast-math and relatives), not tied to any
  // single expression or statement, so there is no SourceLocation that
  // would be more correct than another.
  if (LangOpts.FastMath)
    diag("undetermined: -ffast-math refuses the IEEE-754 premise the "
         "kernel's binary64 theory requires");
  else if (LangOpts.UnsafeFPMath)
    diag("undetermined: -funsafe-math-optimizations refuses the "
         "IEEE-754 premise the kernel's binary64 theory requires");
  else if (FiniteMathOnly)
    diag("undetermined: -ffinite-math-only refuses the IEEE-754 "
         "premise the kernel's binary64 theory requires");
}

void RefinedCheck::countFunctionBody(const FunctionDecl *Function) {
  if (!Function->hasBody())
    return;

  CountingVisitor Visitor;
  Visitor.TraverseStmt(Function->getBody());
  // Visitor.StmtCount is where the walk reads its own traversal once
  // it mounts; nothing downstream consumes it yet.
}

void RefinedCheck::probeKernelSeam() {
  // Empty/unset KernelPath: the seam never loads, and the check
  // behaves exactly as it did before this option existed.
  if (KernelPath.empty())
    return;

  // Locationless diag() here too: this is a per-TU seam-liveness probe
  // against a fixed wire literal, not a fact about any expression or
  // statement in the translation unit, so there is no SourceLocation
  // to attach.
  KernelSeam &Seam = seamForPath(KernelPath);
  if (!Seam.IsLive()) {
    diag("undetermined: the kernel seam did not answer (the library did "
         "not load / the symbol table is incomplete / initialization "
         "failed)");
    return;
  }

  std::optional<std::string> Answer =
      Seam.Ask1("kernel_scalar_empty", ProbeWire);
  if (!Answer)
    diag("undetermined: the kernel seam did not answer (the question "
         "returned nothing)");
}

void RefinedCheck::runGuardedDivideCheck(const FunctionDecl *Function) {
  // Empty/unset KernelPath: the same no-seam-loaded posture
  // probeKernelSeam takes. The guard search below still runs
  // (division rows with no guard at all are undetermined regardless
  // of whether a seam is configured); only the guard-confirmed row
  // needs the seam to determine anything.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkGuardedDivides(Function, Seam,
                       [this](SourceLocation Loc, StringRef Message) {
                         diag(Loc, "%0") << Message;
                       });
}

void RefinedCheck::runSignedOverflowCheck(const FunctionDecl *Function) {
  checkSignedOverflows(Function,
                       [this](SourceLocation Loc, StringRef Message) {
                         diag(Loc, "%0") << Message;
                       });
}

void RefinedCheck::runGuardedIndexCheck(const FunctionDecl *Function) {
  checkGuardedIndices(Function,
                      [this](SourceLocation Loc, StringRef Message) {
                        diag(Loc, "%0") << Message;
                      });
}

void RefinedCheck::runSwitchEnumWindowCheck(const FunctionDecl *Function) {
  // Same no-seam-loaded posture as runGuardedDivideCheck: the switch
  // recognition and the enum-underlying-window derivation both run
  // without a seam configured, but confirming the case-label oneOf
  // sits inside the derived window needs the seam, so every recognized
  // switch reports undetermined until KernelPath is set.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkSwitchEnumWindows(Function, Seam,
                        [this](SourceLocation Loc, StringRef Message) {
                          diag(Loc, "%0") << Message;
                        });
}

void RefinedCheck::runUseAfterMoveCheck(const FunctionDecl *Function) {
  // Same no-seam-loaded posture as runGuardedDivideCheck: the move+use
  // recognition below still runs without a seam configured, but no row
  // can be determined either way without asking the kernel whether the
  // moved-from tag is forbidden, so every recognized pair reports
  // undetermined until KernelPath is set.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkUseAfterMove(Function, Seam,
                     [this](SourceLocation Loc, StringRef Message) {
                       diag(Loc, "%0") << Message;
                     });
}

void RefinedCheck::runLockDisciplineCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here at all: clang's own Thread Safety
  // Analysis fully determines every fact this unit relays, so this
  // runs identically whether or not KernelPath is set.
  checkLockDiscipline(Function, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runIntegralConversionCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: this unit's floor is recognition and
  // naming (the conversion shapes report their designed undetermined
  // by construct name; widening and bool→int derive locally as fits).
  checkIntegralConversions(Function,
                           [this](SourceLocation Loc, StringRef Message) {
                             diag(Loc, "%0") << Message;
                           });
}

void RefinedCheck::runBoolSortCrossingCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: the verdict is a sort law (an
  // int-sorted value is never a subset of the boolean sort, narrowed
  // or not), fully decided by AST recognition alone.
  checkBoolSortCrossings(Function,
                         [this](SourceLocation Loc, StringRef Message) {
                           diag(Loc, "%0") << Message;
                         });
}

void RefinedCheck::runEnumeratorSetCheck(const FunctionDecl *Function) {
  // Same no-seam-loaded posture as runSwitchEnumWindowCheck: the cast
  // and switch recognition run without a seam, but confirming a cast
  // value's membership in the declared enumerators' oneOf needs the
  // seam, so that row reports its own no-seam reason until KernelPath
  // is set. The missing-enumerator-arm fire is decided locally from
  // the EnumDecl and the case list, seam or not.
  KernelSeam *Seam = KernelPath.empty() ? nullptr : &seamForPath(KernelPath);
  checkEnumeratorSets(Function, Seam,
                      [this](SourceLocation Loc, StringRef Message) {
                        diag(Loc, "%0") << Message;
                      });
}

void RefinedCheck::runStringIndexBoundsCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: a literal receiver's exact length
  // decides containment locally, and a parameter receiver is decided
  // by the receiver-identity guard shape — both pure AST/window work,
  // the same posture as runGuardedIndexCheck.
  checkStringIndexBounds(Function,
                         [this](SourceLocation Loc, StringRef Message) {
                           diag(Loc, "%0") << Message;
                         });
}

void RefinedCheck::runFloatPremiseCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: all four recognized rows are
  // undetermined by construction today (a not-yet-built binary64
  // arithmetic member, or the premise read finding the band
  // unconfirmed or refused) — nothing a kernel ask would resolve.
  checkFloatPremises(Function, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runLocalEscapeCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: the returned address's storage
  // duration is decided from the AST alone ([basic.stc.auto]) — the
  // same pure-AST posture as runStringIndexBoundsCheck.
  checkLocalEscapes(Function, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runUninitializedReadCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: read-before-assignment over
  // straight-line and both-arms-join paths is pure local dataflow,
  // the same granularity localVarWindowAtUse already takes.
  checkUninitializedReads(Function,
                          [this](SourceLocation Loc, StringRef Message) {
                            diag(Loc, "%0") << Message;
                          });
}

void RefinedCheck::runNullDereferenceCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: null-state is a three-way local
  // fact (null / non-null / unknown) with a dominating-guard split —
  // the same guarded/unguarded posture as runGuardedDivideCheck.
  checkNullDereferences(Function,
                        [this](SourceLocation Loc, StringRef Message) {
                          diag(Loc, "%0") << Message;
                        });
}

void RefinedCheck::runHeapDisciplineCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: delete marks the object dead and a
  // later use or second delete is decided from the statement order —
  // the same stale-fact posture as runUseAfterMoveCheck.
  checkHeapDiscipline(Function, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runIteratorInvalidationCheck(const FunctionDecl *Function) {
  // No kernel seam is asked here: a vector mutator's invalidation
  // effect is read from [vector.modifiers]' own wording — decided
  // fires where invalidation is unconditional, a named refusal where
  // reallocation is not excluded.
  checkIteratorInvalidation(Function,
                            [this](SourceLocation Loc, StringRef Message) {
                              diag(Loc, "%0") << Message;
                            });
}

void RefinedCheck::runAggregateMemberShapeCheck(const FunctionDecl *Function) {
  // No kernel seam: a brace-init member's literal value is its own
  // singleton window ([dcl.init.aggr]), decided from the AST.
  checkAggregateMemberShapes(Function,
                             [this](SourceLocation Loc, StringRef Message) {
                               diag(Loc, "%0") << Message;
                             });
}

void RefinedCheck::runCompoundAssignmentWindowCheck(
    const FunctionDecl *Function) {
  // No kernel seam: a straight-line `+=`/`-=`/`*=` over a fixed-width
  // local folds its window locally, the shape localVarWindowAtUse
  // declines.
  checkCompoundAssignmentWindows(Function,
                                 [this](SourceLocation Loc, StringRef Message) {
                                   diag(Loc, "%0") << Message;
                                 });
}

void RefinedCheck::runChronoDurationWindowCheck(const FunctionDecl *Function) {
  // No kernel seam: duration::count() on a literal-constructed duration
  // returns rep_ exactly ([time.duration.observer]).
  checkChronoDurationWindows(Function,
                             [this](SourceLocation Loc, StringRef Message) {
                               diag(Loc, "%0") << Message;
                             });
}

void RefinedCheck::runWeakPointerLockCheck(const FunctionDecl *Function) {
  // No kernel seam: a weak_ptr::lock() result is null-or-not by
  // [util.smartptr.weak]; guarded vs unguarded dereference is decided
  // from the guard shape, the NullDereference posture.
  checkWeakPointerLocks(Function, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runBinaryDataWindowCheck(const FunctionDecl *Function) {
  // No kernel seam: std::byte's [0,255] window and a std::array's N are
  // both fixed by the declaration ([cstddef.syn], [array]).
  checkBinaryDataWindows(Function, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runLanguageSurfaceCheck(const TranslationUnitDecl *TU) {
  // Recognition only, once per TU: templates, constexpr/consteval, and
  // concept-constrained parameters sit at namespace scope.
  checkLanguageSurface(TU, [this](SourceLocation Loc, StringRef Message) {
    diag(Loc, "%0") << Message;
  });
}

void RefinedCheck::runDeclaredRefinementCheck(const TranslationUnitDecl *TU) {
  // No kernel seam is asked here at all: this unit's floor is
  // recognition (reading a Validator's own template arguments), not a
  // judgment that would need the kernel — the same no-seam posture
  // runLockDisciplineCheck takes for a different reason (there, the
  // fact is fully determined by clang itself; here, no judgment is
  // asked of anything yet). Called once per TU (see check() above),
  // not once per FunctionDecl: reflect-cpp's own fields sit at
  // namespace/class scope, outside every function body.
  checkDeclaredRefinements(
      TU, [this](SourceLocation Loc, StringRef Message) {
        diag(Loc, "%0") << Message;
      });
}

} // namespace clang::tidy::refined
