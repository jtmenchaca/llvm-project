//
// Helpers ForeignEdge.cpp's own anonymous namespace used to hold
// privately, needed by more than one of its split files once the file
// separated by concern: the recognized popen()-crossing site and its
// resolved target-path pair (ForeignPopenSite, ResolvedTargetPath —
// Recognize.cpp's own writer, read again by ForeignEdge.cpp's
// checkForeignEdges to walk the collected sites and by
// recordScannedWindow to key the recorded window), the crossed fact's
// own read shape (ForeignCase, ForeignEntry, ForeignFunctionFact,
// readForeignFact — Fact.cpp's own writer, read again by
// checkForeignEdges to judge the return cases), and the exact-dyadic
// kernel-subset ask (Dyadic, dyadicOfDouble, floatWindowWire,
// kernelConfirmsSubset — Ceiling.cpp's own writer, read again by
// checkForeignEdges' own cross.4 too-narrow ask). Declared once here
// and defined once in their owning .cpp, never copy-pasted into each
// caller.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_FOREIGNEDGE_INTERNAL_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_FOREIGNEDGE_INTERNAL_H

#include "FloatPremise.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang {
class ASTContext;
class CallExpr;
class CompoundStmt;
class CXXRecordDecl;
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/* ── cross.1: the recognized popen()-crossing site ───────────────────── */

/// One recognized popen()-crossing site: the popen call itself, the
/// literal target path read out of its command-line argument (both the
/// absolute form the fact file is actually opened at and the display
/// form — relative to the checked file's own directory — every
/// Report() sentence states instead), the scanned variable
/// fscanf/std::fscanf writes its result into (whose AddrOf argument is
/// the SAME variable this unit records a window for), and — when
/// present — one written outbound value (an argv-style literal the
/// command line itself carries beyond the interpreter/script words,
/// cross.2's own outbound leg).
struct ForeignPopenSite {
  const clang::CallExpr *PopenCall = nullptr;
  const clang::CallExpr *ScanCall = nullptr;
  const clang::VarDecl *ScannedVar = nullptr;
  std::string TargetPath;
  std::string DisplayTargetPath;
  clang::SourceLocation Loc;
};

/// The two spellings a resolved target path carries — the ABSOLUTE
/// form (what the OS actually opens) and the DISPLAY form (relative to
/// the checked file's own directory, what a Report() sentence or a
/// fixture's own `refined-cpp:` marker states) — kept as two separate
/// strings rather than one, since an absolute path is machine-specific
/// (it embeds this checkout's own filesystem location) and could never
/// be the stable spelling a marker states literally, the same
/// distinction ForeignFactPath's own doc comment states between the
/// resolved path it is HANDED and the string a caller displays.
struct ResolvedTargetPath {
  std::string Absolute;
  std::string Display;
};

/// Walks Body and answers every recognized popen()-crossing site —
/// Recognize.cpp's own PopenCollector, exposed as a plain function
/// call so checkForeignEdges (ForeignEdge.cpp) never reaches into that
/// file's anonymous namespace directly.
std::vector<ForeignPopenSite> collectForeignPopenSites(clang::ASTContext &Context,
                                                         clang::CompoundStmt &Body);

/* ── cross.6: the fact envelope, read strictly ──────────────────────── */

/// One admitted case: the RULED schema's own Case union, decoded down
/// to the two shapes this unit's cross.3/cross.4/cross.5 lowering
/// reads — a number window (Lo/Hi as double, wide enough to carry
/// either an integer or a floating return without a second decoder)
/// or the null sort (the absence arm). "string"/"boolean"/"object"
/// cases are recognized-and-declined by name.
struct ForeignCase {
  enum class Sort { Number, String, Boolean, Null, Object, Unknown } CaseSort;
  double Lo = 0.0;
  double Hi = 0.0;
};

/// One entry position's own cases list — cross.2's own admitted-set
/// input. Only the scalar-number shape is read (element/sequence
/// positions are not a shape popen's own scalar argv/stdin write can
/// carry today, mirroring the Go consumer's own IsSequence split, minus
/// the sequence arm this unit does not yet build).
struct ForeignEntry {
  std::string Name;
  std::vector<ForeignCase> Cases;
};

/// One target function's whole exported fact, at the granularity this
/// unit reads it: the entry rows (cross.2) and the return cases
/// (cross.3/cross.4/cross.5). Provenance/stdoutPure are read by other
/// consumers (foreign_edge.go, foreign_edge.rs) but carry no premise
/// this unit discharges.
struct ForeignFunctionFact {
  std::string Name;
  std::vector<ForeignEntry> Entry;
  std::vector<ForeignCase> ReturnCases;
};

/// Reads the whole fact file at FactPath (the ABSOLUTE path this
/// function actually opens), strict-parsed exactly as
/// checkCompiledBinaryEnvelope/check_compiled_binary_envelope already
/// gate: a "refined.kind" of "fact-artifact", NO "version" field
/// anywhere on that envelope, a "surface.calls" naming the one function
/// this fact is about, and that function's own "entry"/"return" rows.
/// Answers (fact, "") on a full, strict read, or (nullopt, reason)
/// naming the first field that failed — Reason's own two prefixes
/// ("foreign-edge-fact-missing" vs. "foreign-edge-fact-unreadable")
/// are how the caller tells "no file at all" apart from "a file that
/// failed the strict parse."
///
/// DisplayPath is what every Reason SENTENCE states instead of
/// FactPath — the path RELATIVE TO THE CHECKED FILE's own directory,
/// never the absolute path FactPath itself carries.
std::optional<ForeignFunctionFact> readForeignFact(llvm::StringRef FactPath,
                                                     llvm::StringRef DisplayPath,
                                                     std::string &Reason);

/* ── cross.2/cross.4: kernel-subset fit checks ───────────────────────── */

/// V's own exact dyadic pair {Num, Exp} with V == Num * 2^Exp — the
/// same bit-exact decomposition FactExport.cpp's own dyadicOfDouble
/// reads off a finite IEEE-754 binary64 value, restated here (this
/// unit has no dependency on FactExport.cpp's anonymous-namespace
/// copy) since cross.4's own ceiling comparison needs to wire an exact
/// double bound (0.0, 0.5, ...) rather than truncate it to an integer.
struct Dyadic {
  int64_t Num;
  int64_t Exp;
};

Dyadic dyadicOfDouble(double V);

/// The wire literal for a floating window [Lo, Hi] — the SAME
/// atLeast/atMost pair windowWire spells for an integer window, over
/// the exact dyadic decomposition of each finite double bound rather
/// than an {num, exp:0} integer pair. Lo/Hi must both be finite (this
/// unit's own callers — the guard-ceiling reader and the crossed
/// fact's own number case — never produce a NaN/infinite bound).
std::string floatWindowWire(double Lo, double Hi);

/// Asks the kernel seam whether Inner sits inside Outer
/// (kernel_scalar_subset), answering true only on a confirmed
/// `"subset":true` — a refused or unanswered ask answers false, the
/// SAME "no proof, no fit" reading GuardedDivide.cpp's own disjointness
/// ask and SwitchEnumWindow.cpp's own subset ask already give a refused
/// question (never a silent widen). Caller checks Seam->IsLive() itself
/// and reports the "kernel seam did not answer" undetermined sentence
/// before ever reaching this — this function's own false-on-refusal
/// answer is for the ask itself failing mid-flight, not for a dead
/// seam.
bool kernelConfirmsSubset(KernelSeam &Seam, const std::string &InnerWire,
                           const std::string &OuterWire);

/* ── cross.5: the std::optional<T> binding, read libc++-safely ──────── */

/// True when Record is a `std::optional<T>` specialization — read
/// through the SPECIALIZED TEMPLATE's own name plus isInStdNamespace(),
/// libc++-inline-namespace-safely. See Absence.cpp's own doc comment
/// on the definition for the full reasoning.
bool isStdOptionalRecord(const clang::CXXRecordDecl *Record);

/// Finds a `std::optional<T>` LOCAL whose own initializer reads
/// ScannedVar directly, declared anywhere in Body's top-level statement
/// list at or after the statement containing ScanCall. See Absence.cpp's
/// own doc comment on the definition for the full reasoning.
const clang::VarDecl *optionalBindingAfterScan(const clang::CompoundStmt *Body,
                                                const clang::CallExpr *ScanCall,
                                                const clang::VarDecl *ScannedVar);

/* ── cross.4: the guard-ceiling reader ───────────────────────────────── */

/// Finds an early-return ceiling guard on ScannedVar — `if (level <
/// 0.0 || level > 0.5) { return failure; }` — among the statements
/// following ScanCall's own statement in Body's top-level statement
/// list. See Ceiling.cpp's own doc comment on the definition for the
/// full reasoning.
std::optional<FloatWindow>
guardCeilingAfterScan(const clang::CompoundStmt *Body,
                       const clang::CallExpr *ScanCall,
                       const clang::VarDecl *ScannedVar);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_FOREIGNEDGE_INTERNAL_H
