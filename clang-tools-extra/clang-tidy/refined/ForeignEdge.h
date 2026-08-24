//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The cross-language call edge, C++ CONSUMER side: cross.6's CONSUMER
// half (FactExport.h/.cpp is the PRODUCER half — this unit reads what
// that one writes, and what refinedpy/refined-ts-go write for a Python/
// TypeScript target). Mirrors the Go consumer's own recognizer
// (refined-ts-go/internal/refinedts/walk/foreign_edge.go) and its
// artifact reader (foreign_edge_artifact.go) at the same granularity,
// restated in this checker's own idiom: no NodeOverrides seam exists
// here (this checker has no relational-accumulation walk to override a
// node's value inside), so a crossing's determined return window is
// recorded straight into RefinedWindows.h's / FloatPremise.h's own
// per-position sinks, the same "determined fact, no diagnostic on
// success" shape every other refined/ unit already carries.
//
// RECOGNIZED SHAPE (POSIX popen, [c.files]/[cstdio.syn] — the vendored
// C++ standard cites <cstdio> from the C standard library, and popen
// itself is POSIX (IEEE Std 1003.1), not ISO C or C++: no <cstdio>
// declaration exists for it, so the citation below is POSIX, stated as
// such, never dressed as a C++ standard clause):
//
//   FILE *proc = popen("python3 ./targets/level_ok.py", "r");
//   double level = 0.0;
//   std::fscanf(proc, "%lf", &level);
//   pclose(proc);
//
// popen(command, "r") spawns command through the shell and connects its
// STDOUT to the returned stream, read-only — POSIX.1-2017 popen(3):
// "The popen() function shall execute the command specified by the
// string command... The environment of the executing command shall be
// as if a child process were created within the popen() call using the
// fork() function, and the child invoked the sh utility using execl()."
// fscanf/fgets reading that same FILE* is therefore reading the
// child's stdout — the identical JSON-on-stdout transport model
// foreign_edge.go's own StdoutPure premise already names, restated
// here over a %lf/%s scan rather than a JSON.parse call, per this
// fixture corpus's own standing simplification (FactExport.h's own
// banner, cpp_level.cpp's own header: "a real implementation would use
// a JSON library... this fixture states the CONTRACT the crossing rows
// are designed against").
//
// WHAT THE ROUTE DOES, in order (cross.1 through cross.6 below):
//
//  cross.1 RECOGNIZE the call: a popen() whose first argument is a
//  string literal (or a compile-time-constant concatenation) naming an
//  interpreter word ("python3") plus a script path, or naming a
//  compiled binary directly (no interpreter word — mirrors the Go
//  consumer's own compiledBinaryArgvOf split), followed by exactly one
//  fscanf(proc, "%lf", &var) or fgets(buf, n, proc) read of the SAME
//  FILE* before any pclose. Anything else is not this shape and is left
//  untouched — no report, the same "ordinary call" silence
//  foreignEdgeOf's own switch default takes.
//
//  cross.6 READ the target's fact file: a sibling `<path>.facts.json`
//  next to the named script/binary (ForeignFactPath), through the SAME
//  ruled cases-schema envelope every other producer/consumer speaks
//  (docs/one-checker/fact-schema.md) — strict-parsed exactly as
//  ReadCompiledBinaryArtifact/read_compiled_binary_fact already parse
//  it, admitting language "python" | "typescript" | "cpp" (the fact may
//  be about ANY of the three producer languages; this checker is
//  consumer-only here, so no language restriction beyond "one this
//  schema names" applies).
//
//  cross.2 DISCHARGE the outbound leg: when the recognized call ALSO
//  writes an argv element or a preceding-statement payload naming a
//  literal or windowed value, that value would be judged against the
//  target's declared ENTRY windows through KernelSeam's
//  kernel_scalar_subset — a fit failure FIRES (not a decline): the
//  value can escape what the target states it admits. STATED
//  REMAINDER: no fixture row in this corpus writes an outbound value
//  through popen's own argv-only interface (every recognized row reads
//  stdout only), so this leg is UNCONDITIONALLY the "no outbound
//  channel" no-fire case today — the fit-check machinery
//  (kernelConfirmsSubset, ForeignEdge.cpp) already exists (cross.4
//  uses it) and is the same call this leg would make once a row
//  writing an outbound value is recognized.
//
//  cross.3 CARRY the return fact back: the scanned/parsed binding
//  (fscanf's own output parameter, or the atoi/strtod/from_chars/stoi
//  result of a buffer fgets filled) takes the target's proved return
//  window as ITS OWN window — recorded into RefinedWindows.h's
//  SignedWindow sink (an integer return) or FloatPremise.h's
//  FloatWindow sink (a double/float return), keyed at the scanned
//  variable's own declaration range, the same position-store discipline
//  every other determined-fact unit in this directory already uses.
//
//  cross.4 FIRE a too-narrow declared return: two independent sources
//  of a caller-side CEILING are tried in order — an early-return GUARD
//  immediately following the scan (`if (level < 0.0 || level > 0.5) {
//  return failure; }`, guardCeilingAfterScan's own shape,
//  ForeignEdge.cpp — the fixture's own too-narrow row), or the scanned
//  binding's own `rfl::Validator<T, C...>` declaration
//  (DeclaredRefinement.h::readDeclaredValidator), when present. Either
//  ceiling is asked kernel_scalar_subset(crossed, ceiling); a
//  refused/false answer fires — a value the target may actually return
//  escapes what the local binding promises to hold.
//
//  cross.5 THE ABSENCE ARM: when the target's return cases carry a
//  `null` case (the producer's own None/Optional[...] return arm,
//  fact-schema.md's `{"sort":"null"}`), the BINDING that represents the
//  target's None/Some duality is judged — `std::optional<T>` is
//  DETERMINED FITTING for that arm (absence is exactly what
//  std::optional<T>::has_value()==false states); a non-optional
//  representing binding is DETERMINED REFUSING it — the null case is a
//  value the declared type has no representation for, the same "same
//  fact, opposite verdicts by declaration alone" law foreign_edge.go's
//  own absence-arm doc states. fscanf's own third argument is always a
//  PLAIN SCALAR's AddrOf ([cstdio.syn]'s own contract — never a
//  std::optional<T>*), so the representing binding is not always the
//  scanned variable itself: optionalBindingAfterScan (ForeignEdge.cpp)
//  looks forward in the same statement list for a std::optional<T>
//  local assigned directly from the scanned scalar and judges THAT
//  binding's type when found; the scanned scalar's own type is the
//  fallback only when no such forward flow exists. The optional check
//  itself reads through isStdOptionalRecord (the specialized template's
//  own name plus isInStdNamespace(), not a getQualifiedNameAsString()
//  string match) — libc++ wraps every std name in an inline namespace
//  (`std::__1::optional<double>`), which a literal "std::optional"
//  comparison never matches.
//
// TRUST GRADE. Every fact this unit carries across is stamped at the
// SAME TrustSpec-equivalent boundary the Go/Rust consumers stamp: the
// crossing rests on the target's own CITED CLAIM (the fact file) plus
// the POSIX popen/fscanf transport's own cited behavior, not a kernel
// theorem this checker has proved about the pipe itself. This unit
// carries no separate trust-grade enum (RefinedWindowSink's own
// SignedWindow/FloatWindow entries carry no grade field at all — the
// C++ adapter's position store is grade-less today, unlike the Go/Rust
// AbstractValue domains), so the grade is stated here in prose only: a
// crossed window recorded through this file is a claim exactly as
// strong as the target's own fact file, never stronger.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_FOREIGNEDGE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_FOREIGNEDGE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <string>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per recognized popen()-crossing
/// site inside Function's body — cross.1's own recognition gate — with
/// exactly one of:
///
///   - "undetermined: foreign-edge-fact-missing: <path>" — the sibling
///     `<path>.facts.json` does not exist. <path> is stated RELATIVE TO
///     THE CHECKED FILE's own directory ("targets/level_ok.py.facts.json"),
///     never the absolute path the check actually opened — an absolute
///     path is machine-specific (it embeds this checkout's own
///     filesystem location) and could never be a fixture's own stable
///     `refined-cpp: expect-undetermined` spelling. Names the same
///     relative-path form a human would type to write one, mirroring
///     CompiledBinaryNoFactSentence/compiled_binary_no_fact's own
///     wording.
///   - "undetermined: foreign-edge-fact-unreadable: <reason>" —
///     the sibling fact file exists but fails the SAME strict-parse
///     gate readCompiledBinaryArtifactBody/read_compiled_binary_fact
///     already apply (no "refined" envelope, a "version" field present,
///     an unrecognized (kind, language) pair, an unrecognized surface
///     kind, a malformed cases list, ...) — <reason> names which, and
///     any path <reason> itself states is the same checked-file-relative
///     display form the missing-fact sentence above uses.
///   - "undetermined: foreign-edge-return-sort-not-derived: <reason>"
///     — the target's return cases are not the one shape this unit
///     lowers (a single number case, or a number-case-plus-null union
///     for the absence arm) — a string/boolean/object case, or a null
///     case with no accompanying number case, both name this.
///   - "undetermined: foreign-edge-return-too-narrow-not-derived: <reason>"
///     — cross.4 found a guard-ceiling or declared window on the
///     scanned binding, but the kernel seam did not answer (null,
///     not live, or the ask itself returned nothing) — the premise
///     exists but could not be asked.
///   - "foreign-edge-return-too-narrow: <reason>" — cross.4's kernel ask
///     (kernel_scalar_subset) came back false: the scanned binding's
///     own guard-ceiling or declared window is a PROPER subset the
///     crossed fact does not fit inside — a value the target may
///     actually return escapes the narrower local ceiling. NO
///     "fires:"/"undetermined:" prefix — this is a DECIDED fire, and
///     the codebase's own convention (BoolSortCrossing.cpp's
///     bool-sort-crossing-assignment, q-arith.cpp's
///     shift-count-out-of-range, DeclaredRefinement.cpp's
///     declared-refinement-value-out-of-range, ...) states a fire
///     sentence as the bare construct name, never tagged; only an
///     UNDETERMINED sentence carries its own literal "undetermined: "
///     prefix (GuardedDivide.cpp's division-by-a-window-admitting-zero
///     is the precedent both ways). A fixture's own `refined-cpp:
///     expect-fire — <sentence>` marker matches this Report() text
///     VERBATIM — the marker grammar does not classify fire-vs-
///     undetermined from a prefix; it string-matches the sentence
///     itself, and the codebase's own prefix convention is what tells
///     the two kinds apart by eye.
///   - "foreign-edge-absence-refused: <reason>" — cross.5's non-optional
///     arm: the target's return cases carry a null case, and the
///     REPRESENTING binding's declared type is not std::optional<T> —
///     the absence arm the target may actually return has no
///     representation in the declared type. Also no "fires:" prefix,
///     for the same reason as the row above.
///
/// cross.2's own outbound-leg premise (STATED REMAINDER: see this
/// file's header comment) is not yet exercised by any recognized row —
/// no sentence is named for it here because none is emitted today.
///
/// Report is NEVER called on cross.3's own determined path (the scanned
/// binding's window is recorded into RefinedWindows.h's/FloatPremise.h's
/// sink instead, the same no-diagnostic-on-success shape
/// GuardedDivide.cpp's confirmed-guard path already takes), nor on
/// cross.5's optional-admits-null arm (std::optional<T> meeting a null
/// case is determined fitting, recorded the same way).
///
/// Seam must be live (KernelPath set, dylib loaded) for cross.4 to ask
/// kernel_scalar_subset at all; a null or non-live Seam still
/// recognizes the call, reads the fact file (cross.1/cross.6), and
/// judges the absence arm (cross.5, no kernel ask needed), but reports
/// foreign-edge-return-too-narrow-not-derived when a ceiling IS found
/// on the scanned binding rather than silently skipping cross.4's
/// judgment, mirroring GuardedDivide.cpp's own Seam-unavailable branch
/// exactly. A recognized crossing with NO ceiling at all (no guard, no
/// Validator) never needed the seam in the first place, so it still
/// records cross.3's own plain window unconditionally.
void checkForeignEdges(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// Answers the sibling fact-file path for a popen()-named target:
/// TargetPath with ".facts.json" appended — a pure string-append
/// helper, mirroring CompiledBinaryFactPath/compiled_binary_fact_path
/// exactly, and agnostic to which of the two forms resolveTargetPath
/// (ForeignEdge.cpp) produces: called ONCE on the ABSOLUTE form to get
/// the path readForeignFact actually opens (MemoryBuffer::getFile), and
/// ONCE on the DISPLAY form (relative to the checked file's own
/// directory, TargetPath's own argv-literal text after remove_dots) to
/// get the path every Report() sentence and fixture marker states —
/// checkForeignEdges' own call site builds both. TargetPath is expected
/// to already be RESOLVED and NORMALIZED by the caller either way: a
/// relative popen() argv literal is resolved against the CHECKED FILE's
/// own directory (SourceManager's main-file entry,
/// llvm::sys::path::parent_path + append) for the absolute form, never
/// the process's own CWD, and BOTH forms are passed through
/// llvm::sys::path::remove_dots so a stray "./" segment (a
/// "./targets/x.py" argv literal joined onto a directory produces
/// "<dir>/./targets/x.py" otherwise — a valid path, but not the STABLE
/// spelling either form should state) is collapsed away —
/// checkForeignEdges' own PopenCollector performs all of this once at
/// recognition time (resolveTargetPath, ForeignEdge.cpp), the same
/// convention the Go consumer's own resolveForeignScriptPath/
/// resolveCompiledBinaryPath apply relative to the calling source file.
/// "targets/level_ok.py" (the display form) reads
/// "targets/level_ok.py.facts.json".
std::string ForeignFactPath(llvm::StringRef TargetPath);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_FOREIGNEDGE_H
