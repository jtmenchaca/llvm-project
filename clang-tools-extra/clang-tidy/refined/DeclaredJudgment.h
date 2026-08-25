//
// The declared-refinement JUDGMENT unit: DeclaredRefinement.cpp reads
// what a `rfl::Validator<T, C...>` field/parameter/variable DECLARES;
// this unit asks whether a value actually FLOWING into one at a
// CONSTRUCTION SITE sits inside that declared set. A construction site
// is an aggregate-init member (`Person{.age = 200}` /
// `Person{200}`), a constructor-call argument, or a plain assignment
// (`age = 200;` / `int32_t x = 200; Validator<...> age = x;`) whose
// source is a straight-line literal or a windowed local — the same
// "read the parameter/local a set rides on" shape WindowNarrowing.h's
// signedParam/localVarWindowAtUse already read for every other unit's
// own construction sites.
//
// SCOPE, per declared-set shape:
//
//   declare.1 (numeric windows — Minimum/Maximum/Exclusive*): judged
//   directly. A LITERAL flowing value is decided outright against the
//   declared window (two int64 comparisons, no kernel ask). A flowing
//   value narrowed to an EXACT SCATTER by a membership guard
//   (WindowNarrowing.h's SignedWindow::Exact — `find(allowed, x) !=
//   allowed.end()` over a local const array of integer literals) is
//   likewise decided directly, member by member against the declared
//   window (no kernel ask — the declared side is always a plain
//   window, so per-member containment is two int64 comparisons each).
//   A WINDOWED LOCAL with no such scatter is a kernel question:
//   kernel_scalar_subset(flowingWindowWire, declaredWindowWire).
//
//   declare.2 (rfl::Literal's own closed string-member set — reflect-
//   cpp's ONLY exact-value-set construct; Literal.hpp:45 fixes its
//   ReflectionType to std::string, so there is no numeric literal
//   union to judge in C++): a construction-site string LITERAL is
//   checked by kernel_member against a union(word(m0), word(m1), ...)
//   wire, one `word` leaf per member (wire_format.go's FormWord case).
//
//   declare.4/declare.8 (rfl::Pattern, including a Pattern whose regex
//   text happens to spell an ISO-8601 datetime grammar): StringSets.h's
//   compileStringGrammar (the same ECMAScript-subset compiler
//   StringSets.cpp already runs for a std::regex_match pattern
//   argument) compiles the Pattern's own regex text, then kernel_member
//   checks a flowing string LITERAL against it.
//
//   declare.5/declare.7 (rfl::Size — a std::string's own length bound,
//   and per-field judgment inside an aggregate more generally):
//   judged by construct — a flowing string LITERAL's length
//   (StringLiteral::getLength(), a compile-time constant) is compared
//   directly against the declared [Lo, Hi] length window; no kernel ask
//   is needed since both sides are already known. declare.7 itself is
//   not a separate judge: every judge above already runs per FIELD
//   inside an aggregate-init InitListExpr, so a struct with several
//   Validator-typed members gets each one routed to its own judge by
//   the SAME construction-site collector.
//
//   declare.6 (absence — std::optional<Validator<...>>): recognized by
//   DeclaredRefinement.cpp's own optional-peel (DeclaredRefinement::
//   Absent). An explicit std::nullopt or empty-braced construction
//   flowing into an optional-wrapped position is a determined FIT
//   (silent) — absence worn out of band, never a set member. A PRESENT
//   value flowing into an optional-wrapped position is still routed to
//   its own inner judge above; absence only widens what is admitted.
//
//   declare.9 (golden wire byte-identity): a std::optional<rfl::
//   Validator<IntegerT, rfl::Minimum<N>>> declaration (no Maximum) is
//   checked, byte-for-byte, against packages/conformance-twins/testdata/
//   optional-scalar-base-set.json's own bytes — the one existing golden
//   row reflect-cpp's own construct vocabulary can spell exactly
//   (a lower-bound-only integer window, absence admitted).
//
// declare.3 (integrality/multiples) is N/A, not a handoff: reflect-cpp
// has no multiple-of validator in its own template vocabulary at all
// (comparisons.hpp declares Minimum/Maximum/ExclusiveMinimum/
// ExclusiveMaximum/EqualTo/NotEqualTo only) — there is no construct to
// recognize, let alone judge.
//
// Every construction-site shape a judge above does not read (a call
// result, a non-integer underlying type flowing into a numeric window,
// a non-literal flowing string, a declared set combining a NumericBound
// with something else) is undetermined, named per its own blocking
// construct — never approximated. The CONTAINMENT-REFUTATION sentence
// mirrors the Python adapter's own wording
// (packages/refinedpy/pyrefly/crates/refinedpy/src/diagnostic_sentences.rs:97,
// containment_refutation): "the flowing set admits values outside the
// declared set."
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_DECLAREDJUDGMENT_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_DECLAREDJUDGMENT_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class TranslationUnitDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per recognized construction site
/// flowing a value into a declared Validator/Literal/Pattern position
/// (optionally std::optional-wrapped), AND once per declaration this
/// unit checks against declare.9's golden wire. Loc is the flowing
/// value expression's own getBeginLoc() for a judged construction site,
/// or the declaration's own getSourceRange().getBegin() for a golden-
/// wire check.
///
/// A determined FIT is silent (a literal/length inside the declared
/// window, a kernel-confirmed subset/member, an admitted std::nullopt).
/// A determined FIRE is named per its own construct:
/// "declared-refinement-value-out-of-range" (a literal, or a literal's
/// length, outside the declared window — both sides compile-time
/// constants, a decided defect, not an open question),
/// "declared-refinement-containment-refuted" (a kernel-confirmed
/// non-subset/non-member, worded with the Python adapter's own
/// containment-refutation sentence, "the flowing set admits values
/// outside the declared set"), or "golden-wire-byte-mismatch" (an
/// optionalLowerBoundWire declaration whose own bytes differ from
/// optional-scalar-base-set.json's). An undetermined premise is named
/// "declared-refinement-containment-not-confirmed" (no live seam, or
/// the seam did not answer) or "declared-refinement-judgment-not-
/// attempted" (every other shape this unit's judges do not read — a
/// call result, a non-integer underlying type, a non-literal flowing
/// string, a declared set this unit has no judge for) — never silently
/// skipped.
void checkDeclaredJudgments(
    const clang::TranslationUnitDecl *TU, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_DECLAREDJUDGMENT_H
