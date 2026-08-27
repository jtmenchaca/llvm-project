//
// The float-premise unit: the naming/recognition rung for the three
// float-axis shapes h-floats.cpp states as designed-undetermined
// (fp.1-fp.3, arith.5's float note) — arithmetic (`+`/`-`/`*`),
// zero-division, and NaN-admitting comparison. Every RefinedCpp binary64 claim
// rides on std::numeric_limits<double>::is_iec559 reading true for the
// compiling toolchain (PLAN.md "Band premises") — this unit reads that
// premise's two decidable halves at check time (the target's double
// format IS IEEE-754 binary64, per TargetInfo::getDoubleFormat(); no
// fast-math-family LangOptions field refuses it, the same fields
// RefinedCheck::checkBandPremises already reads off ASTContext::
// getLangOpts()) and uses the outcome to name which blocking construct
// a recognized float shape reports (or, for arithmetic with finite
// operand windows, to serve a determined result window instead).
//
// The addition shape now carries a real binary64 arithmetic member
// (derivedAdditionWindow in FloatPremise.cpp, with subtraction and
// multiplication siblings for the same operator family): WHEN the band
// premise is confirmed and unrefused, AND both operands read a finite,
// NaN-excluding FloatWindow, the arithmetic is reported as a determined
// window via recordRefinedFloatWindow rather than left undetermined.
// Three operand shapes supply that FloatWindow: a float literal; a
// local double/float VarDecl whose value the straight-line-plus-one-if
// derivation localFloatVarWindowAtUse builds; and a bare ParmVarDecl
// DOMINATED BY A TWO-SIDED GUARD, via guardedFloatParamWindow —
// `if (a >= 0.0 && a <= 1.0) { ...a + b... }` derives [0.0, 1.0] for
// `a` because IEEE 754 makes every ordering comparison false on NaN
// (fp.1), so a TRUE `a >= 0.0` already excludes NaN on that branch, and
// once BOTH sides are guard-proven finite the parameter stops being
// the unbounded a-plain-types.cpp echo_f64 seed ("every finite double,
// NaN, and both infinities") and becomes a finite interval this
// member's outward-rounding arithmetic (see derivedAdditionWindow's own
// comment) is sound over. An UNGUARDED bare ParmVarDecl operand, or one
// guarded only one-sided (leaving the other bound at +-infinity), is
// NOT such an operand, and a recognized arithmetic site with one still
// reports undetermined — but the sentence names the TRUE blocker now:
// "float-parameter-bound-not-derived", not "ieee-premise-not-yet-read"
// (the premise IS read at that point; is_iec559 confirmed, unrefused —
// the operand's own window is what is missing). h-floats.cpp's
// add_two_doubles (unguarded) and h2-fastmath.cpp's add_under_fast_math
// (band refused) each keep their own distinct undetermined sentence for
// that reason. No kernel seam is asked for any of this: local interval
// arithmetic and local guard-narrowing this unit derives itself, the
// same "no kernel ask needed" shape SignedOverflow.cpp's
// derivedSumWindow/WindowNarrowing's narrowWindowByCondition already
// are for the integer axis.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_FLOATPREMISE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_FLOATPREMISE_H

#include "clang/AST/Decl.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <optional>
#include <string>
#include <vector>

namespace clang {
class ASTContext;
class CompoundStmt;
class Expr;
class FunctionDecl;
class ParmVarDecl;
class QualType;
} // namespace clang

namespace clang::tidy::refined {

/// A closed binary64 interval [Lo, Hi], Lo and Hi both finite (never
/// NaN, never +-infinity) — the float-sort analog of WindowNarrowing.h's
/// SignedWindow, scoped to this unit only: no other check module reads
/// or writes a FloatWindow today, so it lives here rather than in the
/// shared WindowNarrowing.h (whose own SignedWindow is int64-only by
/// design, per its doc comment). A finite-endpoints invariant is upheld
/// by every reader that PRODUCES a FloatWindow (floatLiteralWindow,
/// localFloatVarWindowAtUse) — nothing here re-checks it, so a caller
/// must not construct one from an unvalidated NaN/infinity value.
struct FloatWindow {
  double Lo;
  double Hi;
};

/// One determined float window at one source range — the float-sort
/// twin of RefinedWindows.h's RefinedWindow, kept local to this unit
/// (rather than added to RefinedWindows.h's own int-only sink) since
/// no other check module derives a float window yet. Range is the
/// arithmetic expression's own token range, Window the derived [Lo,
/// Hi], and Sort the plain scalar sort name ("double" or "float").
struct RefinedFloatWindow {
  clang::SourceRange Range;
  FloatWindow Window;
  std::string Sort;
};

/// The per-translation-unit sink checkFloatPremises writes determined
/// float windows into, mirroring RefinedWindows.h's RefinedWindowSink
/// exactly (same thread-local-pointer install/clear discipline, same
/// bracket owned by ParsedAST::build()) but carrying FloatWindow
/// entries instead of SignedWindow ones.
class RefinedFloatWindowSink {
public:
  void Add(clang::SourceRange Range, const FloatWindow &Window,
           std::string Sort) {
    Windows.push_back({Range, Window, std::move(Sort)});
  }

  const std::vector<RefinedFloatWindow> &Entries() const { return Windows; }

private:
  std::vector<RefinedFloatWindow> Windows;
};

/// Installs Sink as the thread's active RefinedFloatWindowSink, the
/// float-sort twin of RefinedWindows.h's setActiveRefinedWindowSink.
/// Pass nullptr to clear it.
void setActiveRefinedFloatWindowSink(RefinedFloatWindowSink *Sink);

/// Records one determined float window at Range if a sink is currently
/// installed on this thread; a no-op otherwise (the same silent-outside-
/// ParsedAST::build() shape recordRefinedWindow already has).
void recordRefinedFloatWindow(clang::SourceRange Range,
                               const FloatWindow &Window,
                               const std::string &Sort);

/// A guard-comparison's bound on ONE double/float ParmVarDecl's window
/// — the float-sort restatement of WindowNarrowing.h's
/// applyComparisonBound, mirrored exactly (same `param <op> literal`
/// normalization, same mirrored-spelling opcode flip) but narrowing a
/// FloatWindow's double Lo/Hi instead of a SignedWindow's int64 ones,
/// against a float-literal bound (floatLiteralValue) instead of an
/// integer one. `a >= 0.0` raises Window.Lo to 0.0; `a <= 1.0` lowers
/// Window.Hi to 1.0; the four ordering opcodes (`<`, `<=`, `>`, `>=`)
/// are read the same way the integer version reads them — `==`/`!=`
/// are not, since neither pins one side of an interval the way an
/// ordering comparison does. Returns false (Window untouched) when Cond
/// is not `Param <op> <float-literal>` in either spelling.
///
/// NaN-exclusion is the soundness property this rests on, stated
/// plainly: IEEE 754 makes every ordering comparison FALSE when either
/// operand is NaN (fp.1's own premise, the same rule
/// isOrderingOpcode's own doc comment in FloatPremise.cpp cites for the
/// bare-comparison shape) — so `a >= 0.0` being TRUE on some branch
/// already proves `a` is not NaN on that branch (NaN would have made
/// the comparison false, sending control the OTHER way). A `>=`/`<=`/
/// `<`/`>` guard is therefore NaN-excluding by IEEE 754's own ordering
/// rule, not by an extra check this function performs — reading the
/// bound is all that is needed once the comparison is known true.
/// Param is a VarDecl rather than a ParmVarDecl because a guard states
/// the identical bound about a LOCAL — `computed <= 150.0` says of
/// `computed` exactly what `a <= 150.0` says of a parameter — and
/// guardedFloatLocalWindow below reads the same table. Every existing
/// parameter caller passes unchanged (ParmVarDecl IS-A VarDecl).
bool applyFloatComparisonBound(const clang::Expr *Cond,
                                const clang::VarDecl *Param,
                                FloatWindow &Window);

/// The window a THEN-branch condition proves for Param, peeling `&&`
/// the same way WindowNarrowing.h's narrowWindowByCondition does — the
/// float-sort restatement, folding every `&&`-joined leaf through
/// applyFloatComparisonBound rather than requiring a single comparison.
bool narrowFloatWindowByCondition(const clang::Expr *Cond,
                                   const clang::VarDecl *Param,
                                   FloatWindow &Window);

/// Derives Param's FloatWindow from EnclosingConditions — every `if`
/// condition whose THEN-branch encloses the use site, collected the
/// same way GuardedDivide.cpp's DivisionCollector::Found::
/// EnclosingConditions is (FloatSiteCollector's own ActiveConditions
/// stack, pushed/popped in TraverseIfStmt). Starts from the unbounded
/// seed [-infinity, +infinity] and narrows both sides via
/// narrowFloatWindowByCondition across every enclosing condition, in
/// order. Returns std::nullopt UNLESS both Lo and Hi end up finite: a
/// single one-sided guard (`a >= 0.0` alone, with no upper bound
/// anywhere) proves Param is not NaN but leaves Hi at +infinity, which
/// is not a FloatWindow this unit's arithmetic can enclose (its
/// documented invariant is BOTH endpoints finite) — so a derivation
/// that only narrows one side declines exactly the way an unguarded
/// parameter does, naming the same construct, until a second guard
/// closes the other side. This is the eliminating counterpart to
/// floatOperandWindow's decline for a bare, unguarded ParmVarDecl
/// operand: once both bounds are guard-proven finite, the operand
/// stops being an unenclosable full-domain parameter and becomes a
/// finite FloatWindow the arithmetic members can take.
std::optional<FloatWindow>
guardedFloatParamWindow(const clang::ParmVarDecl *Param,
                         const std::vector<const clang::Expr *>
                             &EnclosingConditions);

/// The window a two-sided enclosing guard proves for a LOCAL double/float
/// VarDecl, independent of where the local's value came from.
///
/// The finite-both-sides gate this shares with guardedFloatParamWindow
/// carries a second, heavier duty here. A local's value is decided by its
/// initializer, so when that initializer went unread the set the local
/// ranges over is UNKNOWN, and a guard — which only REMOVES values —
/// cannot turn unknown into a derived set by moving ONE bound. A
/// TWO-sided guard is not that operation: `if (computed >= 0 && computed
/// <= 150)` encloses the value outright, since [stmt.if] makes both
/// conjuncts true throughout the taken branch, so the value lies in
/// [0, 150] whatever the initializer computed. IEEE 754's ordering rule
/// (every ordering comparison is false on NaN) is what additionally makes
/// that enclosure NaN- and infinity-free, hence finite.
///
/// std::nullopt when the guards leave either bound at an infinity — a
/// one-sided guard over an unread base states nothing this unit can
/// serve — or when they empty the window.
std::optional<FloatWindow>
guardedFloatLocalWindow(const clang::VarDecl *Local,
                         const std::vector<const clang::Expr *>
                             &EnclosingConditions);

/// One binary arithmetic operand's FloatWindow: a float or integer
/// literal read directly, a local double/float VarDecl's window at
/// this use site (the straight-line-plus-one-if derivation, which
/// itself now also folds in a recognized no-seam <cmath> call result
/// stored as the local's own initializer or assigned value — see
/// FloatPremise.cpp's assignedFloatValueWindow), or a bare ParmVarDecl
/// dominated by a two-sided enclosing guard (guardedFloatParamWindow,
/// against EnclosingConditions — every `if` condition whose
/// THEN-branch encloses this operand's own use site). A LOCAL whose
/// value-origin the straight-line reader could NOT derive falls last to
/// guardedFloatLocalWindow, which answers only when a two-sided
/// enclosing guard states the set outright (see its own doc for why a
/// complete enclosure needs nothing from the unread initializer, and
/// why a one-sided one is not such a claim). Returns
/// std::nullopt for anything else (a call result read as THIS
/// operand directly, rather than through a local var's initializer; a
/// field access; an unguarded or one-sided-guarded bare parameter or
/// local; ...) — the caller declines the whole derivation rather than
/// guess at an unread shape.
/// Exposed (moved out of FloatPremise.cpp's own anonymous namespace)
/// so a second consumer — the fact exporter, deriving a function's
/// return window rather than reporting a diagnostic — can read the
/// same operand window checkFloatPremises' arithmetic-site loop reads,
/// without a second copy of this composition.
std::optional<FloatWindow>
floatOperandWindow(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                    const clang::Expr *Operand,
                    const std::vector<const clang::Expr *>
                        &EnclosingConditions);

/// True when T is `double` or `float` — the two binary floating-point
/// sorts this unit's premise and arithmetic cover (`long double` is
/// excluded; see FloatPremise.cpp's own doc comment on this same
/// check). Exposed for the same reason floatOperandWindow is: the fact
/// exporter needs to recognize a double/float-typed parameter or
/// return type before it asks this unit for a window over it.
bool isBinaryFloatType(clang::QualType T);

/// The IEEE-754 band premise's first half (fp.1), exposed from this
/// unit's own anonymous-namespace targetIsIEEEBinary64: true when
/// Context's target double format IS binary64
/// (TargetInfo::getDoubleFormat() compared against
/// llvm::APFloat::IEEEdouble(), the same comparison
/// checkFloatPremises reads before trying its own arithmetic member).
/// MathSuite.cpp reads this before trusting std::sqrt as exactly
/// correctly-rounded (IEC 60559's own requirement, is_iec559 —
/// support.tex:1547) — the same premise gate, reused rather than
/// re-derived a second time in a second file.
bool targetIsIEEEBinary64Public(const clang::ASTContext &Context);

/// The derived window for `A + B` given both operands' own finite
/// windows, outward-rounded via std::nextafter so the true real-valued
/// sum is always enclosed — see FloatPremise.cpp's own doc comment for
/// the monotonicity argument this rests on (is_iec559 confirmed, no
/// fast-math band refusal; the caller reads that premise before this
/// is ever invoked).
FloatWindow derivedAdditionWindow(const FloatWindow &A, const FloatWindow &B);

/// The derived window for `A - B` — the same outward-rounded
/// monotonicity argument as addition, restated for subtraction: the
/// exact real difference ranges over [A.Lo-B.Hi, A.Hi-B.Lo].
FloatWindow derivedSubtractionWindow(const FloatWindow &A,
                                      const FloatWindow &B);

/// The derived window for `A * B` — the four-corner interval-
/// multiplication rule (not monotone in a fixed direction over
/// intervals that may straddle zero), each corner outward-rounded the
/// same way the addition/subtraction endpoints are.
FloatWindow derivedMultiplicationWindow(const FloatWindow &A,
                                         const FloatWindow &B);

/// Report(Loc, Message) is called once per recognized float-axis site
/// inside Function's body that is still undetermined, for each of the
/// shapes h-floats.cpp states:
///
///  - a plain `a + b`, `a - b`, or `a * b` over two `double`/`float`-
///    typed operands, WHEN the IEEE-754 band premise (the target's
///    double format is binary64, and no fast-math LangOptions field is
///    set) is unconfirmed: reports "ieee-premise-not-yet-read".
///  - the same shape WHEN the band premise is confirmed but REFUSED (a
///    fast-math field is set): reports "fast-math-band-refused",
///    naming the refusing flag.
///  - the same shape WHEN the band premise is confirmed and unrefused
///    AND both operands read a finite, NaN-excluding FloatWindow (a
///    float literal; a local double/float VarDecl whose value
///    localFloatVarWindowAtUse bounds; OR a bare ParmVarDecl guarded by
///    an enclosing `if`'s two-sided condition, via
///    guardedFloatParamWindow — `if (a >= 0.0 && a <= 1.0) { ...a +
///    b... }` derives a for a): records the derived result window via
///    recordRefinedFloatWindow and reports NOTHING (the determined-fact,
///    no-diagnostic-on-success path SignedOverflow.cpp's addition
///    member already takes). Still reports
///    "undetermined: float-parameter-bound-not-derived" (premise
///    confirmed, unrefused — is_iec559 IS read, the blocker is the
///    operand's own window) when an operand's window cannot be read
///    this way — in particular an UNGUARDED bare ParmVarDecl operand,
///    or one guarded only one-sided (leaving the other bound at
///    +-infinity), whose window is not a finite bound this member can
///    enclose.
///  - `x / <float-literal 0.0>` (or `0.0f`), a `double`/`float`
///    division whose RHS is a literal zero: reports
///    "float-infinity-result-not-derived" unconditionally — the
///    binary64 theory's division member for the widened (+-infinity,
///    NaN-admitting) result shape is not built yet, regardless of the
///    band premise's own state.
///  - a relational comparison (`<`, `<=`, `>`, `>=`, `==`, `!=`) whose
///    LHS or RHS is a `double`/`float`-typed DeclRefExpr, BUT ONLY when
///    that comparison's own truth value is read directly (a bare
///    `return x >= 0.0;`, a variable initializer, an argument — any
///    position other than an `if` guard): reports
///    "nan-comparison-unordered-not-modeled" unconditionally — no
///    NaN-aware narrowing member exists yet to state what either
///    branch admits, independent of the band premise.
///
/// Comparison POSITIONS this unit does NOT read: a comparison that is
/// itself an `if` statement's own condition, or a `&&`-joined leaf of
/// one (`if (x >= 0.0 && x <= 100.0)`), is left entirely to the
/// narrowing machinery WindowNarrowing.h already owns for that
/// position (narrowWindowByCondition/applyComparisonBound) — this unit
/// declines to re-diagnose a comparison a different reader already
/// owns, so a guarded shape like h-floats.cpp's truncate_in_range
/// (guard-narrowed, then truncated) is never touched here regardless
/// of whether it involves float operands.
///
/// Loc is each construct's own getBeginLoc(). Declines (reports
/// nothing) for `static_cast<IntegerType>(FloatExpr)` truncation sites
/// — the designed-fit float-to-int conversion row stays silent here,
/// left to the conversion axis's own unit.
///
/// The premise read for the addition shape is per-EXPRESSION
/// (BinaryOperator::getFPFeaturesInEffect, which resolves any
/// enclosing `#pragma clang fp fast`/`#pragma float_control` override
/// before falling back to the TU-wide LangOptions) — but one clang-tidy
/// invocation compiles one TU under one flag set, so two additions in
/// the SAME file with no such pragma between them read the identical
/// verdict. h-floats.cpp's add_two_doubles (unguarded operands, no
/// -ffast-math) reports "float-parameter-bound-not-derived";
/// h2-fastmath.cpp's add_under_fast_math (its own declared -ffast-math
/// flag) reports "fast-math-band-refused" instead — the two rows
/// already live in distinct files with distinct declared compile flags
/// (h2-fastmath.cpp's own refined-cpp-flags line), so this is an
/// ordinary per-file flag difference rather than a same-invocation
/// ambiguity.
void checkFloatPremises(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_FLOATPREMISE_H
