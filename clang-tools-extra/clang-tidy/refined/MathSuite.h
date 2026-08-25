//
// The <cmath> suite: math.1 (sqrt/cbrt/exp/log/trig/hypot answer
// exactly where the spec pins exactly, a certified bracket where it
// allows approximation), math.2 (a domain violation is the language's
// own outcome), math.3 (min/max/abs/sign/rounding answer exactly).
//
// WHAT THE C++ STANDARD ITSELF SAYS. numerics.tex's c.math clause
// (\rSec1[c.math], "Mathematical functions for floating-point types")
// states plainly that <cmath>'s contents "are a subset of the C
// standard library header math.h" and cross-references the C standard
// directly (\xrefc{7.12}) rather than restating math.h's own per-
// function accuracy rules — this adapter therefore does NOT claim a
// C-standard citation for sqrt/exp/log/trig's own accuracy text (the C
// standard itself is not vendored here, only the C++ standard), and
// says so rather than inventing one. What IS vendored and IS pinned:
// std::numeric_limits<double>::is_iec559 (support.tex line 1547,
// "true if and only if the type adheres to ISO/IEC/IEEE 60559") is the
// same premise FloatPremise.cpp's fp.1 already reads off TargetInfo.
// IEC 60559 (== IEEE 754) requires sqrt to be CORRECTLY ROUNDED
// (IEEE 754-2019 5.4.1's own general-computational-operation list) —
// this is IEEE 754's own requirement, not a claim invented here, and
// it is exactly what licenses the exact-corner reading below for sqrt:
// under a confirmed is_iec559 premise, std::sqrt(x) IS 𝔽(√x), no
// approximation, so this unit computes the exact result directly the
// same way FloatPremise.cpp's derivedAdditionWindow computes an exact
// enclosure directly once its own premise reads confirmed. exp, log,
// and the trig family carry NO such correct-rounding requirement under
// IEC 60559 — IEEE 754 leaves them "recommended", not required — so
// this unit asks the kernel seam's kernel_transfer for the SAME
// certified bracket the Go adapter's math_unary_transfer.go already
// asks for the identical operation (TransferOpExp == "js.exp" etc.;
// the "js." prefix names the kernel's own wire vocabulary, not a
// JavaScript-specific claim — the certified bracket theory behind it
// is the binary64 sort's, language-agnostic, and this unit reuses the
// exact same op strings kernel_wrapper.c's kernel_transfer answers).
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_MATHSUITE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_MATHSUITE_H

#include "FloatPremise.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <optional>
#include <vector>

namespace clang {
class ASTContext;
class CallExpr;
class CompoundStmt;
class Expr;
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per recognized <cmath> call
/// site inside Function's body, for three shapes:
///
///  - math.1/math.2: a unary call to std::sqrt/std::cbrt/std::exp/
///    std::log/std::log2/std::log10/std::sin/std::cos/std::tan — the
///    QUALIFIED `std::` spelling and a using-declared bare spelling
///    both read alike, matched by the callee's own simpleName with NO
///    namespace gate (Powers.cpp's own namesPowFunction is the landed
///    precedent for this exact <cmath> shape: libc++ resolves every
///    one of these through an inline namespace — std::__1 on the
///    toolchain this fork builds against — so a literal "is the
///    enclosing namespace std" check refuses every call; the earlier
///    isInStdNamespace() gate here was exactly that defect, measured
///    as a total miss on this unit's own fixture) — whose argument
///    reads a finite FloatWindow
///    (FloatPremise.h's floatOperandWindow: a literal, a guarded
///    ParmVarDecl, or a straight-line local). std::sqrt over a
///    provably-nonnegative window is read EXACTLY (is_iec559
///    confirmed, IEC 60559's own correct-rounding requirement for
///    sqrt) and recorded as a determined FloatWindow via
///    recordRefinedFloatWindow, emitting no diagnostic — the same
///    no-diagnostic-on-success shape every other landed unit takes.
///    std::sqrt over a provably-negative window emits NO diagnostic
///    here: the outcome is fully decided ({NaN}, C's domain-error
///    convention), and a determination is not an error — mathCallImage
///    carries it to the judgment layer with NaNOnly set, so the sink
///    that consumes the value refuses it at the sink's own line. An
///    earlier "determined: sqrt-domain-error" report at the CALL line
///    landed where no marker designates and counted as a false
///    positive; the only reportable event is a refusal.
///    exp/log/log2/log10/sin/cos/tan/cbrt ask the kernel seam's
///    kernel_transfer for the certified bracket; a live seam that
///    answers records the returned window, an unanswered/dead seam
///    reports "undetermined: the kernel seam did not answer (the
///    approximated-function bracket could not be asked)". log/log2/
///    log10 over a window entirely at or below 0 emit no diagnostic
///    for the same reason sqrt does not: the pole/domain outcome is
///    decided, and the judgment layer reads it rather than this loop
///    printing it. An unguarded sin/cos operand still
///    reports the same "undetermined: math-operand-window-not-derived"
///    every other name here reports for a non-finite-window operand —
///    even though the whole-domain [-1, 1] union {NaN} fact IS
///    derivable for sin/cos with no operand window at all (see
///    mathCallImage below): this loop only ever prints a diagnostic
///    sentence or records a plain FloatWindow, neither of which can
///    carry a NaN-admitting set, so printing the fact here would be a
///    diagnostic with no containment judge consuming it — a position
///    moved between two non-determining buckets, not an actual
///    determination. mathCallImage exposes the fact for a real
///    consumer (DeclaredJudgment's float containment ladder) instead.
///  - math.1: std::hypot(x, y) (2-argument only; the 3-argument
///    c.math.hypot3 overload is not read) over two finite FloatWindows
///    asks the kernel seam's kernel_transfer with op "js.hypot" (the
///    same certified bracket the Go adapter's math_unary_transfer.go
///    reuses for JS's own Math.hypot) — "undetermined: the kernel
///    seam did not answer" on a dead/unanswering seam.
///  - math.3: std::min/std::max/std::abs and std::floor/std::ceil/
///    std::round/std::trunc, each read through the SAME double-typed
///    call recognition and FloatPremise.h operand-window reading every
///    other name in this unit uses — the int overloads of min/max/abs
///    are NOT read by this unit (a plain `int` operand does not match
///    isBinaryFloatType, so floatOperandWindow declines it the same
///    way an unguarded double parameter does; the integer axis's own
///    min/max/abs reading, if built, belongs to a unit reading through
///    WindowNarrowing.h's signedParam/localVarWindowAtUse instead).
///    Every one of these is answered LOCALLY (no kernel ask): min/max
///    take the pointwise min/max of the two windows' endpoints, abs
///    folds a window straddling zero to [0, max(|Lo|,|Hi|)], and the
///    four roundings apply their own exact endpoint function
///    (std::floor/std::ceil/std::round/std::trunc, monotone and exact
///    by their own definitional \returns clauses) to both endpoints.
///    A POINT window (Lo == Hi, e.g. a literal argument) reads back
///    its own exact value for every one of these — the same "a fully
///    known construction never gets a deferred or silent answer"
///    discipline i-strings.cpp's own header states. Recorded via
///    recordRefinedFloatWindow; emits no diagnostic on success.
///
/// An operand whose window floatOperandWindow/localVarWindowAtUse
/// cannot read (an unguarded bare parameter, a call result, ...)
/// reports "undetermined: math-operand-window-not-derived" — the
/// first blocking construct, named directly, for every shape above.
void checkMathSuite(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// The window a recognized <cmath> call's result carries, read WITHOUT
/// any diagnostic and WITHOUT any kernel ask — the composition
/// FloatPremise.cpp's localFloatVarWindowAtUse needs to fold a local
/// double's straight-line initializer through when that initializer is
/// itself a math-suite call result (D2.propagate.cpp's spec_then_spec_
/// inside: `double s1 = std::sqrt(16.0); double s2 = std::sqrt(s1);` —
/// s1's own window must be readable before s2's sqrt argument can be).
/// Scoped to exactly the two shapes checkMathSuite itself answers with
/// NO kernel ask: std::sqrt over a provably-nonnegative operand window
/// (IEC 60559 correct-rounding, once is_iec559 is confirmed for
/// Context), and the math.3 local-arithmetic family (min/max/abs/
/// floor/ceil/round/trunc). Declines (std::nullopt) for every other
/// recognized name (the kernel-transfer family: cbrt/exp/log/log2/
/// log10/sin/cos/tan/hypot) and for sqrt over a window that is negative
/// or straddles zero — those need either a KernelSeam this read path
/// does not carry, or a domain-split this unit does not build; naming
/// them here as a decline is honest rather than silently wrong. Call
/// itself may name any free function; one this unit does not
/// recognize at all (isRecognizedMathName's own table) also declines,
/// the same way an unrecognized name declines in checkMathSuite.
std::optional<FloatWindow>
noSeamMathCallWindow(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                      const clang::CallExpr *Call,
                      const std::vector<const clang::Expr *>
                          &EnclosingConditions);

/// A recognized <cmath> call's result set stated as a finite FloatWindow
/// PLUS whether NaN is also a member — the one shape noSeamMathCallWindow
/// itself cannot carry, since FloatWindow's own invariant (FloatPremise.h)
/// is both endpoints finite. Today the only producer is mathCallImage's
/// own sin/cos branch below; AdmitsNaN is false for every other caller's
/// use of this struct (a plain FloatWindow lifted in, NaN excluded) so a
/// consumer can treat Window as the exact answer whenever AdmitsNaN is
/// false, and as "Window union {NaN}" whenever it is true.
struct FloatImage {
  FloatWindow Window;
  bool AdmitsNaN;
  /// True when the call's result is EXCLUSIVELY NaN — no finite value
  /// is reachable at all (std::sqrt of a provably-negative operand,
  /// std::sin/std::cos of a provably-infinite or NaN operand — [c.math]
  /// pins each to NaN outright, no real branch survives). Window still
  /// carries SOME finite pair (never read by a consumer when this is
  /// true) purely to satisfy FloatImage's own always-a-window shape;
  /// the containment message states '{NaN}' instead of a numeric
  /// interval whenever this is set, distinguishing a fully-decided
  /// NaN-only result (A2.xfer.sqrt's own sqrt_negative_outside,
  /// A2.xfer.trig's own sin_infinity_outside) from a MAYBE-NaN,
  /// maybe-finite-window result (AdmitsNaN alone, sin/cos over an
  /// operand whose own finiteness is not itself known) — the finite
  /// window's own text is still the honest thing to state for the
  /// latter, since the finite half is a real, reachable part of the
  /// result set, unlike the former where it never is. Defaults false
  /// for every producer that has not read a domain split.
  bool NaNOnly = false;
  /// The EXACT member list, when the producer proved one — a rounding
  /// call over a small integer-spanning window (std::floor over
  /// [2.5, 3.5] is exactly {2, 3}), copysign's two-signs answer
  /// ({-1, 1}), a pinned special value. Window stays the members'
  /// hull, the same shape SignedWindow::Exact keeps beside Lo/Hi
  /// (WindowNarrowing.h); the containment message spells the member
  /// list when this is present. std::nullopt for the ordinary
  /// interval-only image.
  std::optional<std::vector<double>> Exact;
  /// The set's own SYMBOLIC name, when the operation states one the
  /// numeric endpoints do not: `[1, e]` for std::exp over [0, 1],
  /// `[0, pi]` for std::acos, `a k-ulp window around 2` for
  /// std::log10(100). An APPROXIMATED transfer (one [c.math] does not
  /// pin exactly — every kernel-asked name in this unit) carries the
  /// true enclosing interval in Window AND the k-ulp phrasing here,
  /// because a bare numeric interval read off the certified bracket's
  /// own endpoints would state more precision than the operation
  /// carries. An EXACTLY pinned corner (cos(0), copysign, the four
  /// roundings) leaves this empty and lets Window/Exact speak. The
  /// consumer (DeclaredJudgment/Numeric/Float.cpp) prints this string
  /// verbatim as the flowing set's own name whenever it is present.
  std::optional<std::string> Spelling;
};

/// std::sin/std::cos's result set over ANY double operand — finite,
/// +-infinity, or NaN — read WITHOUT any diagnostic and WITHOUT any
/// kernel ask, the same no-diagnostic composition noSeamMathCallWindow
/// itself is. This is the one answer in the whole suite that needs NO
/// operand window at all: [c.math] (numerics.tex's \rSec1[c.math],
/// "Mathematical functions for floating-point types") declares
/// std::sin/std::cos over the WHOLE floating-point-type domain, not a
/// domain-restricted subset the way std::sqrt/std::log are, so every
/// double is a valid argument regardless of whether floatOperandWindow
/// can read a finite bound for it. NaN propagates from a NaN or
/// infinite argument (IEEE 754's own NaN-propagation rule: any
/// operation on a NaN operand yields NaN, and the C library's
/// convention for sin/cos of +-infinity is the same NaN result, since
/// the pole at infinity has no defined angle), and every FINITE
/// argument's image is bounded to the closed interval [-1, 1] by sin
/// and cos's own mathematical definition. So the answer is always
/// FloatWindow{-1.0, 1.0} with AdmitsNaN true, independent of the
/// operand's own window — a fully determined fact, computed locally,
/// consumed by DeclaredJudgment.cpp's own float containment ladder
/// (flowingFloatImage). A compile-time-constant argument that is
/// itself infinite or NaN narrows the answer further, to EXACTLY
/// {NaN} (FloatImage.NaNOnly set) — A2.xfer.trig's own
/// sin_infinity_outside: `std::sin(INFINITY)` has no finite branch at
/// all, unlike the ordinary [-1, 1] union {NaN} case.
///
/// std::sqrt(x) over a FINITE operand window (Body non-null,
/// floatOperandWindow-derivable): the [c.math] domain split —
/// nonnegative reads the EXACT sqrt image with AdmitsNaN false (IEC
/// 60559's own correct-rounding requirement, the same exact-corner
/// read noSeamMathCallWindow's own sqrt arm takes); fully negative
/// reads EXACTLY {NaN} (NaNOnly set, math_errhandling's domain-error
/// convention — A2.xfer.sqrt's own sqrt_negative_outside); straddling
/// zero reads [0, sqrt(Hi)] with AdmitsNaN true (sqrt is monotone over
/// its own nonnegative half). An undeterminable operand window
/// declines (std::nullopt) rather than serve sin/cos's own
/// whole-domain fact for a function whose domain is NOT the whole
/// reals — std::sqrt over an unbounded operand states nothing this
/// reader answers.
///
/// EVERY OTHER recognized <cmath> name answers through this same
/// reader, in three tiers:
///
///  - The SPEC-PINNED corners, answered EXACTLY with no kernel ask at
///    all, because [c.math] fixes the value outright rather than
///    allowing an approximation: cos(0) == 1, tan(0) == +0,
///    acos(1) == +0, asin(0) == +0, cosh(0) == 1, and sin/cos of a
///    compile-time-constant infinity or NaN ({NaN}, NaNOnly). Each
///    reads its own argument as a compile-time constant and answers a
///    point window; no bracket is asked for a value the standard
///    already states.
///  - copysign(m, s), whose answer is the SIGN BIT of s applied to
///    |m| — exact, local, and the one shape a window reader cannot
///    state, since +0 and −0 share a window but not a sign bit
///    (copysign(1, −0.0) is exactly {−1}, not {1}). A
///    compile-time-constant s answers the single signed value; a
///    non-constant s answers the exact two-member set {−|m|, |m|}
///    through FloatImage::Exact.
///  - The four roundings (floor/ceil/round/trunc) over a finite
///    operand window, answered EXACTLY and locally: each is monotone
///    and integer-valued, so the image of [Lo, Hi] is the integer run
///    from f(Lo) to f(Hi) — an EXACT MEMBER LIST (FloatImage::Exact)
///    whenever that run is short, which is what lets the sink spell
///    std::floor over [2.5, 3.5] as the {2, 3} it is rather than the
///    looser interval [2, 3]. std::round is C++'s own
///    round-half-AWAY-from-zero (not the kernel's js.round, which
///    ties toward +infinity — the two disagree at every negative
///    halfway case), so it is computed here rather than asked.
///  - The APPROXIMATED family, which asks the kernel seam's
///    kernel_transfer for the certified bracket it already proves:
///    exp, log, log2, log10, sin, cos, tan, asin, acos, atan, sinh,
///    cosh, tanh, cbrt (unary), and atan2, hypot (binary). The op
///    strings are the kernel's own wire vocabulary
///    (boundary/javascript.lean's transferOfOp1/transferOfOp2 table);
///    the "js." prefix names that table, not a JavaScript-specific
///    claim, since the certified bracket theory behind each is the
///    binary64 sort's own. Every one of these carries a Spelling
///    naming the window as k-ulp-approximated, since [c.math] defers
///    to the C standard for their accuracy and pins none of them.
///    A dead or unanswering seam declines (std::nullopt) rather than
///    serving a window nothing certified.
///
/// The log family's own domain edge is read before any ask: an
/// operand window entirely at or below 0 answers EXACTLY {NaN}
/// (NaNOnly), math_errhandling's domain-error convention, the same
/// split std::sqrt's negative half already takes.
///
/// Declines (std::nullopt) for a name this unit does not recognize,
/// for an argument count the name does not take, and for an operand
/// whose own finite window floatOperandWindow cannot read (except
/// sin/cos, whose whole-domain answer needs none) — the same
/// recognition/arity floor every other reader in this unit draws.
std::optional<FloatImage>
mathCallImage(clang::ASTContext &Context, KernelSeam *Seam,
              const clang::CompoundStmt *Body, const clang::CallExpr *Call,
              const std::vector<const clang::Expr *> &EnclosingConditions);

/// The k-ulp phrasing an APPROXIMATED float window's own answer takes
/// — "a k-ulp window around 2" when the window's two ends are the same
/// number at reader precision, "a k-ulp window around [1, 4]" when they
/// genuinely differ. Exposed for Powers.cpp, whose repeated
/// outward-rounded multiplication produces a window with the same
/// property the certified brackets have: the true result lies inside
/// it, but the endpoints themselves are not the result, so spelling
/// their full binary64 expansion (1.0000000000000002, …) would state a
/// precision the derivation does not carry.
std::string approximatedWindowSpelling(const FloatWindow &Window);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_MATHSUITE_H
