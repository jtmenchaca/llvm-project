//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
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
///    std::sqrt over a provably-negative window reports the math.2
///    domain outcome: "determined: sqrt-domain-error (negative
///    argument; C's domain-error convention returns NaN, see this
///    unit's own comment on math_errhandling)" — a DETERMINED report,
///    not an undetermined one, since the outcome is fully decided.
///    exp/log/log2/log10/sin/cos/tan/cbrt ask the kernel seam's
///    kernel_transfer for the certified bracket; a live seam that
///    answers records the returned window, an unanswered/dead seam
///    reports "undetermined: the kernel seam did not answer (the
///    approximated-function bracket could not be asked)". log/log2/
///    log10 over a window straddling or at 0 report the math.2 domain
///    outcome instead of asking the seam: "determined: log-domain-
///    error (zero or negative argument; math_errhandling's pole/
///    domain-error convention)". An unguarded sin/cos operand still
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
/// with no consumer wired to it yet: nothing in this unit prints or
/// records it (see checkMathSuite's own comment on why an unguarded
/// sin/cos operand still falls through to the plain undetermined
/// decline); a future caller composing a containment judgment over a
/// NaN-admitting declared set is the intended consumer. Declines
/// (std::nullopt) for every recognized name other than sin/cos, and
/// for a sin/cos call with an argument count other than one — the same
/// recognition/arity floor every other reader in this unit draws.
std::optional<FloatImage>
mathCallImage(const clang::CallExpr *Call);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_MATHSUITE_H
