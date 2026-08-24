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
///    domain-error convention)".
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

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_MATHSUITE_H
