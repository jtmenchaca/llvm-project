//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The powers unit: arith.7's row, "powers." C++ has NO exponentiation
// OPERATOR — every power is a call to `std::pow` (or `powf`/`powl`),
// declared in `<cmath>` (specifications/cpp/source/numerics.tex line
// 9364-9366, the `[c.math]` synopsis: "constexpr floating-point-type
// pow(floating-point-type x, floating-point-type y);"). Unlike the
// binary64 arithmetic operators (`+`/`-`/`*`/`/`), which IEEE 754 pins
// to an EXACT correctly-rounded result once is_iec559 holds
// (FloatPremise.cpp's own band premise), `std::pow` carries no such
// pin in the vendored standard text: the C++ standard's own `<cmath>`
// synopsis states the SIGNATURE only, deferring accuracy to the
// underlying C library's `pow` (no `[c.math]` clause anywhere in
// numerics.tex states a bit-exact or bounded-error result the way
// `is_iec559` pins `+`/`-`/`*`), so a general `std::pow` call is
// exactly the "unmodeled library call" shape FloatPremise.cpp's own
// float-axis theory already declines to approximate elsewhere.
//
// The one INTEGER-exponent case IS decidable without any such
// accuracy premise: for a nonnegative integer-VALUED exponent (a
// compile-time-constant `double`/`float` literal with no fractional
// part, or an argument of integral type implicitly converted), `pow(x,
// n)` is mathematically `x` multiplied by itself `n` times — exact
// repeated multiplication, needing no accuracy premise at all, the
// same "no kernel ask needed... local interval arithmetic" posture
// FloatPremise.cpp's own doc comment states for its own binary64
// arithmetic members. This unit derives that window via repeated
// application of FloatPremise.h's own derivedMultiplicationWindow
// (outward-rounded at every step, so the accumulated rounding error
// across all `n` multiplications is still a sound enclosure).
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_POWERS_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_POWERS_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per CallExpr naming `std::pow`
/// (or `pow`/`powf`/`powl` resolved to the `<cmath>` overload set) with
/// exactly two arguments, but ONLY when the call cannot be read as an
/// exact nonnegative-integer-exponent repeated multiplication:
///
///  - the exponent argument is not a compile-time-constant integer
///    VALUE (an integer-typed argument, or a floating-point literal
///    with no fractional part) in [0, 64] (bounded so the repeated-
///    multiplication loop this unit runs stays finite and small — a
///    64-fold squaring chain already exceeds any representable
///    double's exponent range for a base outside [-1, 1], so nothing
///    beyond that bound is a shape worth attempting locally);
///  - OR the base argument's own window cannot be read
///    (FloatPremise.h's floatOperandWindow — a float literal, a local
///    double/float VarDecl's straight-line window, or a bare
///    ParmVarDecl dominated by a two-sided guard).
///
/// Both name "float-call-transfer-not-derived" (with a parenthetical
/// naming which half — the exponent shape or the base window — is
/// missing): the general std::pow call is an unmodeled library call,
/// the same named refusal FloatPremise.h's own doc comment states for
/// every math-library call this adapter does not carry an accuracy
/// premise for.
///
/// Emits no diagnostic (records the determined window via
/// recordRefinedFloatWindow instead) once both premises hold: the
/// window is derived by repeated outward-rounded multiplication of the
/// base's own window against itself Exponent times (Exponent==0 always
/// yields the exact point window [1.0, 1.0], the identity).
void checkPowers(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_POWERS_H
