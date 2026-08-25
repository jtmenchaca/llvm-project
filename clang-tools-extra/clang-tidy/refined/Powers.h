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

#include "FloatPremise.h"
#include "MathSuite.h"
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

/// A recognized `std::pow`/`powf`/`powl` call's result set, stated as a
/// FloatImage — the same shape MathSuite.h's own mathCallImage exposes
/// for DeclaredJudgment.cpp's float containment ladder, restated here
/// since std::pow's determinable cases are this unit's construct, not
/// MathSuite.cpp's. Three cases are read, in order, each one narrower
/// than checkPowers' own repeated-multiplication derivation and tried
/// FIRST because each is a SPEC-PINNED exact value independent of the
/// other operand's own window:
///
///  - pow(x, +-0) == 1 for ANY x, even NaN or infinite (C n3220
///    7.12.7.4p6/[c.math]'s own deferral to the C library: "pow(x, +-0)
///    returns 1 for any x, even a NaN") — read whenever the exponent
///    argument is a compile-time-constant floating-point ZERO
///    (EvaluateAsFloat, value exactly 0.0, sign irrelevant), with NO
///    read of the base argument's own window at all: the base's value
///    does not matter, only that ONE evaluates.
///  - pow(+1, y) == 1 for ANY y, even NaN or infinite (the same clause,
///    same citation: "pow(+1, y) returns 1 for any y, even a NaN") —
///    read whenever the base argument is a compile-time-constant
///    floating-point +1.0, with NO read of the exponent argument's own
///    window.
///  - A finite NEGATIVE base with a finite NON-INTEGER exponent, both
///    read as compile-time constants: a domain error yielding EXACTLY
///    {NaN} with no real branch reachable (C n3220 7.12.7.4p2, "a
///    domain error occurs if x is finite and negative and y is finite
///    and not an integer value" — the same clause [c.math] defers
///    pow's behavior to). Answered with FloatImage::NaNOnly set, the
///    same fully-decided shape std::sqrt's own negative half takes.
///  - Every other call: exactly checkPowers' own reading (a
///    nonnegative-integer-constant exponent in [0, 64], repeated
///    outward-rounded multiplication of a derivable base window)
///    restated here so both callers (this function and checkPowers)
///    derive the identical answer from the identical logic rather than
///    two copies that could drift.
///
/// std::nullopt when Call does not name pow/powf/powl, does not have
/// exactly two arguments, or matches none of the three cases above
/// (the base window is not derivable AND neither operand is one of the
/// two pinned constants) — the caller's own generic decline applies.
std::optional<FloatImage>
powCallImage(clang::ASTContext &Context, const clang::CompoundStmt *Body,
             const clang::CallExpr *Call,
             const std::vector<const clang::Expr *> &EnclosingConditions);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_POWERS_H
