//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The shared window-narrowing helpers GuardedDivide.cpp,
// SignedOverflow.cpp, GuardedIndex.cpp, EnumWindow.cpp, and
// SwitchEnumWindow.cpp all need: reading a fixed-width signed integer
// type's exact representable window, peeling an expression down to a
// ParmVarDecl of such a type, narrowing a window by the comparisons an
// enclosing `if` condition proves true, and the wire builders that
// spell a window (or a window minus a value list) as a kernel-askable
// set literal. The window-reading helpers lived in GuardedDivide.cpp's
// anonymous namespace as the guarded-divide unit's own machinery, and
// the wire builders as GuardedDivide.cpp's own file-local functions;
// both moved here verbatim (names and doc comments unchanged) once
// later units needed the same window arithmetic and wire shapes.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_WINDOWNARROWING_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_WINDOWNARROWING_H

#include "clang/Basic/LLVM.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang {
class ASTContext;
class Expr;
class ParmVarDecl;
class QualType;
} // namespace clang

namespace clang::tidy::refined {

/// A fixed-width signed integer window, [-2^(Width-1), 2^(Width-1)-1],
/// as PLAN.md's "plain types seed" section states for every
/// fixed-width integer type: "int32_t seeds the 32-bit signed
/// window." Width comes from ASTContext::getIntWidth, not a hardcoded
/// 32 — the same shape serves int16_t divisors alongside int32_t,
/// bounded to widths an int64_t can hold exactly (up to 64 bits) so
/// the boundary values need no arbitrary-precision string building.
struct SignedWindow {
  int64_t Lo;
  int64_t Hi;
};

/// Recognizes T as a fixed-width SIGNED integer type and returns its
/// exact representable window. Declines (returns std::nullopt) for
/// unsigned types, bool, non-integer types, and any width an int64_t
/// cannot represent exactly (128-bit extensions) — this unit's first
/// determination is scoped to the signed-divisor shape the fixture
/// states (int32_t), the same narrowing PLAN.md's own "no invention"
/// discipline asks for.
std::optional<SignedWindow> signedIntegerWindow(clang::ASTContext &Context,
                                                 clang::QualType T);

/// Peels casts/parens down to a DeclRefExpr naming a ParmVarDecl, or
/// nullptr — the same "read the parameter a set rides on" shape
/// PLAN.md's no-notation path assumes (a plain type IS the seed, no
/// notation needed). Named generically here (not `divisorParam`) since
/// three units now peel this same shape for three different
/// positions: a division's divisor, an addition's operand, an array
/// subscript's index.
const clang::ParmVarDecl *signedParam(const clang::Expr *E);

/// The integer literal an expression names, or nothing.
std::optional<int64_t> integerLiteralValue(const clang::Expr *E);

/// One comparison of Param against an integer literal, read as the
/// bound it puts on Param's window when the comparison is TRUE.
/// `param >= 1` lifts the low bound to 1, `param <= 100` drops the
/// high bound to 100, and the mirrored spellings (`1 <= param`) say
/// the same thing with the sides swapped. Returns false when the
/// comparison is not one this reads, leaving Window untouched.
bool applyComparisonBound(const clang::Expr *Cond,
                          const clang::ParmVarDecl *Param,
                          SignedWindow &Window);

/// The window a THEN-branch condition proves for Param, when every leaf
/// of that condition is a comparison against an integer literal joined
/// by `&&`. `param >= 1 && param <= 100` narrows the plain type
/// window to [1, 100], and a lone `param > 0` narrows it to [1, Hi] —
/// both windows the plain `windowWire` spelling already states, so the
/// same disjointness question the exact-equality guard asks is asked of
/// them. An `||`, a comparison against a non-literal, or any other
/// shape answers nothing rather than a partial narrowing.
bool narrowWindowByCondition(const clang::Expr *Cond,
                             const clang::ParmVarDecl *Param,
                             SignedWindow &Window);

/// The wire literal for the window Lo..Hi, integer, as an
/// atLeast/atMost/integer conjunction — encodeEnclosure's own shape
/// in boundary/encode_sets.lean, spelled directly since this check
/// module has no Lean-side encoder to call into. Numbers wire as
/// {"num": N, "exp": 0} — an exact integer at exponent 0, the same
/// {num,exp} pair encodeNumber's .fin case writes. Moved here
/// (verbatim) from GuardedDivide.cpp's own anonymous namespace once
/// EnumWindow.cpp needed the same wire shape.
std::string windowWire(int64_t Lo, int64_t Hi);

/// The wire literal for the single-element set {Value} — a `oneOf`
/// singleton (encodeForm's `.OneOf w` ⇒ `{"form":"oneOf","w":[...]}`
/// spelling, boundary/encode_sets.lean).
std::string oneOfWire(int64_t Value);

/// The wire literal for the set {Values[0], Values[1], ...} — a
/// `oneOf` over every value in Values, generalizing the single-value
/// oneOfWire to an arbitrary list (the enumerator set a switch's case
/// labels name, e.g.).
std::string oneOfWire(const std::vector<int64_t> &Values);

/// The wire literal for Lo..Hi MINUS the oneOf over Values — the
/// `difference` form wrapping the plain window and a oneOf over
/// Values (encodeForm's `.Difference A B` ⇒
/// `{"form":"difference","A":...,"B":...}` spelling,
/// boundary/encode_sets.lean). GuardedDivide.cpp's windowMinusZeroWire
/// is this generalized to the single-value case ({0}).
std::string windowMinusOneOfWire(int64_t Lo, int64_t Hi,
                                  const std::vector<int64_t> &Values);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_WINDOWNARROWING_H
