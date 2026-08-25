//
// The float-sort TRANSFER ladder: an expression's flowing value set,
// derived from its operands' own sets through the binary arithmetic
// operators, the conversion casts, and the recognized seed calls.
//
// The integer axis already has this ladder (Transfer.h's
// computeTransferred over SignedWindow). This is its float twin, and it
// carries one thing SignedWindow does not need to: a binary64 value set
// is not always a finite interval. Division by a set admitting zero
// produces +inf, -inf, or NaN as VALUES ([expr.mul] over an IEC 60559
// double — the operation is defined and its result is one of those
// three), and an overflowing product produces +inf the same way. So the
// carrier here is a finite window PLUS three membership bits, and a
// containment judgment against a declared finite window refuses whenever
// any of the three is set — no finite declared set holds an infinity or
// a NaN.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_FLOATTRANSFER_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_FLOATTRANSFER_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "FloatPremise.h"
#include <optional>
#include <string>
#include <vector>

namespace clang {
class ASTContext;
class Expr;
} // namespace clang

namespace clang::tidy::refined {
namespace declared_judgment {

/// One flowing float value set: the FINITE part as a closed window, plus
/// which of the three non-finite binary64 values are also members.
///
/// HasFinite distinguishes "the finite part is [Lo, Hi]" from "there is
/// no finite member at all" (0.0 / 0.0, whose whole set is {NaN}) — the
/// Window fields are not read when it is false.
///
/// Undefined marks a set that DOES NOT EXIST because the operation
/// producing it has undefined behavior ([conv.fpint]'s out-of-range
/// float-to-integer conversion). That is not "every value"; it is "the
/// standard states no value", and the judgment says so in those words
/// rather than serving a window.
struct FloatSet {
  FloatWindow Window{0.0, 0.0};
  bool HasFinite = true;
  bool PlusInfinity = false;
  bool MinusInfinity = false;
  bool NaN = false;
  bool Undefined = false;

  /// The exact finite MEMBER list, when a fully-known construction proved
  /// one — the float twin of SignedWindow::Exact, carried across the
  /// integer-to-float cast so a scatter the integer axis enumerated
  /// ({0, 2, 4, 6} from a bounded repeat) reaches the diagnostic as that
  /// scatter rather than as its hull [0, 6]. Window stays the members'
  /// hull, so every reader that consults only Window still reads a true
  /// statement. Nothing whenever no derivation proved a closed list.
  std::optional<std::vector<double>> Exact;

  bool onlyFinite() const {
    return HasFinite && !PlusInfinity && !MinusInfinity && !NaN && !Undefined;
  }
};

/// FloatSet for a plain finite window.
FloatSet finiteFloatSet(const FloatWindow &Window);

/// How the set reads in a diagnostic — "[0, 2]", "{+∞}", "{NaN}",
/// "[0, 1] ∪ {NaN}". The spelling states members, never a category.
std::string floatSetSpelling(const FloatSet &Set);

/// Root's own flowing float set, derived through:
///
///  - a float or integer LITERAL, and any expression clang folds to a
///    floating compile-time constant ([expr.const] — asked of clang
///    directly, which is what makes std::numeric_limits<double>::max()
///    an exact singleton rather than an opaque call);
///  - `+`, `-`, `*` over two derivable operand sets (FloatPremise.h's
///    own outward-rounded interval members), with an infinite computed
///    endpoint read as the +-infinity MEMBER it is rather than declined;
///  - `/` over two derivable operand sets: the four-corner quotient when
///    the divisor set excludes zero, and the [expr.mul] non-finite
///    members when it does not (a dividend set that also admits zero
///    contributes NaN, since 0 / 0 is NaN);
///  - a `static_cast` between the two binary float sorts (binary32 round
///    trip: the window widened outward by one binary32 ULP at each end,
///    which encloses every rounding [conv.double] permits);
///  - a `static_cast` from an integer expression, over the integer
///    axis's own derived window ([conv.integral]-exact for every value
///    a 32-bit window holds, all far inside binary64's 53-bit mantissa);
///  - `std::stod` of compile-time-constant literal text (its exact
///    converted value) and of anything else (the full binary64 sort,
///    [string.conversions] naming no narrower image);
///  - a `std::uniform_real_distribution<double>(a, b)` draw, which
///    [rand.dist.uni.real] pins to [a, b);
///  - a local float VarDecl whose single straight-line assignment chain
///    this same ladder reads, and a bare float ParmVarDecl narrowed by
///    the enclosing guards (guardedFloatParamWindow).
///
/// Returns std::nullopt when no arm reads Root — the caller declines
/// naming the construct rather than inventing a set.
std::optional<FloatSet> transferFloat(clang::ASTContext &Context,
                                      const ConstructionSite &Site,
                                      const clang::Expr *Root);

/// The full binary64 (or binary32) sort every unread double carries:
/// every finite value, both infinities, and NaN. Spelled the way
/// A2.seed.declaration's own row states it.
std::string fullFloatSortSpelling(bool IsSingle);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
