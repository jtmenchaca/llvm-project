#include "IntegralCongruence.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Type.h"
#include <algorithm>
#include <cstdint>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// The UNSIGNED residue of Value modulo Modulus — always in
/// [0, Modulus - 1] for any integer Value, positive or negative
/// ([conv.integral]'s own "congruent modulo 2^N" rule, read before any
/// sign-specific reinterpretation).
int64_t unsignedResidue(int64_t Value, int64_t Modulus) {
  int64_t Residue = Value % Modulus;
  if (Residue < 0)
    Residue += Modulus;
  return Residue;
}

/// The unique value in the destination's own signed range that is
/// congruent to Value modulo 2^DestWidth — [conv.integral]'s own rule,
/// computed via the unsigned residue (unsignedResidue) re-read as a
/// two's-complement signed value: a residue at or past the
/// destination's own sign bit (>= 2^(DestWidth-1)) is the negative
/// value residue - 2^DestWidth, matching bits.1's own representation
/// rule.
int64_t congruentValue(int64_t Value, unsigned DestWidth, int64_t Modulus) {
  int64_t Residue = unsignedResidue(Value, Modulus);
  int64_t HalfModulus = int64_t(1) << (DestWidth - 1);
  return Residue >= HalfModulus ? Residue - Modulus : Residue;
}

/// The generic "reduce a mathematical window through congruence-
/// modulo-Modulus, reading each endpoint back via ResidueOf" derivation
/// every congruence/wrap member in this file shares: a contiguous
/// image when the mathematical span fits in one period and does not
/// cross ResidueOf's own wrap point, else the destination's own full
/// [DestLo, DestHi] window. ResidueOf is congruentValue (signed
/// destination) or unsignedResidue (unsigned destination) — the two
/// ways [conv.integral]'s same modular residue gets read back into a
/// concrete destination sort.
template <typename ResidueFn>
SignedWindow reduceThroughCongruence(int64_t MathLo, int64_t MathHi,
                                     int64_t Modulus, int64_t DestLo,
                                     int64_t DestHi, ResidueFn ResidueOf) {
  int64_t SpanLength = MathHi - MathLo + 1;
  if (SpanLength > 0 && SpanLength <= Modulus) {
    int64_t CongruentLo = ResidueOf(MathLo);
    int64_t CongruentHi = ResidueOf(MathHi);
    if (CongruentHi >= CongruentLo &&
        CongruentHi - CongruentLo == MathHi - MathLo)
      return SignedWindow{CongruentLo, CongruentHi};
  }
  return SignedWindow{DestLo, DestHi};
}

} // namespace

std::optional<SignedWindow>
narrowingCongruenceWindow(const SignedWindow &Source, unsigned DestWidth) {
  if (DestWidth == 0 || DestWidth > 63)
    return std::nullopt;

  int64_t Modulus = int64_t(1) << DestWidth;
  int64_t DestLo = -(int64_t(1) << (DestWidth - 1));
  int64_t DestHi = (int64_t(1) << (DestWidth - 1)) - 1;

  // The source span's own length, in values — Source.Hi - Source.Lo +
  // 1. A span of length > Modulus provably wraps the reduction at
  // least once (more source values than the modulus has residues), so
  // its image cannot be a single contiguous run. A span that DOES fit
  // may still cross the signed range's own wrap point (where the
  // residue jumps from DestHi's own value back to DestLo's) —
  // reduceThroughCongruence's own span-length check catches that case
  // too (a wrapped image does not preserve the span length one to
  // one). Either way, the destination's own full type window is a
  // sound (if not tight) fallback: every congruent value that can ever
  // occur is, trivially, inside the destination type's own
  // representable range.
  return reduceThroughCongruence(
      Source.Lo, Source.Hi, Modulus, DestLo, DestHi,
      [DestWidth, Modulus](int64_t Value) {
        return congruentValue(Value, DestWidth, Modulus);
      });
}

std::optional<SignedWindow>
unsignedCongruenceWindow(const SignedWindow &Source, unsigned DestWidth) {
  if (DestWidth == 0 || DestWidth > 63)
    return std::nullopt;

  int64_t Modulus = int64_t(1) << DestWidth;
  int64_t DestLo = 0;
  int64_t DestHi = Modulus - 1;

  // Same reduction as narrowingCongruenceWindow, read back via
  // unsignedResidue (the plain residue, never flipped negative) —
  // [conv.integral]'s own rule for a signed-or-unsigned source
  // converted to an UNSIGNED destination.
  return reduceThroughCongruence(
      Source.Lo, Source.Hi, Modulus, DestLo, DestHi,
      [Modulus](int64_t Value) { return unsignedResidue(Value, Modulus); });
}

std::optional<SignedWindow> unsignedWrapWindow(const SignedWindow &A,
                                               const SignedWindow &B,
                                               unsigned Width,
                                               bool IsAddition) {
  if (Width == 0 || Width > 62)
    return std::nullopt;

  int64_t Modulus = int64_t(1) << Width;
  int64_t DestLo = 0;
  int64_t DestHi = Modulus - 1;

  // The mathematical (unbounded-precision) sum or difference window —
  // [basic.fundamental]'s own "unsigned arithmetic is performed modulo
  // 2^Width" rule composes with [expr.add]/[expr.mul]'s own +/-
  // definitions the same way arith.1's Arithmetic.cpp reads the
  // mathematical window BEFORE any destination-width reduction. A and
  // B are both bounded to [0, 2^Width-1] with Width <= 62, so this
  // int64 arithmetic cannot itself overflow (the widest possible
  // mathematical span is [-(2^62-1), 2*(2^62-1)], well inside int64's
  // own range).
  int64_t MathLo = IsAddition ? A.Lo + B.Lo : A.Lo - B.Hi;
  int64_t MathHi = IsAddition ? A.Hi + B.Hi : A.Hi - B.Lo;

  // Reduced through the same congruence-modulo-Modulus machinery
  // unsignedCongruenceWindow uses for a narrowing cast — a contiguous
  // image when the mathematical span fits in one period, else the
  // full unsigned type window.
  return reduceThroughCongruence(
      MathLo, MathHi, Modulus, DestLo, DestHi,
      [Modulus](int64_t Value) { return unsignedResidue(Value, Modulus); });
}

std::optional<SignedWindow> integralConversionWindow(clang::ASTContext &Context,
                                                     const SignedWindow &Source,
                                                     clang::QualType Dest) {
  clang::QualType Canonical = Dest.getCanonicalType();
  if (!Canonical->isIntegerType() || Canonical->isBooleanType())
    return std::nullopt;

  // A destination at least as wide as int64 and NOT narrower in either
  // direction than the source window already reaches: every int64 value
  // this representation can carry is representable there, so
  // [conv.integral]'s congruence is the identity and the window crosses
  // unchanged. Read before signedIntegerWindow, which declines these
  // widths outright (uint64_t's own top half does not fit an int64) —
  // declining a WIDENING conversion would lose a window the clause
  // determines exactly.
  unsigned DestWidth = Context.getIntWidth(Canonical);
  bool DestUnsigned = Canonical->isUnsignedIntegerType();
  if (DestWidth >= 64 && (!DestUnsigned || Source.Lo >= 0))
    return Source;

  // The destination's own representable range — the same reader every
  // sibling here uses, which already declines bool and any width this
  // int64 representation cannot hold exactly.
  std::optional<SignedWindow> Destination = signedIntegerWindow(Context, Dest);
  if (!Destination)
    return std::nullopt;

  // A source window already wholly inside the destination's range: each
  // source value is already the unique value of the destination type
  // congruent to itself modulo 2^N, so [conv.integral]'s congruence is
  // the identity and the window crosses unchanged, scatter included.
  if (Source.Lo >= Destination->Lo && Source.Hi <= Destination->Hi)
    return Source;

  if (DestWidth == 0 || DestWidth > 63)
    return std::nullopt;
  int64_t Modulus = int64_t(1) << DestWidth;

  auto residueOf = [&](int64_t Value) {
    return DestUnsigned ? unsignedResidue(Value, Modulus)
                        : congruentValue(Value, DestWidth, Modulus);
  };

  std::optional<SignedWindow> Reduced =
      DestUnsigned ? unsignedCongruenceWindow(Source, DestWidth)
                   : narrowingCongruenceWindow(Source, DestWidth);
  if (!Reduced)
    return std::nullopt;

  // A fully-known source scatter stays fully known through the
  // conversion: [conv.integral] maps each member to its own unique
  // congruent value, so the image is that value list, sorted and
  // deduplicated. This is what keeps `static_cast<uint8_t>(300)` the
  // exact set {44} rather than a hull.
  if (Source.Exact) {
    std::vector<int64_t> Mapped;
    for (int64_t Member : *Source.Exact)
      Mapped.push_back(residueOf(Member));
    std::sort(Mapped.begin(), Mapped.end());
    Mapped.erase(std::unique(Mapped.begin(), Mapped.end()), Mapped.end());
    if (!Mapped.empty()) {
      SignedWindow Image{Mapped.front(), Mapped.back(), std::move(Mapped)};
      return Image;
    }
  }

  // A single-valued source window with no recorded scatter is still a
  // fully-known construction — its image is the one congruent value, and
  // it owes that exact set the same way the scatter path above does.
  if (Source.Lo == Source.Hi) {
    int64_t Value = residueOf(Source.Lo);
    return SignedWindow{Value, Value, std::vector<int64_t>{Value}};
  }

  return Reduced;
}

} // namespace clang::tidy::refined
