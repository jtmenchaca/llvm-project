//
// The narrowing-congruence unit: arith.8's row, the derivation
// IntegralConversion.cpp's own doc comment names as not-yet-built —
// "the value is the unique value of the destination type that is
// congruent to the source integer modulo 2^N" ([conv.integral],
// specifications/cpp/source/expressions.tex line 1013-1018). Given a
// SOURCE window [SLo, SHi] (a fixed-width signed integer parameter's
// own type window, IntegralConversion.cpp's own narrowing-cast shape)
// and a destination width N strictly narrower than the source's own
// width, this file derives the destination's own congruent-value
// window.
//
// [conv.integral]'s congruence is a REDUCTION modulo 2^N, computed
// here over the UNSIGNED residue (every integer is congruent mod 2^N
// to a unique value in [0, 2^N-1]) and then re-read into the signed
// destination's own two's-complement range (bits.1's own
// representation rule: a residue >= 2^(N-1) is the negative value
// residue - 2^N). Two shapes are read exactly, matching this unit's
// own no-approximation floor:
//
//   - a source window that maps to a SINGLE CONTIGUOUS destination
//     window under the mod-2^N reduction (the whole source range spans
//     at most 2^N consecutive integers, so its image is contiguous):
//     derived directly, no kernel ask needed (the same "no seam
//     needed" posture WindowNarrowing.h's own SignedWindow arithmetic
//     already takes for a comparison-guard narrowing).
//
//   - a source window wider than 2^N (the reduction WRAPS one or more
//     times across the window, so the image is not a single interval
//     — e.g. int32_t's full range narrowed to int8_t hits every one of
//     int8_t's 256 values many times over): the destination's own full
//     type window IS still a sound (if not tight) enclosure — every
//     congruent value that can ever occur is, trivially, inside the
//     destination type's own representable range — so this shape is
//     ALSO derived, as the destination's own full window, rather than
//     left undetermined; the congruence rule still fully decides the
//     shape, it merely does not narrow it below the destination's own
//     type window in this case.
//
// Two siblings extend the same congruence-modulo-2^N idea to arith.2's
// unsigned-wraparound row and conv.2's usual-arithmetic-conversions
// rank ladder:
//
//   - unsignedCongruenceWindow: the SAME reduction, read back as an
//     UNSIGNED value (the residue itself, never flipped negative) —
//     what [conv.integral] states for a signed-or-unsigned SOURCE
//     converted to an unsigned destination (conv.2's rank-ladder
//     result type C = the unsigned type, when U's rank >= S's rank).
//
//   - unsignedWrapWindow: [expr.add]/[expr.mul] compose with
//     [basic.fundamental]'s own "unsigned integer arithmetic is
//     performed modulo 2^N" rule (arith.2's own row) — the
//     mathematical (unbounded-precision) sum or difference of two
//     already-unsigned windows, reduced through the SAME
//     congruence-modulo-2^N machinery narrowingCongruenceWindow uses
//     for a narrowing cast: a contiguous image when the mathematical
//     span fits in one period, else the full unsigned type window
//     (sound, not always tight — the same non-tight fallback
//     narrowingCongruenceWindow itself takes).
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_INTEGRALCONGRUENCE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_INTEGRALCONGRUENCE_H

#include "WindowNarrowing.h"
#include "clang/AST/Type.h"
#include <cstdint>

namespace clang {
class ASTContext;
} // namespace clang

namespace clang::tidy::refined {

/// The window a source window produces at an integer-to-integer
/// conversion whose destination type is Dest — [conv.integral]'s one
/// rule, read at a written cast rather than at a bare width:
/// "Otherwise, the result is the unique value of the destination type
/// that is congruent to the source integer modulo 2^N, where N is the
/// width of the destination type" (specifications/cpp/source/
/// expressions.tex lines 1013-1018, [conv.integral] p3). The SAME
/// sentence governs both signedness of destination — [basic.fundamental]
/// mandates two's-complement representation (basic.tex line 5485), so
/// there is no separate implementation-defined signed-narrowing case to
/// read; only the way the residue is read back into the destination's
/// own sort differs, which is exactly the split
/// narrowingCongruenceWindow / unsignedCongruenceWindow already make.
///
/// A source window already wholly inside the destination's own range
/// crosses UNCHANGED, scatter and all: the congruence is the identity
/// there, since each source value already IS the unique value of the
/// destination type congruent to itself modulo 2^N. Otherwise the
/// reduction runs, and a fully-known source scatter is reduced VALUE BY
/// VALUE (each member's own congruent value, sorted and deduplicated) so
/// a determinable construction keeps owing its exact set — `static_cast
/// <uint8_t>(300)` is exactly {44}, never a hull. Declines only when
/// Dest is not a fixed-width integer type this int64 representation
/// holds (bool, over-wide types), never for a value that merely fails to
/// fit.
std::optional<SignedWindow> integralConversionWindow(clang::ASTContext &Context,
                                                     const SignedWindow &Source,
                                                     clang::QualType Dest);

/// The destination window a source window [Source.Lo, Source.Hi]
/// produces when narrowed (via [conv.integral]'s congruence-modulo-2^N
/// rule) to a fixed-width SIGNED destination of DestWidth bits, where
/// DestWidth is strictly narrower than the source's own width.
/// Declines (returns std::nullopt) only when DestWidth is 0 or greater
/// than 63 (this file's own int64 ceiling, matching every sibling
/// unit's own width bound) — every other narrowing width is derived,
/// per this file's own doc comment (a contiguous image when the source
/// span fits inside 2^DestWidth, else the destination's own full type
/// window).
std::optional<SignedWindow>
narrowingCongruenceWindow(const SignedWindow &Source, unsigned DestWidth);

/// The UNSIGNED destination window a source window [Source.Lo,
/// Source.Hi] (signed or unsigned; only its own numeric endpoints
/// matter) produces under [conv.integral]'s congruence-modulo-2^N rule
/// when converted to an unsigned destination of DestWidth bits — the
/// same reduction narrowingCongruenceWindow performs, but read back as
/// the residue itself (an unsigned value is never flipped negative the
/// way a signed destination's residue is past its own half-modulus).
/// Declines only when DestWidth is 0 or greater than 63 (this file's
/// own int64 ceiling). A contiguous source span (<= 2^DestWidth,
/// non-wrapping) derives the tight image; a wider or wrapping span
/// derives the destination's own full [0, 2^DestWidth - 1] window, the
/// same non-tight-but-sound fallback narrowingCongruenceWindow itself
/// takes.
std::optional<SignedWindow>
unsignedCongruenceWindow(const SignedWindow &Source, unsigned DestWidth);

/// The wraparound-arithmetic result window for `A + B` or `A - B` over
/// two ALREADY-UNSIGNED windows A and B (both read as [0, 2^Width-1]
/// bounded, Width < 64), per [basic.fundamental]'s own unsigned-
/// arithmetic-is-modulo-2^Width rule (arith.2's row: unsigned
/// arithmetic never overflows to undefined behavior, only wraps).
/// IsAddition selects `+` (mathematical window [A.Lo+B.Lo, A.Hi+B.Hi])
/// or `-` (mathematical window [A.Lo-B.Hi, A.Hi-B.Lo]); either
/// mathematical window is then reduced through the SAME
/// congruence-modulo-2^Width machinery unsignedCongruenceWindow uses
/// for a narrowing cast — a contiguous image when the mathematical
/// span fits in one period, else the full [0, 2^Width - 1] window.
/// Declines only when Width is 0 or greater than 62 (one bit of
/// additional headroom below unsignedCongruenceWindow's own 63-bit
/// ceiling, since the mathematical sum/difference of two such windows
/// is computed in int64 before reduction and must not itself overflow
/// int64 — see IntegralCongruence.cpp's own comment for the exact
/// bound).
std::optional<SignedWindow> unsignedWrapWindow(const SignedWindow &A,
                                               const SignedWindow &B,
                                               unsigned Width,
                                               bool IsAddition);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_INTEGRALCONGRUENCE_H
