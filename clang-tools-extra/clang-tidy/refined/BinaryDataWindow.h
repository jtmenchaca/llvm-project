//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The binary-data unit: the C++ twin of TypeScript's TypedArray surface
// (typed_array_models.go, p-typed-array.ts) and Python's bytes surface
// (bytes_models.rs, p-typed-array.py) — construction, element read/
// write, and length over a byte-alphabet container.
//
// [cstddef.syn] (specifications/cpp/source/support.tex line 63):
// `enum class byte : unsigned char {};` — std::byte is a SCOPED
// enumeration with a fixed underlying type of unsigned char, so its own
// admissible-value window is EXACTLY unsigned char's representable
// window, [0, 255] — the same fixed-underlying-type enum shape
// EnumWindow.h::enumUnderlyingWindow already reads for any `enum class
// E : T`. Unlike a general enum class, std::byte declares NO
// enumerators at all (an empty `{}` body) — every value in the
// underlying-type window is a valid std::byte value with no narrower
// closed-enumerator-set question the way EnumeratorSet.h's axis asks
// for a general enum; the fixed underlying-type window IS the whole
// story here.
//
// Scope: this unit reads a local `std::array<std::byte, N>` or
// `std::array<std::uint8_t, N>` (both fixed-size, both windowed
// [0, 255] — the uint8_t case rides ConstantArrayType exactly the way
// GuardedIndex.h's own local-fixed-size-array recognition already
// reads, restricted here to a byte-sized element type) constructed from
// a brace list of integer literals, or default-constructed (every
// element zero-initialized, [dcl.init.aggr]'s own rule for
// `std::array`'s own aggregate wrapper — see AggregateMemberShape.h's
// citation for the same clause). A guarded index read/write (the same
// `i >= 0 && i < size` guard shape GuardedIndex.h and
// StringIndexBounds.h both already read) determines the element window
// [0, 255]; an unguarded index is undetermined naming
// out-of-bounds-array-index, the SAME construct name GuardedIndex.h
// already uses (this unit reuses that name rather than inventing a
// byte-specific synonym, since the bounds axis is identical). `.size()`
// on a fixed-size std::array is a compile-time-constant N, read the
// same non-negative-and-exact way StringIndexBounds.cpp's
// literal_length/param_length rows read `std::string::size()` — always
// a singleton window [N, N], since std::array's own N is a template
// argument, not a runtime fact.
//
// std::span is named as a decline (binary-data-span-not-derived): its
// own extent may be dynamic (std::dynamic_extent), so a span's length
// is not always a compile-time constant the way std::array's N is —
// this unit's first pass reads the fixed-size std::array shape only.
//
// ELEMENT-READ DEPTH (AST-VERIFIED, pnpm cpp:ast:dump,
// binary_data_construction_from_literals): a local `std::array<std::byte,
// N> bytes{std::byte{1}, std::byte{2}, ...}`'s own InitListExpr is TWO
// levels deep — the outer list (typed 'std::array<...>', exactly ONE
// child) wraps std::array's own exposition-only raw-array member
// (typed 'std::byte[N]'), and THAT inner list holds the N actual
// per-element InitListExprs. Reading only the outer list's own
// getNumInits()/getInit() walks ONE pseudo-element (the whole inner
// array-list), not N real ones — this unit descends one further
// InitListExpr layer first when the outer list wraps exactly one inner
// InitListExpr, THEN reads each of ITS elements. Each element itself is
// `std::byte{N}` — a CXXFunctionalCastExpr wrapping a one-element
// InitListExpr wrapping an ImplicitCastExpr(IntegralCast) wrapping the
// IntegerLiteral — read by looping the CastExpr/CXXConstructExpr/
// single-element-InitListExpr peel to a FIXED POINT rather than a
// single if/else-if pass (which stopped one layer too early).
//
// SUBSCRIPT NODE KIND (AST-VERIFIED, pnpm cpp:ast:dump,
// binary_data_unguarded_index): "bytes[i]" on a std::array is an
// OVERLOADED operator[]() -- a CXXOperatorCallExpr(OO_Subscript), never
// a plain clang::ArraySubscriptExpr (that node represents only a
// BUILT-IN subscript on a raw pointer/array; a class-typed receiver's
// "[]" always routes through operator overload resolution instead, the
// same class-typed-receiver-never-uses-the-built-in-node shape
// WeakPointerLock.cpp's own operator*/operator-> fix already states).
// This unit's own bounds check (checkSubscript) now reads both node
// kinds -- VisitArraySubscriptExpr for a raw-array element,
// VisitCXXOperatorCallExpr(OO_Subscript) for std::array's own real
// shape -- an earlier revision had only the first, so a std::array
// subscript's own bounds question was never even visited, independent
// of whether the container was correctly tracked.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_BINARYDATAWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_BINARYDATAWINDOW_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per recognized `std::array<
/// std::byte, N>`/`std::array<std::uint8_t, N>` local's own
/// construction, once per `.size()` call on such a local, and once per
/// `arr[i]` index (read or write LHS) on such a local. Loc is the
/// construction/call/subscript expression's own getBeginLoc(). Emits
/// no diagnostic (the determined path, recorded into RefinedWindows.h's
/// sink) for: a brace-list construction whose every element is an
/// integer literal in [0, 255] (each element's own singleton window);
/// a `.size()` call (the singleton window [N, N], N read off the
/// array's own template argument); or an index whose window (narrowed
/// by an enclosing `i >= 0 && i < N`/`.size()` guard, the same
/// mechanism GuardedIndex.h reads) fits inside [0, N-1] (the element
/// window [0, 255], std::byte/uint8_t's own fixed underlying-type
/// range).
///
/// Message names the blocking construct:
///   - "undetermined: out-of-bounds-array-index" — reused verbatim from
///     GuardedIndex.h — when the index's window is not confirmed
///     inside [0, N-1].
///   - "undetermined: binary-data-element-value-not-derived" when a
///     brace-list element is not an integer literal.
///   - "undetermined: binary-data-span-not-derived" when the container
///     is std::span rather than std::array — a dynamic-extent
///     container this unit's first pass does not read.
void checkBinaryDataWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_BINARYDATAWINDOW_H
