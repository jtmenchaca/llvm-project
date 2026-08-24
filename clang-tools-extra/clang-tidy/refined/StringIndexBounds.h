//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The string-index-bounds unit: the out-of-bounds-string-index analogue of
// GuardedIndex.cpp's out-of-bounds-array-index axis, per
// i-strings.cpp's unguarded_string_index/indexed_char rows, EXTENDED to
// the element-reading axis cpp-pins.md str.1 rules once the bounds
// question is settled — "is the index in range" and "what value/sort
// does the indexed element carry" are independent questions, but this
// unit now answers both wherever they are decidable.
//
// A std::string's valid indexable window is [0, size()) at each read
// site. A literal-initialized local's size() is a compile-time constant
// (the StringLiteral's own length), read exactly the same way
// GuardedIndex.cpp reads a ConstantArrayType's size. A parameter's
// size() is not a compile-time constant, so the only way its window
// narrows to a subset of [0, size()) is a guard that itself compares the
// index against that SAME string's own .size() call (optionally through
// a signed-integer cast) — indexed_char's `i >= 0 && i < (int32_t)
// s.size()` guard is exactly this shape. Recognizing that guard as
// bounding the index inside [0, size()) needs no numeric size() value at
// all, because the bound IS the string's own length by construction.
//
// An index with no enclosing guard of either shape seeds its full
// fixed-width signed window with nothing narrowing it toward
// non-negative — that window can never be a subset of a [0, size())
// window, so the unguarded shape is undetermined naming
// out-of-bounds-string-index, mirroring GuardedIndex's
// out-of-bounds-array-index shape exactly.
//
// Once the bounds proof succeeds, str.1's element ruling decides what
// the access itself determines: a ParmVarDecl-indexed, guard-proven
// access (indexed_char) has a known POSITION but unknown CONTENTS, so
// the element's WINDOW is recorded — [-128,127]/[0,255] for `char`,
// read off ASTContext::getLangOpts().CharIsSigned (the per-target
// premise [basic.fundamental] leaves open), or the pinned [0,255] for
// `char8_t` (its underlying type has no implementation latitude). A
// literal index into a literal-initialized receiver (u8_literal_length)
// has both POSITION and CONTENTS known, so the element's EXACT VALUE is
// recorded instead, read via StringLiteral::getCodeUnit at the constant
// index — the same StringLiteral accessor the bounds axis's own
// literal-length read already uses.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGINDEXBOUNDS_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGINDEXBOUNDS_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per std::string element access
/// this unit determines is OUT OF BOUNDS — two independent shapes, both
/// fully decided, never left open:
///
///  - a ParmVarDecl INDEX whose window is not provably a subset of the
///    string's own valid [0, size()) window (provable either by exact
///    containment against a literal-initialized local's known length,
///    mirroring GuardedIndex.cpp's array case, or by a guard proving
///    the index non-negative and less than the SAME string's own
///    .size() call): Message is "out-of-bounds-string-index" prefixed
///    "undetermined:" — the index's OWN value is never known here, only
///    its window, so containment is the most this shape can decide.
///  - a compile-time INTEGER LITERAL index into a receiver itself
///    initialized from a string/u8string LITERAL, where the exact index
///    is provably >= the literal's exact length (or negative): Message
///    is "out-of-bounds-string-index:" naming the exact index and the
///    exact length — both are compile-time constants, so this is a
///    DECIDED DEFECT, not an open question, and carries no
///    "undetermined:" prefix.
///
/// Loc is the access expression's own getBeginLoc() (or, for the first
/// shape's window-narrowing case, unused — see the .cpp for which Loc
/// each path uses).
///
/// Emits no diagnostic on any of the three DETERMINED-IN-BOUNDS paths;
/// each instead calls recordRefinedWindow (RefinedWindows.h) with the
/// element's window or exact value, per str.1's element ruling: a
/// char/char8_t window for a guard-proven ParmVarDecl index of unknown
/// contents, or the exact code-unit value for an in-range literal index
/// into a literal receiver.
void checkStringIndexBounds(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGINDEXBOUNDS_H
