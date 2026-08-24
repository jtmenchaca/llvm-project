//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The iterator-invalidation unit: a single-object, no-aliasing
// determination over a std::vector local, mirroring UseAfterMove.cpp's
// own scope cut (ONE container, ONE function, no fields, no aliasing)
// applied to the iterator-validity axis instead of the move axis.
// std::vector ONLY this unit — every other container is an escape
// named by its own construct, not a read.
//
// specifications/cpp/source/containers.tex:
//
// [sequence.reqmts] (`\rSec2` at line 1318), the general `a.clear()`
// table row (line ~1744): "Destroys all elements in a. Invalidates all
// references, pointers, and iterators referring to the elements of a
// and may invalidate the past-the-end iterator." Unconditional —
// clear() invalidates every iterator into the vector with no
// reallocation-dependent carve-out.
//
// [vector.modifiers] (`\rSec3` at line 10371), erase(): "Invalidates
// iterators and references at or after the point of the erase."
// Unconditional — no reallocation language at all, so an iterator at or
// after the erased position is invalidated outright.
//
// [vector.capacity] (`\rSec3` at line 10178), resize(): "If sz <
// size(), erases the last size() - sz elements from the sequence."
// resize() that SHRINKS composes with erase()'s own unconditional rule
// (the shrunk tail is erased); resize() that GROWS follows the
// insert/reallocation rule below, since growth beyond capacity is a
// reallocation exactly like push_back's.
//
// [vector.modifiers], insert()/push_back()/emplace_back() (`\remarks`,
// right after the itemdecl block): "Causes reallocation if the new
// size is greater than the old capacity. Reallocation invalidates all
// the references, pointers, and iterators referring to the elements in
// the sequence, as well as the past-the-end iterator. If no
// reallocation happens, then references, pointers, and iterators
// before the insertion point remain valid but those at or after the
// insertion point, including the past-the-end iterator, are
// invalidated." This is a CONDITIONAL rule — whether reallocation
// happens is a runtime fact (old capacity vs. new size) this unit does
// not derive from the AST alone (capacity is not statically knowable
// for a general std::vector). Per the project rule that an unguarded
// fire sentence must be conditional-truthful, an iterator use after a
// push_back/emplace_back/insert this unit cannot exclude reallocation
// for is reported as an undetermined "reallocation-not-excluded" row,
// not a decided fire, EXCEPT when the iterator's own position is
// provably at-or-before the insertion/erase point in a shape this unit
// already reads unconditionally (the erase/clear/resize-shrink rows
// above).
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_ITERATORINVALIDATION_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_ITERATORINVALIDATION_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called for every iterator-invalidation fire
/// or escape this unit recognizes inside Function's own top-level
/// statement list (the same non-general-dominance scope
/// UseAfterMove.cpp's findMoveThenUses walks): an iterator obtained
/// from a local std::vector's `v.begin()`/`v.end()` (or a range-for's
/// implicit iteration over `v`) is tracked live/invalidated across a
/// subsequent `v.push_back`/`emplace_back`/`insert`/`erase`/`resize`/
/// `clear` call, and a later deref/increment/comparison-feeding-a-deref
/// of that iterator is checked against the mutator's own invalidation
/// rule.
///
/// Loc is the offending use's own SourceLocation. Message is one of:
///   - "iterator-invalidated: the iterator into <name> was invalidated
///     by the <mutator> above" — a decided fire: the iterator's use
///     follows a `erase`/`clear`/`resize`-shrink on the same vector (or
///     a range-for whose body mutates the same vector it iterates,
///     the unconditional-adjacent range-for case), or a
///     `push_back`/`emplace_back`/`insert`/`resize`-grow this unit CAN
///     exclude-no-reallocation for and the iterator sits at-or-after
///     the insertion point.
///   - "undetermined: reallocation-not-excluded" — the iterator's use
///     follows a `push_back`/`emplace_back`/`insert`/`resize`-grow this
///     unit cannot exclude reallocation for (capacity is not statically
///     known), so [vector.modifiers]'s conditional invalidation rule
///     cannot be discharged either way.
///   - "undetermined: iterator-invalidation-through-<construct>-not-
///     derived" — the container is not a std::vector
///     ("non-vector-container"), or the iterator is passed as a call
///     argument before this unit's local tracking can follow it
///     ("call-argument"); <construct> names the refusing shape.
///
/// Emits no diagnostic for: an iterator obtained and used with no
/// intervening mutating call on the same vector; a mutation of a
/// DIFFERENT vector than the one the iterator was obtained from; an
/// iterator-arithmetic form beyond `++`/deref/comparison (e.g. `it +
/// 5`), which this unit does not read at all rather than naming as a
/// refusal; or a mutate/use pair this unit does not recognize the
/// shape of (unrecognized mutating calls are simply not tracked as
/// mutators, leaving the iterator's state unchanged).
void checkIteratorInvalidation(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_ITERATORINVALIDATION_H
