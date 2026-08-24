//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The iterator-invalidation unit: a single-object, no-aliasing
// determination over a local container, mirroring UseAfterMove.cpp's
// own scope cut (ONE container, ONE function, no fields, no aliasing)
// applied to the iterator-validity axis instead of the move axis.
//
// specifications/cpp/source/containers.tex:
//
// std::vector — [sequence.reqmts] (`\rSec2` at line 1318), the general
// `a.clear()` table row (line ~1744): "Destroys all elements in a.
// Invalidates all references, pointers, and iterators referring to the
// elements of a and may invalidate the past-the-end iterator."
// Unconditional — clear() invalidates every iterator into the vector
// with no reallocation-dependent carve-out.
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
// NODE-BASED CONTAINERS (std::map, std::multimap, std::set,
// std::multiset, std::unordered_map, std::unordered_multimap,
// std::unordered_set, std::unordered_multiset, std::list,
// std::forward_list) — [container.requirements.general]
// (`\rSec1`, "Container data races" paragraph is a different rule;
// the invalidation rule itself is [associative.reqmts]'s and
// [unord.req]'s own general table plus [list.modifiers]):
// insertion into an associative or unordered container "does not
// invalidate iterators" to existing elements (only iterators to the
// erased element(s) are invalidated by erase, and unordered's own
// rehash-triggering insert — a load-factor-exceeding insert — DOES
// invalidate every iterator, [unord.req]'s own rehash clause). A
// std::list's own [list.modifiers] states insert/erase "does not
// affect the validity of iterators and references" except to the
// erased element itself. This unit therefore reads a node-based
// container's own insert as NON-invalidating (preserving every live
// iterator except when the mutator is std::unordered_*'s insert,
// which this unit cannot exclude a rehash for and so reads as
// reallocation-conditional, the identical "cannot exclude" posture
// std::vector's own push_back/insert already takes) and its own erase
// as invalidating ONLY the iterator that WAS the erased element — a
// distinction this unit's single-iterator-per-declaration tracking
// cannot separate from "some other iterator into the same container,"
// so an erase on a node-based container is read as the SAME
// reallocation-not-excluded-shaped undetermined a vector's own
// conditional mutators take, rather than either the unconditional-fire
// vector erase reads or a silent pass-through. clear() still
// invalidates unconditionally for every container shape here
// ([container.requirements.general]'s general clear() row is not
// vector-specific).
//
// std::deque and std::string are named by their own construct
// ("iterator-invalidation-through-deque-not-derived" /
// "...-through-string-not-derived") rather than folded into either
// rule above: [deque.modifiers] invalidates ALL iterators/references
// for an insert/erase anywhere but the front or back (and even a
// front/back insert/erase invalidates every REFERENCE while sometimes
// preserving iterators — a shape neither the vector rule nor the
// node-based rule states correctly), and std::string's own
// [string.require] ties invalidation to reallocation exactly like
// vector's does but over a distinct capacity/SSO model this unit does
// not read. Both remain genuine refusals, not a read this unit
// attempts yet.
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
/// from a local container's `c.begin()`/`c.end()` (or a range-for's
/// implicit iteration over `c`) is tracked live/invalidated across a
/// subsequent mutating call, and a later deref/increment/comparison-
/// feeding-a-deref of that iterator is checked against the mutator's
/// own invalidation rule for THAT container's own family (vector,
/// node-based, or the deque/string refusals — see this header's file
/// comment).
///
/// A container declaration with NO iterator ever obtained from it
/// contributes no diagnostic on its own — this unit reports only at an
/// iterator's own USE site, never merely at the container's
/// declaration, so a map/set/list local that is only ever indexed
/// (`m["k"] = 1`), never iterated, is silent.
///
/// Loc is the offending use's own SourceLocation. Message is one of:
///   - "iterator-invalidated: the iterator into <name> was invalidated
///     by the <mutator> above" — a decided fire: the iterator's use
///     follows a `erase`/`clear`/`resize`-shrink on the same vector (or
///     a range-for whose body mutates the same container it iterates,
///     the unconditional-adjacent range-for case), or a
///     `push_back`/`emplace_back`/`insert`/`resize`-grow this unit CAN
///     exclude-no-reallocation for and the iterator sits at-or-after
///     the insertion point.
///   - "undetermined: reallocation-not-excluded" — the iterator's use
///     follows a vector `push_back`/`emplace_back`/`insert`/`resize`-
///     grow, or a node-based container's own `insert`/`erase`, this
///     unit cannot exclude invalidating (capacity is not statically
///     known for a vector's growth; a node-based erase may be erasing
///     the SAME iterator this unit is tracking, and an unordered
///     container's insert may trigger a rehash), so the family's own
///     conditional invalidation rule cannot be discharged either way.
///   - "undetermined: iterator-invalidation-through-<construct>-not-
///     derived" — the container is std::deque or std::string (each
///     named by its own construct — "deque"/"string" — per this
///     header's file comment), or the iterator is passed as a call
///     argument before this unit's local tracking can follow it
///     ("call-argument").
///
/// Emits no diagnostic for: an iterator obtained and used with no
/// intervening mutating call on the same container; a mutation of a
/// DIFFERENT container than the one the iterator was obtained from; a
/// node-based container's own insert (preserves every existing
/// iterator per [associative.reqmts]/[unord.req]/[list.modifiers] —
/// see this header's file comment), unless the container is
/// std::unordered_* (rehash-conditional, reads as
/// reallocation-not-excluded); an iterator-arithmetic form beyond
/// `++`/deref/comparison (e.g. `it + 5`), which this unit does not read
/// at all rather than naming as a refusal; or a mutate/use pair this
/// unit does not recognize the shape of (unrecognized mutating calls
/// are simply not tracked as mutators, leaving the iterator's state
/// unchanged).
void checkIteratorInvalidation(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_ITERATORINVALIDATION_H
