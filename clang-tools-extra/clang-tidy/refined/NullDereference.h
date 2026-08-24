//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The null-dereference unit: the GuardedDivide.cpp mirror with a null
// premise instead of a zero-divisor premise. Per-function,
// single-object no-aliasing scope: a pointer local's null-state is
// derived the way WindowNarrowing.h's localVarWindowAtUse derives a
// window — straight-line declaration/reassignment inside the
// function's own top-level CompoundStmt, no loops, no aliasing.
//
// `T* p = nullptr;` (or `= 0;`, or `= NULL;`) derives provably-null.
// `T* p = &x;` or `T* p = new T(...);` derives provably-non-null. A
// bare pointer parameter, or a local initialized from a call result or
// any other expression this does not read, derives unknown-null-state.
//
// A dereference (unary `*`, `->`, or an array subscript on the
// pointer) of a provably-null pointer is a decided fire: the
// dereferenced expression does not point to an object or function, so
// [expr.unary.op]'s indirection clause names the behavior undefined
// outright ([expr.unary.dereference] in specifications/cpp/source/
// expressions.tex) — a fully-known construction, so this reports a
// determined defect through the same Report() path an undetermined
// row uses, never a deferred answer.
//
// A dereference of an unknown-null-state pointer is a decided fire
// unless a dominating guard excludes null on the path to the use — a
// bare `if (p)`/`if (p != nullptr)`, either as the whole condition or
// as one conjunct of an `&&` chain (mirroring WindowNarrowing.h's own
// `&&`-conjunct recursion), or an early exit `if (!p) return ...;`
// (mirroring WindowNarrowing.h's guardedParamWindowAtUse early-return
// reading) dominating the use. Unlike an integer window's "no window
// admits the guard, so the answer is open" shape, C++ draws no
// three-way line here: [expr.unary.op] names the behavior undefined
// the moment nullness is not PROVEN excluded, so an unproven-safe
// dereference is itself the fully-known fact this unit reports as a
// decided fire, never a deferred answer — the same posture the
// provably-null case already took, now extended to the unproven case
// too. `if (p == nullptr) { ...use... }` is the mirror shape: the
// THEN-branch's own condition proves p IS null there, a decided fire
// with its own branch-scoped wording. Constructs beyond this scope
// (aliasing through a second pointer/reference, pointer-to-member,
// pointer arithmetic outside a literal in-bounds offset off a local
// fixed-size-array parameter, a std::unique_ptr/std::shared_ptr/
// std::weak_ptr receiver) are undetermined, each naming its own
// construct rather than being folded into the plain guard-derivation
// case.
//
// Three shapes are outside this unit's COLLECTION scope entirely — no
// site is recorded and no diagnostic (fire, undetermined, or named
// decline) is owed: a dereference/subscript rooted at `this` (a data
// member of the current object, explicit `this->field` or an
// unqualified `field` desugaring to the same thing) is the single
// object's own storage, not a second aliased object, so it is not the
// null-state construct at all; an overloaded operator*()/
// operator->() receiver whose class is NOT one of the three named
// smart-pointer templates (a std::vector<T>::iterator, e.g.) is
// another unit's own surface (IteratorInvalidation.cpp), not a
// null-state question this unit has a construct name for; and a
// std::shared_ptr local whose OWN declaration initializer is a
// `.lock()` call on a std::weak_ptr (isWeakPointerLockResult,
// NullDereference.cpp) is WeakPointerLock.cpp's own construct — that
// unit's file header states this shape explicitly as the one it reads,
// and WITHOUT this exclusion a `.lock()` result's dereference was
// reported TWICE (this unit's own generic
// null-state-through-smart-pointer-not-derived alongside
// WeakPointerLock.cpp's more specific weak-pointer-lock-result-
// unguarded / determined fit) — an ownership clash between two units
// naming the same site, not two independent findings.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_NULLDEREFERENCE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_NULLDEREFERENCE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per dereference (unary `*`,
/// `->`, or array subscript) of a raw-pointer local or parameter this
/// unit recognizes, but ONLY when the dereference is not determined
/// defined. Loc is the dereferencing expression's own getBeginLoc().
/// Message is one of:
///   - "null-dereference: <name> is nullptr in this branch;
///     dereferencing it is undefined behavior" — a decided fire inside
///     the THEN-branch of a dominating `if (<name> == nullptr)` (or
///     `if (nullptr == <name>)`) guard.
///   - "null-dereference: <name> may be nullptr; dereferencing it is
///     undefined behavior" — a decided fire: the pointer's derived
///     state is not proven non-null at this use (declaration-derived
///     Unknown, or a provably-null state reached with no branch-scoped
///     wording above applying) and no dominating null-excluding guard
///     covers it. [expr.unary.op] names dereferencing anything not
///     proven non-null undefined outright, so an unproven-safe
///     dereference is itself the fully-known fact, not a deferred
///     answer.
///   - "undetermined: null-state-through-<construct>-not-derived" —
///     a dereference shape outside this unit's no-aliasing,
///     raw-pointer-local scope (aliasing, pointer-to-member, pointer
///     arithmetic, a std::unique_ptr/std::shared_ptr/std::weak_ptr
///     receiver), naming the construct that blocked it.
/// A provably-non-null pointer, or an unknown-null-state pointer
/// dereferenced under a dominating null-excluding guard (a bare `if
/// (p)`/`if (p != nullptr)`, one conjunct of an enclosing `&&` chain,
/// or an early exit `if (!p) return ...;` before the use), is
/// determined defined: no diagnostic on that dereference. A
/// dereference rooted at `this` (the current object's own field), an
/// overloaded operator*()/operator->() receiver that is not one of the
/// three named smart-pointer templates (an iterator, e.g.), or a
/// std::shared_ptr local declared from a std::weak_ptr's `.lock()`
/// call (WeakPointerLock.cpp's own construct), is not collected as a
/// site at all: Report is never called for it, by this unit or any
/// other reason — that construct belongs to a different unit or to no
/// unit yet, not to a null-state verdict.
void checkNullDereferences(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_NULLDEREFERENCE_H
