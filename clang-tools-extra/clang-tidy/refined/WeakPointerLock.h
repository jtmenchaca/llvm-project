//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The weak-pointer-lock unit: the C++ twin of TypeScript's WeakMap
// surface (j-stdlib-surfaces.ts's weakMapGet row) — a weak reference
// read back through its own "still alive?" gate. NullDereference.h's
// own scope explicitly NAMES std::weak_ptr as a decline
// ("null-state-through-<construct>-not-derived") rather than reading
// it; this unit is that stated remainder's own read, for the one shape
// [util.smartptr.weak] (specifications/cpp/source/memory.tex line
// 5217) pins exactly: `weak_ptr<T>::lock()`'s own return.
//
// [util.smartptr.weak], `lock()`'s \returns clause (memory.tex line
// 5455-5461): "expired() ? shared_ptr<T>() : shared_ptr<T>(*this),
// executed atomically." A `shared_ptr<T>()` (the default constructor)
// is the EMPTY shared_ptr — null-equivalent, [util.smartptr.shared]'s
// own default-constructor postcondition (`get() == nullptr`). So
// `.lock()`'s own return is null exactly when the weak_ptr's referent
// has expired, and non-null (pointing at the referent) otherwise — the
// same two-way null/non-null gate a raw pointer's own provably-null/
// provably-non-null split is, but reached through a library call rather
// than a literal assignment.
//
// This unit reads exactly ONE shape: a local `std::weak_ptr<T>`
// obtained directly from a local `std::shared_ptr<T>` (`std::weak_ptr<T>
// w = shared;` or `std::weak_ptr<T> w(shared);`) with no intervening
// `.reset()`/reassignment on either, followed by `w.lock()` bound to a
// fresh `std::shared_ptr<T>` local. A dereference of THAT result
// dominated by an `if (locked)` (or `if (locked.get())`, or
// `if (locked != nullptr)`) guard is determined defined — the guard
// excludes the empty/null case per lock()'s own \returns clause,
// mirroring NullDereference.h's own guarded-raw-pointer shape. An
// unguarded dereference is undetermined naming
// weak-pointer-lock-result-unguarded. Every other weak_ptr shape (a
// weak_ptr obtained from `enable_shared_from_this`, a weak_ptr read as
// a function parameter, `.expired()` read as a standalone boolean) is
// outside this unit's own collection scope — not reported at all,
// mirroring NullDereference.h's own `this`-rooted/iterator carve-outs.
//
// DEREFERENCE NODE KIND (AST-VERIFIED, pnpm cpp:ast:dump,
// weak_pointer_lock_unguarded): `*locked`/`locked->m` on a
// std::shared_ptr is an OVERLOADED operator*()/operator->() call — a
// CXXOperatorCallExpr, never a plain clang::UnaryOperator/MemberExpr
// (those two nodes represent only a BUILT-IN dereference of a raw
// pointer; a class-typed receiver's `*`/`->` always routes through
// operator overload resolution). This unit's own collector reads all
// three node shapes (VisitUnaryOperator for a raw-pointer `*`,
// VisitMemberExpr for a raw-pointer `->`, VisitCXXOperatorCallExpr for
// the class-typed overloaded form) — an earlier revision had only the
// first two, so `*locked`/`locked->m` was never visited as a
// dereference site at all, independent of whether the local was
// correctly recognized as a lock()-result.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_WEAKPOINTERLOCK_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_WEAKPOINTERLOCK_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per dereference (unary `*` or
/// `->`) of a local bound to a `std::weak_ptr<T>::lock()` result this
/// unit recognizes, but ONLY when the dereference is not determined
/// defined. Loc is the dereferencing expression's own getBeginLoc().
/// Message is
/// "undetermined: weak-pointer-lock-result-unguarded (<name> may be
/// empty per [util.smartptr.weak]'s lock() postcondition; no dominating
/// if-guard excludes it)" for an unguarded dereference. A dereference
/// dominated by an `if (locked)`/`if (locked != nullptr)` guard is
/// determined defined: no diagnostic. A weak_ptr shape outside this
/// unit's own recognized construct (obtained other than directly from a
/// local shared_ptr, read as a parameter, `.expired()` alone) is not
/// collected as a site at all.
void checkWeakPointerLocks(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_WEAKPOINTERLOCK_H
