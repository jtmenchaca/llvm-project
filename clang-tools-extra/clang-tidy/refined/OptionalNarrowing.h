//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The optional-narrowing unit: surface.c's own "narrowing reads" row —
// the C++ restatement of surface.b/c's TypeScript twins
// propertyOptionalRoot/propertyOptionalDeep (b-body-expressions.ts): a
// value read through a possibly-absent slot, narrowed by a guard
// before the read. NullDereference.h's own scope is raw pointers only
// (its own header explicitly declines "a std::unique_ptr/
// std::shared_ptr/std::weak_ptr receiver," naming the construct rather
// than reading it); WeakPointerLock.h reads weak_ptr's own lock() gate.
// This unit is std::optional<T>'s own gate — the one smart/library
// wrapper NEITHER of those two units reads.
//
// [optional.observe] (specifications/cpp/source/utilities.tex line
// 4418-4489): operator*()/operator->() both carry a \hardexpects
// clause, "has_value() is true" — reading either when the optional is
// EMPTY violates that hard expectation (undefined behavior, the same
// "a fully-known construction is a decided fire, an unproven one is
// undetermined" split NullDereference.h's own header states for a raw
// pointer). has_value() ([optional.observe] line 4491-4504) and
// operator bool() (line 4476-4489) are both stated as "true if and
// only if *this contains a value" — the SAME two-way gate a raw
// pointer's null/non-null split is, reached through a named method
// instead of a literal comparison.
//
// SCOPE, mirroring NullDereference.h's own single-object, no-aliasing,
// straight-line-plus-one-guard cut exactly: ONE local
// std::optional<T>, declared with `= std::nullopt;` / default-
// constructed (provably EMPTY) or `= T{...}` / `std::make_optional`/
// direct value construction (provably NON-EMPTY, [optional.ctor]'s own
// value-constructor postcondition, has_value() true after
// construction) — a parameter, a call result, or any other
// initializer this unit does not read leaves the optional's own state
// UNKNOWN. An operator*()/operator->() read (CXXOperatorCallExpr,
// OO_Star/OO_Arrow) of an unknown-state optional is undetermined
// unless a dominating `if (opt)` / `if (opt.has_value())` guard
// (mirroring GuardedDivide.h's hasDominatingZeroGuard / NullDereference
// .h's own guard search) excludes the empty state on the path to the
// read — the guarded case is determined-fitting, recorded silently. A
// read of a PROVABLY-EMPTY optional is a decided fire (both premises —
// the optional's own state and the read's own shape — are fully
// known). Constructs beyond this scope (aliasing through a reference to
// the optional, a std::optional<T> data member accessed through `this`,
// an optional-returning function's own result read directly) are
// undetermined, each naming its own construct.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_OPTIONALNARROWING_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_OPTIONALNARROWING_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per operator*()/operator->()
/// read of a local std::optional<T> this unit recognizes, but ONLY
/// when the read is not determined defined. Loc is the read
/// expression's own getBeginLoc(). Message is one of:
///   - "optional-empty-dereference: <name> is provably empty at this
///     read" — a decided fire: the optional's straight-line-derived
///     state is provably-empty (default-constructed, or constructed
///     from std::nullopt) at this read.
///   - "undetermined: optional-state-not-derived (<name> may be empty;
///     no dominating guard excludes it)" — an unknown-state optional
///     read with no dominating `if (opt)`/`if (opt.has_value())` guard
///     on the path to the read.
///   - "undetermined: optional-state-through-<construct>-not-derived"
///     — a read shape outside this unit's no-aliasing, local-variable
///     scope (a data member accessed through `this`, a reference alias,
///     a function's optional-typed return read directly), naming the
///     construct that blocked it.
/// A provably-non-empty optional, or an unknown-state optional read
/// under a dominating non-empty-excluding guard, is determined defined:
/// no diagnostic. has_value()/operator bool() calls themselves are
/// never reported — they are the GUARD this unit reads, not a read of
/// the contained value.
void checkOptionalNarrowing(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_OPTIONALNARROWING_H
