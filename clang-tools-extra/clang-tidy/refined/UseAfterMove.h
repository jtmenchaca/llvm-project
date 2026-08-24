//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The use-after-move unit: the C++ adapter's second determination, per
// packages/cpp/findings/resource-and-layout-domains.md §5's ranking
// ("2. Lifetime/ownership ... First unit: a single-object,
// no-aliasing case"). Scope, exactly as the finding states it: ONE
// local variable, ONE function, NO pointers, NO fields, NO aliasing —
// `T x; T y = std::move(x); use(x);` determined as use-after-move.
//
// The design rides the kernel's existing oneOf/join grammar (§1a): a
// per-object state tag is a `oneOf` singleton over a three-value code
// {live=0, moved=1, freed=2}, and a deref/use site asks whether that
// singleton is disjoint from the forbidden {moved, freed} subset — the
// same kernel_scalar_disjoint ask GuardedDivide.cpp already uses for
// the division axis, applied to a lifetime tag instead of a divisor
// window. No new kernel form, no new transfer table beyond the two
// rows this unit reads (construction seeds live; std::move transfers
// the source to moved), mirroring the finding's transfer-table rows 1
// and 2 (§1c) and leaving every other row (destructor, reset, aliasing)
// out of scope for this unit.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_USEAFTERMOVE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_USEAFTERMOVE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per local variable this unit
/// recognizes as moved-from (`T y = std::move(x);` or
/// `y = std::move(x);`, `x` a local VarDecl with no pointer/reference
/// type) and then read again before any statement re-seeds it — a
/// deref, a member access, a copy, or a plain use of the name. Loc is
/// the moved-from re-read's own DeclRefExpr location, so the
/// diagnostic attributes to the use site rather than the move. Emits no diagnostic
/// when a recognized moved-from local is never read again, or when no
/// move of a locally-recognized shape is found at all. Message names
/// the blocking construct ("use-after-move") when the kernel confirms
/// the moved-from tag is not disjoint from the live state, or a
/// kernel-seam failure reason when Seam is null/not live/does not
/// answer for a recognized move+use pair.
void checkUseAfterMove(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_USEAFTERMOVE_H
