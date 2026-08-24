//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The compound-assignment-window unit: the C++ twin of TypeScript's
// `+=`/`-=`/`*=`/`/=` rows (i-more-expressions.ts's
// compoundArithmeticOnNumberSlot) and Python's walk_aug_assign
// (check.rs), read over a fixed-width signed integer local.
// WindowNarrowing.h::localVarWindowAtUse names this shape directly as
// one of its own declines ("A compound assignment (`b += 1`) ... —
// only plain `=` assignment is read") — a local touched by ANY
// CompoundAssignOperator makes that reader refuse the local outright,
// for every use site, not only the compound-assignment statement
// itself. This unit is the read that shape still lacks.
//
// Scope: a local VarDecl of fixed-width signed integer type, declared
// with an integer literal initializer, followed by zero or more
// straight-line (no if/loop/nested-function) CompoundAssignOperator
// statements on that same local with an integer-literal RHS, each
// opcode one of +=/-=/*= (BO_AddAssign/BO_SubAssign/BO_MulAssign —
// [expr.assign]'s compound-assignment table: `E1 op= E2` is equivalent
// to `E1 = E1 op E2` except E1 is evaluated once). Each step folds the
// running window through the SAME arithmetic the plain-operator axis
// already reads: `+=`/`-=` through derivedSumWindow's own LoA+LoB
// shape (SignedOverflow.cpp, negated for `-=`), `*=` through the four-
// corner product a general interval multiply needs. A step whose
// result would not fit inside the local's own declared type window is
// UB per the standard's own signed-arithmetic overflow rule
// (SignedOverflow.cpp's own citation) — reported as a fire at that
// statement, not folded further.
//
// A read of the local (a DeclRefExpr in a later statement, still
// straight-line, still before any if/loop) after N compound-assignment
// steps reports the accumulated window at that point via
// RefinedWindows.h's sink, the same recording SignedOverflow.cpp and
// GuardedIndex.cpp take on their own determined path — this unit's own
// determination is exactly this accumulation, not a general dataflow
// join.
//
// A LOOP and an IF are NOT treated the same when either contains a
// compound assignment on the local. A loop's own accumulation
// (`for`/`while`/`do` carrying a `+=` across iterations) is LoopWalk's
// own construct, not this unit's — this unit's own collection scope
// simply does not include a loop body at all, so it stops SILENTLY
// there (no Report call), the same "not a construct this unit has a
// name for" carve-out NullDereference.h's own `this`-rooted
// dereferences take. An IF containing a compound assignment DOES stop
// the fold with a named decline (compound-assignment-not-straight-line)
// — no other unit in this fork owns "did this conditional branch's
// compound assignment run," so that construct is a genuine remainder.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_COMPOUNDASSIGNMENTWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_COMPOUNDASSIGNMENTWINDOW_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per straight-line
/// CompoundAssignOperator (+=/-=/*=) on a fixed-width signed integer
/// local whose declaration initializer is an integer literal and whose
/// RHS is an integer literal. Loc is the compound-assignment
/// statement's own getBeginLoc(). Emits no diagnostic when the folded
/// result window fits inside the local's own declared type window (the
/// determined path: the accumulated window is recorded into
/// RefinedWindows.h's sink at that statement, the same
/// no-diagnostic-on-success shape SignedOverflow.cpp's addition takes).
/// Message names the blocking construct:
///   - "undetermined: signed-overflow-on-compound-assignment" when the
///     folded result window does not fit inside the local's declared
///     type window (the same UB the plain-operator axis refuses).
///   - "undetermined: compound-assignment-operand-not-literal" when
///     the RHS is not an integer literal (a parameter, a call, another
///     local) — this unit's floor is a literal RHS only, the same
///     narrowing GuardedDivide.cpp's own guard-literal reads take.
///   - "undetermined: compound-assignment-not-straight-line" when a
///     compound assignment on the local sits inside an IF — outside
///     this unit's straight-line-only scope.
/// A CompoundAssignOperator whose opcode is not +=/-=/*= (bitwise,
/// shift, %=, /=) is not read by this unit at all — skipped, not
/// declined. A compound assignment on the local sitting inside a LOOP
/// (for/while/do) is likewise not reported at all — LoopWalk's own
/// construct, outside this unit's collection scope entirely (see this
/// header's own file comment).
void checkCompoundAssignmentWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_COMPOUNDASSIGNMENTWINDOW_H
