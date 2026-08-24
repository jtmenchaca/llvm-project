//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The int-to-bool sort-crossing unit: b-guards.cpp's
// narrowed_but_wrong_target_sort row. A `bool`-typed local declared with
// an initializer that reads straight off a fixed-width signed integer
// ParmVarDecl (no comparison, no relational operator — the source
// expression itself is int-sorted) is a sort crossing: the walk's
// designed numeric-to-bool reading treats an int32_t-sorted value, even
// one narrowed to [0, 1] by an enclosing guard, as NOT a subset of the
// boolean sort's own two-element {true, false} set, because no
// int-to-bool refinement fold is named anywhere in PLAN.md's surface
// section. The narrowing itself (what window the source carries at this
// site) is irrelevant to the verdict — the fire is a SORT law, not a
// range law, so this unit reads no enclosing `if` guards at all.
//
// The opposite direction — a bool source cast to a fixed-width integer
// destination — is IntegralConversion.cpp's BoolCast arm, a derived fit
// (conv.1's named bool-source special case, the {0, 1} window). That
// unit and this one are deliberately disjoint: IntegralConversion.cpp
// only visits CXXStaticCastExpr nodes and only when the SOURCE is bool;
// this unit only visits VarDecl declarations whose OWN type is bool and
// only when the initializer's source is int-sorted. Neither unit's
// recognition overlaps the other's.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_BOOLSORTCROSSING_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_BOOLSORTCROSSING_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per recognized bool-typed VarDecl
/// whose initializer reads straight off a fixed-width signed integer
/// ParmVarDecl (a DeclRefExpr, peeled of casts/parens, naming a
/// ParmVarDecl of a type signedIntegerWindow accepts) — the sort
/// crossing this unit fires regardless of any enclosing guard's
/// narrowing, since the target sort itself (bool) is never a subset of
/// the source sort (a fixed-width signed integer), narrowed or not. Loc
/// is the VarDecl's own getBeginLoc(). Message names the blocking
/// construct: "bool-sort-crossing-assignment" (an int-sorted value
/// assigned into a bool-sorted local with no named int-to-bool
/// refinement fold), mirroring LockDiscipline.cpp's plain-sentence
/// fire-message shape (no "undetermined:" prefix — that prefix is
/// reserved for rows this unit has not yet decided, and this row is
/// fully decided by the sort law alone).
///
/// Emits no diagnostic for a bool-typed VarDecl whose initializer is
/// anything else — in particular, an explicit comparison or relational
/// expression (`x > 0`) produces a genuine bool-typed expression, not
/// an int-sorted one, so it is never collected here at all.
void checkBoolSortCrossings(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_BOOLSORTCROSSING_H
