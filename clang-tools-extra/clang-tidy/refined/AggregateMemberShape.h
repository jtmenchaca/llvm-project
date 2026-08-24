//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The aggregate-member-shape unit: the C++ twin of TypeScript's
// object_literal.go ("each key wears what its value means") and
// Python's dict_literal_value (collection_models.rs), applied to a
// local aggregate/struct's brace-init-list per [dcl.init.aggr]
// (specifications/cpp/source/declarations.tex line 5547): "When an
// aggregate is initialized by an initializer list ... the elements of
// the initializer list are taken as initializers for the elements of
// the aggregate."
//
// Recognition: a local VarDecl of aggregate (no user constructors, no
// private/protected direct members — [dcl.init.aggr]'s own three-bullet
// definition) class type DECLARED IN THIS TRANSLATION UNIT (never a
// system header — SourceManager::isInSystemHeader on the
// CXXRecordDecl's own location excludes it at collection time, the same
// "not this unit's construct" posture NullDereference.cpp's `this`-
// rooted carve-out takes). `std::array<std::byte, N>` IS structurally
// an aggregate per CXXRecordDecl::isAggregate() (libc++'s own
// implementation has no user constructor and one public
// implementation member), but reading into that member is
// BinaryDataWindow.cpp's own construct, not this unit's — without the
// system-header exclusion this unit would descend into std::array's
// own library-internal `__elems_` member and report it as an
// unreadable call result, a false decline on a type this unit was
// never meant to own. Initialized by an InitListExpr, either
// POSITIONAL (`Point p{1, 2};`, elements taken in declaration order —
// [dcl.init.aggr]'s "elements ... in declaration order" bullet) or
// DESIGNATED (`Point p{.x = 1, .y = 2};`, declarations.tex line
// 5624-5636: "If the initializer list is a brace-enclosed
// designated-initializer-list ... the lookup set for the identifier ...
// shall comprise a declaration set consisting of a single non-static
// data member"). Each member position is read INDEPENDENTLY, and a
// non-literal member is a VALUE TO READ, not a refusal on its own — the
// same "each key wears what its value means" shape object_literal.go
// states, applied to every shape this unit can read a value through:
//   - an integer literal: a singleton window (RefinedWindows.h's sink).
//   - a StringLiteral: its own compile-time-known length, recorded with
//     Sort "std::string" — a string is a value, not a refusal.
//   - a DeclRefExpr naming a ParmVarDecl: the parameter's own declared-
//     type window (signedIntegerWindow, WindowNarrowing.h) — the same
//     operand reading SignedOverflow.cpp's own operandWindow performs.
//   - a DeclRefExpr naming a local VarDecl: that local's own
//     straight-line window at this use site (localVarWindowAtUse,
//     WindowNarrowing.h) — the SAME reader every other unit in this
//     fork already calls for a local operand.
//   - a nested InitListExpr (a nested aggregate member): recurses
//     through this unit's own member-by-member read one level deeper.
// Only a call result (a CallExpr/CXXMemberCallExpr initializer, or a
// declaration reference neither reader above can resolve) is the
// genuine refusal — this unit does not attempt interprocedural
// reasoning to read a call's own return value.
//
// A member with no explicit initializer in the list (a positional list
// shorter than the member count, or a designated list omitting a
// member) is COPY-INITIALIZED from an empty initializer list per
// [dcl.init.aggr]'s own "if the initializer list has no corresponding
// initializer clause for a given element" rule. AST-VERIFIED (pnpm
// cpp:ast:dump) that a member WITH its own default member initializer
// (`int32_t height = 10;`) fills this position with a
// CXXDefaultInitExpr node ([class.base.init]p8/[dcl.init.aggr]p7's own
// "implicitly used ... in aggregate initialization" wording) — read
// through to its own getExpr() and dispatched through the SAME member
// reader as any other value, not a special literal-only case. A member
// with NO default member initializer at all fills this position with a
// plain ImplicitValueInitExpr — VALUE-INITIALIZED per [dcl.init.aggr],
// which for a scalar with no user-provided default reduces to
// ZERO-INITIALIZATION ([dcl.init.general]p8/p6). A fixed-width signed
// integer member reached this way records the determined singleton
// window {0, 0} (the exact zero-initialized value), the same
// determined path recordRefinedWindow already takes for an explicit
// literal — this generalizes the C7.create precedent (a `bool empty =
// true;` default member initializer serving an omitted position, read
// through CXXDefaultInitExpr above) past "the field HAS a default
// initializer" to "the field has none, and zero-initialization still
// determines its value." A member whose type this unit cannot read a
// window through this way (a non-integer scalar, a class type with no
// default member initializer of its own) is still named a decline
// (aggregate-member-default-not-derived) — the floor this unit has not
// yet folded [dcl.init.general]'s zero-initialization rule for every
// remaining scalar sort (pointers, floating-point).
//
// A member whose OWN declared type is an rfl:: template
// (Validator/Literal/Pattern/Size — reflect-cpp's own declared-
// refinement surface), OR a std::optional<T> WRAPPING one (one layer
// only, o-declare.cpp's own declare.6 row: `std::optional<rfl::
// Validator<int32_t, rfl::Minimum<0>>> years;` — DeclaredRefinement.cpp
// reads straight through the optional wrapper, so a member of this
// shape is STILL that unit's own construct, not this one's), is
// skipped ENTIRELY, no Report call at all — DeclaredRefinement.cpp
// already owns that position (its own checkDeclaredRefinements reads a
// Validator-typed field's declared constraints directly, optional
// wrapper or not), so this unit's ordinary member walk never
// double-reports a construct DeclaredJudgment already judges.
//
// A later `agg.member` read of a member this unit recorded reads back
// the recorded window through GuardedIndex.h/StringIndexBounds.cpp's
// own house shape: no dedicated reader exists for THIS unit's own
// records yet (RefinedWindows.h's sink is a write-only fact store for
// Hover, per its own file header — nothing in this fork reads it back
// for a second determination), so a member read is not itself
// re-verified by this unit; recording the member's own window at the
// declaration site is this unit's whole determination, mirroring
// SignedOverflow.cpp/GuardedIndex.cpp's determined-path recording.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_AGGREGATEMEMBERSHAPE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_AGGREGATEMEMBERSHAPE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per local aggregate VarDecl
/// initialized by an InitListExpr (positional or designated), and once
/// per member position within that list this unit cannot read. Loc is
/// the member initializer's own getBeginLoc() (the InitListExpr's own
/// getBeginLoc() for a member with no corresponding initializer
/// clause). Emits no diagnostic for a member position this unit CAN
/// read — an integer literal, a StringLiteral, a DeclRefExpr naming a
/// ParmVarDecl or a local VarDecl this unit's readers resolve, a
/// nested aggregate's own recursively-read members, or an omitted
/// fixed-width signed integer member with NO default member
/// initializer of its own (zero-initialized to the determined
/// singleton window {0, 0} per [dcl.init.general] — see this header's
/// own file comment) (the determined path: the member's own
/// window/length is recorded into RefinedWindows.h's sink via
/// recordRefinedWindow, the same silent-on-success shape
/// SignedOverflow.cpp's addition and GuardedIndex.cpp's subscript both
/// take). Message names the blocking construct for a member position
/// this unit genuinely cannot read:
///   - "undetermined: aggregate-member-call-result-not-derived" — the
///     initializer is a call result (CallExpr/CXXMemberCallExpr) or an
///     otherwise-unrecognized expression shape — the one shape this
///     unit does not attempt interprocedural reasoning to read.
///   - "undetermined: aggregate-member-value-not-derived" — the
///     initializer is a DeclRefExpr naming a declaration neither
///     signedIntegerWindow nor localVarWindowAtUse can resolve (an
///     unrecognized declaration kind, or one of localVarWindowAtUse's
///     own named declines — see its doc comment).
///   - "undetermined: aggregate-member-default-not-derived" — the
///     member has no corresponding initializer clause AND no default
///     member initializer of its own, AND the member's own type is not
///     a fixed-width signed integer this unit's zero-initialization
///     read can resolve (a plain ImplicitValueInitExpr over a
///     non-integer scalar or class type — a member WITH a default
///     member initializer instead fills this position with a
///     CXXDefaultInitExpr, read through to a value the same way any
///     other member position is, never this decline).
/// A member whose declared type is an rfl:: template is not collected
/// as a site at all — see this header's own file comment.
void checkAggregateMemberShapes(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_AGGREGATEMEMBERSHAPE_H
