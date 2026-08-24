//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The statement-walk unit: the per-statement-family determinations
// surface.a's queue names that no other unit reads — a plain-integer
// `switch`'s own per-arm/default-residual window, a loop-carried
// scalar's window at the loop's own exit, and the two named declines
// (`try`/`catch`, and any statement family this walk does not attempt)
// that keep the determined/undetermined line honest rather than
// silently assuming straight-line semantics somewhere they do not
// hold.
//
// Three constructs, each reusing WindowNarrowing.h's machinery rather
// than inventing a second window representation:
//
//   1. switch-over-plain-int (cpp-pins.md has no dedicated row for
//      this; the clause is [stmt.switch], specifications/cpp/source/
//      statements.tex line 485-494: "If one of the case constants has
//      the same value as the condition, control is passed to the
//      statement following the matched case label ... If no case
//      matches and if there is no default then none of the statements
//      in the switch is executed."). A `switch` over a fixed-width
//      signed integer PARAMETER, every `case` label a compile-time
//      integer literal, is read the same way EnumeratorSet.cpp reads
//      an enum switch's exhaustiveness: each `case` arm narrows the
//      scrutinee to the SINGLETON {label} (windowWire/oneOfWire,
//      WindowNarrowing.h), recorded via recordRefinedWindow (a
//      determined fact, no diagnostic). A `default` arm narrows to the
//      parameter's own declared window MINUS the oneOf over every case
//      label (windowMinusOneOfWire's shape, computed locally — no
//      kernel ask needed, since "is this literal in this literal set"
//      is decidable by the walk itself without asking the kernel
//      seam's disjointness question, unlike SwitchEnumWindow.cpp's
//      enum case, whose case labels are ENUMERATOR values needing the
//      kernel to confirm membership in a derived underlying-type
//      window rather than a literal window it already holds). No
//      kernel seam is asked anywhere in this unit.
//
//   2. loop-carried-window: a local VarDecl declared with an integer-
//      literal initializer before a `while`/`do`/`for` loop, stepped by
//      EXACTLY one top-level `Var = Var + <literal>;` (or
//      `Var += <literal>;`) statement in the loop's own straight-line
//      body (no nested if/loop/call touching Var), guarded by a single
//      comparison of Var against an integer literal as the loop's own
//      condition — is read via the same [stmt.while]/[stmt.for]
//      equivalence statements.tex states (line 609-612, 664-692): the
//      loop's own condition is the guard that holds on every iteration
//      the body runs, so WindowNarrowing.h's narrowWindowByCondition
//      applied to that same condition IS the loop-carried scalar's
//      window for every read inside the body, and the condition's
//      NEGATION (via narrowWindowByCondition on `!cond`'s DeMorgan
//      form for the single supported comparison) is the window after
//      the loop exits normally. This is deliberately narrower than a
//      general fixed-point: no widening, no multi-statement bodies —
//      the same "mirror the nearest existing shape, do not invent
//      structure" cut every other unit in this directory takes.
//
//   3. try-catch-window-not-derived: [except.handle] (exceptions.tex
//      line 250): "When an exception is thrown, control is transferred
//      to the nearest handler with a matching type" — control can
//      leave a `try` block's statement list at ANY point, not only at
//      its end, so a local assigned partway through a `try` block and
//      read after the whole try/catch is NOT provably assigned on
//      every path the way WindowNarrowing.h's straight-line-plus-
//      one-if join already reads for an ordinary `if`: the read may be
//      reached having executed only a PREFIX of the try block (an
//      exception having interrupted the rest), a shape neither
//      localVarWindowAtUse nor this unit's own loop/switch members
//      attempt. Every local read after a try/catch/finally whose
//      window would otherwise derive from an assignment INSIDE the try
//      block is named undetermined rather than silently read as if the
//      block always completes.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_STATEMENTWALK_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_STATEMENTWALK_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per recognized statement-family
/// site this unit determines or declines, across three constructs (see
/// this header's own file comment for each one's exact shape):
///
///  - a `switch` over a fixed-width signed integer PARAMETER whose
///    every `case` label is a compile-time integer literal: emits NO
///    diagnostic (recordRefinedWindow only) for each case arm's
///    singleton and, when a `default` arm is present, its residual
///    window — this construct is a designed fit, not a fire or an
///    undetermined row, the same no-diagnostic-on-success shape
///    GuardedDivide.cpp's satisfied premise takes.
///  - a `while`/`do`/`for` loop stepping a single literal-initialized
///    local by exactly one literal-valued top-level assignment per
///    iteration, guarded by a single comparison against an integer
///    literal: emits NO diagnostic for a read of that local AFTER the
///    loop (recordRefinedWindow records the exit window); reports
///    "undetermined: loop-carried-window-not-derived" for a read of a
///    loop-touched local whose window this member declines to read
///    (a compound condition, a non-literal step, a body touching the
///    local through more than one top-level assignment, or any nested
///    control flow inside the body).
///  - a local read after a `try`/`catch` whose window would otherwise
///    derive from an assignment made INSIDE the try block: reports
///    "undetermined: try-catch-window-not-derived" (an exception may
///    have interrupted the try block before that assignment ran, per
///    [except.handle] — the read is not provably preceded by the
///    assignment on every path).
///
/// Loc is each construct's own getBeginLoc() (the switch/loop
/// statement itself, or the read DeclRefExpr's own getLocation() for
/// the try-catch decline). Declines silently (reports nothing) for
/// every statement shape outside these three constructs — an ordinary
/// straight-line/if-only local already read by WindowNarrowing.h's
/// localVarWindowAtUse through another unit is not re-examined here.
void checkStatementWalk(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_STATEMENTWALK_H
