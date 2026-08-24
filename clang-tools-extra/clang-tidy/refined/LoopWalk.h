//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Loops and accumulation: loop.1 (a running total carries a proved
// bound through the loop; a derived quotient `total / n` publishes at
// its own binding), loop.2 (the loop guard bounds the iterator inside
// the body), loop.3 (a loop the walk cannot bound names the
// construct).
//
// loop.1's REFERENCE is the TS adapter's relational_accumulation.go
// (RelationalAccumulationOf / AskRelationalAccumulation) — this unit
// is the C++ lowering of the SAME shape: a running total gains one
// bounded value per pass and a division of that total by the pass
// COUNT immediately after the loop. Where the TS adapter recognizes
// `for (const s of xs) { total += <term>; }` over a range and divides
// by `xs.length`, this unit recognizes the C-style counted loop
// `for (T i = 0; i < n; ++i) { total += <term(i)>; }` over a windowed
// bound `n` and divides by `n` itself — the count is the loop's own
// trip count rather than a container's `.length`, so no container
// receiver is required. The kernel-side shape consumed either way is
// the SAME "loopAccum" IR statement (kernel_wrapper.c's kernel_walk,
// set_functions/walk_ir.lean's IrStmt.loopAccum): a total slot, an
// element slot, a length/count slot, and one per-pass effect over the
// element slot alone.
//
// THE ASK IS kernel_walk WITH NO "certify" FIELD — never
// "certify":true. relational_accumulation.go's own AskRelationalAccumulation
// comment states the reason exactly: "certify":true selects the
// certified statement-loop walk (walkStmtsCert), which drops the
// linear ledger a "loopAccum" statement leaves behind, so the relation
// would never reach the division that consumes it. Omitting the field
// runs walkProgramRel, which carries the ledger across the statement
// list — this unit's wire omits "certify" for exactly that reason,
// mirroring kernel_asks.go's WalkRelational, byte for byte, minus the
// one field Walk (certified) adds.
//
// THE KERNEL'S OWN len>=1 PREMISE (walk_relational_div.lean's
// lenAtLeastOne) reads the bound slot's own FLOOR, not merely its
// existence — an unguarded fixed-width signed parameter's declared-
// type floor (INT32_MIN) never proves >= 1, so loop.1 refuses to even
// ask the kernel unless a DOMINATING GUARD narrows that floor first.
// dominatingLowerBoundGuard (an early-return guard search mirroring
// GuardedDivide.cpp's own hasDominatingZeroGuard, generalized past its
// fixed `== 0` exclusion) folds every qualifying guard's own
// contribution: an ordering guard (`if (n <= 0) { return ...; }`)
// states a lower bound directly; an equality guard (`if (n == 0) {
// return ...; }` — GuardedDivide.cpp's OWN shape, read here on this
// unit's own terms too) raises an already-nonnegative floor from 0 to
// 1. The SAME narrowed floor feeds loop.2's own counter-window
// reading, so a bound guarded this way narrows both readings from one
// guard scan.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_LOOPWALK_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_LOOPWALK_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per recognized `for` loop inside
/// Function's body, for three shapes:
///
///  - loop.1: `T total = 0; for (T i = 0; i < n; ++i) { total +=
///    <term(i)>; }` immediately followed by a division `total / n` (a
///    declaration `T mean = total / n;`, or a `return` expression
///    containing that division exactly once) — the SAME recognized-
///    program shape relational_accumulation.go builds, restated for
///    the C-style counted loop. `n` is a fixed-width signed integer
///    ParmVarDecl or a straight-line local WindowNarrowing.h can read
///    a window for; the term must read the loop variable `i` and
///    constants only (accumulationTermReadsElementOnly's own gate,
///    restated). A live, answering kernel seam records the proved
///    quotient's window via recordRefinedFloatWindow at the division's
///    own source range and emits no diagnostic. Declines (falls
///    through to the ordinary per-statement reporting below) for every
///    shape relational_accumulation.go's own doc comment lists as a
///    conservative decline (a non-`+=` body, a term reading `total` or
///    `n`, a divisor other than the SAME `n`, a write to a participant
///    anywhere in either statement, ...) — Loc is the loop's own
///    getBeginLoc(), Message "undetermined: relational-accumulation-
///    not-recognized" naming the shape mismatch, or a kernel-seam
///    failure reason when Seam is null/not live/does not answer. This
///    whole block is entered ONLY when loop.2's own bound derivation
///    (below) already succeeded for the SAME loop — loop.1's own
///    kernel premise needs that identical bound window, so a loop
///    whose bound loop.2 could not read (a `.size()` call, e.g.) is
///    skipped here too rather than asking termReadsCounterOnly a
///    question about a term shape it was never built to answer (an
///    ArraySubscriptExpr reading the counter only as an index, e.g.),
///    which would otherwise report a SPURIOUS
///    "relational-accumulation-not-recognized" for a loop loop.1 was
///    never in the business of judging in the first place.
///  - loop.2: for a `for (T i = <init>; i <op> <bound>; ++i)` loop NOT
///    recognized as loop.1's accumulation (or recognized but reported
///    only for a shape the ask itself declines), the guard's own
///    window is stated as what the loop's condition proves about `i`
///    INSIDE the body — `i ∈ [0, n-1]` for `i < n`, mirroring
///    WindowNarrowing.h's applyComparisonBound/narrowWindowByCondition
///    guard machinery applied to the loop's own condition as if it
///    were an enclosing `if`. Recorded via recordRefinedWindow at the
///    loop variable's own declaration range; emits no diagnostic. Read
///    for a canonical `for (T i = <int-literal>; i <op> <bound>; ++i)`
///    (or `i++`) loop over EITHER a fixed-width signed integer `i` OR
///    an UNSIGNED integer `i` of any width (`size_t` included — the
///    counter's own numeric window always comes from the loop's own
///    Start/bound, never the type's full declared range, so the
///    unsigned admission is sound at any width). The condition may
///    also be an `&&` CHAIN with at least one conjunct comparing `i`
///    against a literal or a fixed-width signed parameter — a
///    fixture spelling `i < v.size() && i < 150` reads only the `i <
///    150` conjunct (the `.size()` conjunct is dropped, never used to
///    narrow), sound because the whole `&&` holding still implies the
///    read conjunct holds. Every other loop head shape (a decrementing
///    loop, a non-canonical increment, a `while`/`do`, a non-integer
///    counter) is left to loop.3's naming.
///
///    THIS BOUND-DERIVATION CAN ITSELF DECLINE (the condition's bound
///    is a container `.size()` call or another shape this unit does
///    not read at all — B3.keep.trans/B3.use.precond/B5.use.index/
///    E2.loop/E6.loop's own `for (size_t i = ...; i < v.size(); ++i)`
///    shape) WITHOUT reporting, UNLESS the counter's own VALUE (not
///    merely its presence as an array-subscript INDEX) is copied by a
///    direct assignment into some local a LATER top-level statement
///    reads (counterFlowsIntoConsumedLocal) — the SAME "a refusal is
///    owed only where a value is asked" law loop.3's own gate states,
///    narrowed here to the counter's own numeric window specifically
///    rather than any body-written local. A loop that only INDEXES
///    with the counter, or writes an unrelated flag from a comparison
///    the counter merely helped state, has no such consumer, so
///    "undetermined: loop-guard-bound-not-derived" stays silent for
///    it.
///  - loop.3: a `for` loop matching neither loop.1 nor loop.2's
///    canonical head reports "undetermined: loop-shape-not-walked",
///    naming the first construct that defeated it: a `for` loop whose
///    increment is not `++i`/`i++` (a step this unit does not read),
///    whose condition is not `i <op> <bound>` (or an `&&` chain with
///    at least one such conjunct) against a countable counter, or
///    whose init is not `T i = <int-literal>`. A `while`/`do` loop is
///    not visited by this unit's collector at all (ForStmt only) and
///    produces no row here either way.
///
///    THE REFUSAL IS GATED ON CONSUMPTION: a non-canonical loop is
///    reported ONLY when its body writes at least one LOCAL that some
///    LATER statement in the function's own top-level list reads
///    (aBodyWrittenLocalIsReadAfter) — an accumulation someone
///    actually asks this loop for a bound over. A non-canonical loop
///    whose body writes nothing anything later reads (an array-
///    element write, a field write, a plain side-effecting scan whose
///    own accumulator dies at the closing brace) is SILENT: nothing
///    downstream asks this loop for a value, so naming a blocking
///    construct would report a defect no consumer has — the same
///    "a refusal is owed only where a value is asked" discipline every
///    other unit's own no-diagnostic-on-success path already takes,
///    restated here for the shape-mismatch row rather than the
///    satisfied-premise row.
///
///    THE REFUSAL IS ALSO SKIPPED (unconditionally, before the
///    consumption test above is even read) when the loop's own counter
///    is stepped by StatementWalk.cpp's own recognized shape — `Var =
///    Var + <literal>;` or `Var += <literal>;`, in either the loop's
///    increment clause or a body statement
///    (counterMatchesStatementWalkStepShape). A `for` loop whose step
///    lives in that shape but outside the `++i`/`i++` form
///    countedHeadOf reads (`for (int i = 0; i < n; i = i + 1)`, e.g.)
///    is a construct StatementWalk.cpp's loop-carried-window member
///    already reads and determines (or already names its own decline
///    for) — naming loop-shape-not-walked here for the SAME loop would
///    contradict that unit's own verdict rather than add a distinct
///    one.
void checkLoopWalk(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_LOOPWALK_H
