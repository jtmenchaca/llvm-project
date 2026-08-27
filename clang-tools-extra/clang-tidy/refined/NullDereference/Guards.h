//
// Dominating null / non-null guards for raw pointers, plus iterator
// loop-guard and map-insert-result readers used at Diagnose time.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_GUARDS_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_GUARDS_H

#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"
#include <vector>

namespace clang::tidy::refined {
namespace null_dereference {

/// True when Cond is `p` (a bare pointer read, true when non-null) or
/// `p != nullptr` (either operand order) — the two null-excluding
/// guard shapes this unit reads, mirroring GuardedDivide.cpp's
/// isEqualsZeroGuard but for the boolean-truthiness/inequality shape a
/// pointer guard takes rather than an integer equality.
bool isNonNullGuard(const clang::Expr *Cond, const clang::ValueDecl *Var);

/// True when Cond proves Var non-null EITHER directly (isNonNullGuard)
/// OR as one conjunct of an `&&` chain — `p && *p > 0 && *p <= 150`
/// proves p non-null for every conjunct after the first, the same
/// left-to-right short-circuit reading WindowNarrowing.h's own
/// narrowWindowByCondition takes for BO_LAnd (recursing into both
/// sides and reporting true if EITHER one states the fact, since a
/// conjunct that says nothing about Var still leaves whatever another
/// conjunct proved standing).
bool isNonNullGuardOrConjunct(const clang::Expr *Cond,
                              const clang::ValueDecl *Var);

/// True when Cond is `p == nullptr` (either operand order) — the
/// branch-scoped DECIDED-NULL shape: inside the THEN-branch of `if (p
/// == nullptr) { ...use... }`, p IS null by the condition's own truth,
/// a fully-known fact rather than an unproven one — mirrors
/// isNonNullGuard's own LHS/RHS-order reading of `!=`, complemented to
/// `==`.
bool isNullEqualityGuard(const clang::Expr *Cond, const clang::ValueDecl *Var);

/// Walks Body's own top-level compound statement for an
/// `if (p == nullptr)` guard whose THEN-branch contains Use — the
/// decided-null mirror of hasDominatingNonNullGuard, reading the same
/// then-branch-enclosure dominance but for isNullEqualityGuard's own
/// condition shape instead of isNonNullGuardOrConjunct's.
bool hasDominatingEqualityNullGuard(const clang::Stmt *Node,
                                    const clang::Expr *Use,
                                    const clang::ValueDecl *Var);

/// True when Cond is `!p` (Var's own truthiness, negated) — the
/// early-exit guard's own condition shape `if (!p) return ...;` takes,
/// mirroring isNonNullGuard's bare-pointerVar branch complemented by
/// UO_LNot.
bool isNullGuard(const clang::Expr *Cond, const clang::ValueDecl *Var);

/// True when Then unconditionally leaves the function — a bare
/// `return`, or a compound `{ ...; return ...; }` whose OWN LAST
/// statement is a return (any number of statements before it still
/// leave the function on exit, since nothing after a return can run).
/// Reads the block's last statement rather than requiring it be the
/// ONLY statement (OptionalNarrowing.cpp's own identical fix, made
/// once A5.guard.eq's own two-statement `{ Widened w{...}; return w;
/// }` early-exit block proved the single-statement-only reading too
/// narrow for a real fixture).
bool thenAlwaysReturns(const clang::Stmt *Then);

/// True when an early-exit guard `if (!p) return ...;` (no `else`)
/// dominates Use inside Body's own top-level statement list — the use
/// sits after the guard statement, textually, in the same top-level
/// list. Mirrors WindowNarrowing.h's own guardedParamWindowAtUse
/// early-return reading, restricted to the bare-truthiness null guard
/// this unit's isNullGuard reads.
bool hasDominatingNullExitGuard(const clang::CompoundStmt &Body,
                                const clang::Expr *Use,
                                const clang::ValueDecl *Var,
                                clang::SourceManager &SM);

/// Splits Cond into its own top-level `&&`-chain LEAVES, left to
/// right — `p && *p > 0 && *p <= 150` flattens to [p, *p > 0, *p <=
/// 150], recursing through BOTH sides of every BO_LAnd node regardless
/// of the chain's own left-associative nesting shape ((p && *p>0) &&
/// *p<=150 flattens the SAME as a hypothetical right-nested parse
/// would). A leaf is any node that is not itself a top-level `&&` —
/// this stops recursing at the first non-BO_LAnd node on each side, so
/// a leaf that itself contains an unrelated nested `&&` (inside a
/// call's argument list, e.g.) is not mis-split.
void flattenLAndChain(const clang::Expr *Cond,
                      std::vector<const clang::Expr *> &Leaves);

/// A deref sitting INSIDE the condition itself, guarded by the
/// condition's own short-circuit: `p && *p > 0 && *p <= 150` evaluates
/// each conjunct after the first only under the earlier conjuncts
/// holding ([expr.log.and]). Read by LOCATION rather than tree
/// containment: flatten Cond's own `&&`-chain into its ordered leaves
/// (flattenLAndChain), find the leaf Use's own begin location falls
/// within (by source-order comparison against each leaf's own
/// [begin,end], not AST subtree membership — sidesteps any
/// ImplicitCastExpr/wrapper node whose SourceRange might not align
/// exactly with a raw tree-containment check), and ask whether ANY
/// EARLIER leaf in the flattened list is itself isNonNullGuard's own
/// bare-truthiness/`!=` shape for Var. This is the SAME fact
/// isNonNullGuardOrConjunct's own recursive Lhs/Rhs reading intends,
/// restated over a flat ordered list instead of nested subtree
/// recursion.
bool shortCircuitNonNullGuarded(const clang::Expr *Cond, const clang::Expr *Use,
                                const clang::ValueDecl *Var,
                                clang::SourceManager &SM);

/// Walks the statements preceding Use inside Body's own top-level
/// compound statement for an `if (p)`/`if (p != nullptr)` guard (bare,
/// or one conjunct of an `&&` chain) whose THEN-branch contains Use, OR
/// whose own CONDITION contains Use under the condition's own
/// short-circuit (shortCircuitNonNullGuarded) — mirroring
/// GuardedDivide.cpp's hasDominatingZeroGuard, but reading dominance by
/// "the use sits inside the guard's own then-branch or condition"
/// rather than "the use sits after an early-return guard," since a
/// null check's natural shape in the fixture is `if (p && ...) {
/// ...use... }` or `if (p) { ...use... }` rather than an early return.
/// The early-return shape itself is hasDominatingNullExitGuard's own
/// separate reading, checked by the caller alongside this one.
bool hasDominatingNonNullGuard(const clang::Stmt *Node, const clang::Expr *Use,
                               const clang::ValueDecl *Var,
                               clang::SourceManager &SM);

/// True when Cond is `<Receiver's own receiver expr> != <AnyName>` or
/// `<AnyName> != <Receiver's own receiver expr>` — a for-loop's own
/// `it != end` guard, where Receiver is the SAME iterator DeclRefExpr
/// naming the object whose operator->() call this unit is asking
/// about. Matched by identity of the DeclRefExpr's own ValueDecl
/// (IteratorVar), not against any particular "end" spelling — the
/// guard states the iterator is NOT at whatever sentinel end names,
/// which is exactly [input.iterators]'s own premise for every
/// dereferenceable position a `!=`-bounded loop visits
/// ([iterator.requirements.general]: "the result of the expression
/// *i is a reference-to ... for all iterators i for which i != end").
bool isIteratorNotEndGuard(const clang::Expr *Cond,
                           const clang::ValueDecl *IteratorVar);

/// True when Use sits inside a `for` loop whose own condition is
/// isIteratorNotEndGuard for IteratorVar, and Use's source range is
/// fully contained in that loop's own body — the for-loop mirror of
/// hasDominatingNonNullGuard's own if-based dominance reading, walked
/// over Body's own top-level statement list only (the same
/// straight-line, one-level scope every guard reader in this unit
/// takes). Handles both a `for (auto it = ...; it != end; ++it)`
/// C-style loop and a `while (it != end) { ... ++it; }` loop, the two
/// shapes an iterator's own `!=`-bounded traversal takes.
bool hasDominatingIteratorLoopGuard(const clang::CompoundStmt &Body,
                                    const clang::Expr *Use,
                                    const clang::ValueDecl *IteratorVar);

/// True when Use sits under an `if (it != <end>)` guard for IteratorVar
/// — in that if's THEN-branch (the guard bare, or one leaf of its own
/// `&&` chain), or inside the CONDITION itself after a leaf that states
/// the fact ([expr.log.and]'s own short-circuit). The if-shaped mirror
/// of hasDominatingIteratorLoopGuard, whose for/while reading misses
/// the `if (it != m.end() && it->second >= 0 && ...) { ... }` spelling
/// a single lookup takes — the same not-end premise
/// ([iterator.requirements.general]: *i is defined for every iterator i
/// with i != end), reached through an if rather than a loop.
bool hasDominatingIteratorNotEndGuard(const clang::Stmt *Node,
                                      const clang::Expr *Use,
                                      const clang::ValueDecl *IteratorVar,
                                      clang::SourceManager &SM);

/// True when an EARLY EXIT before Use proves IteratorVar is not the end
/// — `if (it == m.end()) { throw ...; }` (or `{ return ...; }`) written
/// as a statement of Body before the read.
///
/// The two guards above read the fact from a condition the use sits
/// UNDER. This reads it from a condition the use sits AFTER: the
/// then-branch hands control out of the body ([except.throw] transfers
/// to a handler, [stmt.return] leaves the function), so every statement
/// following the `if` is reached only when the comparison was false —
/// which is exactly `it != end`, the premise
/// [iterator.requirements.general] asks for.
///
/// Without this arm the early-exit spelling — the one a `find` lookup
/// naturally takes — was read as no guard at all, and a dereference the
/// program proves defined was refused.
bool hasDominatingIteratorEndExitGuard(const clang::CompoundStmt &Body,
                                       const clang::Expr *Use,
                                       const clang::ValueDecl *IteratorVar,
                                       clang::SourceManager &SM);

/// The container a `c.begin()` (or cbegin/rbegin/crbegin) call names, or
/// nullptr when Base is not that shape.
///
/// `*s.begin()` dereferences a TEMPORARY iterator rather than a named
/// one, so derefOperatorReceiver reads no receiver from it at all and
/// the read fell to the generic decline. The endpoint the temporary
/// holds is stated by the container, which is what this names.
const clang::ValueDecl *beginCallContainer(const clang::Expr *Base);

/// True when a guard proves Container holds at least one element at Use
/// — `if (!c.empty()) { ... }` around it, or `if (c.empty()) { throw; }`
/// before it.
///
/// [container.reqmts] gives `c.empty()` the value `c.begin() == c.end()`,
/// so a held `!c.empty()` states `begin() != end()` — exactly the premise
/// [iterator.requirements.general] asks for before `*c.begin()` is
/// defined.
bool hasDominatingNonEmptyGuard(const clang::Stmt *Node, const clang::Expr *Use,
                                const clang::ValueDecl *Container,
                                clang::SourceManager &SM);

/// True when Base, peeled of casts/parens, is `<Name>.operator->()` —
/// the SAME call shape isSmartPointerArrowResult reads for a smart
/// pointer, restated here with no smart-pointer-record restriction:
/// this reads the receiver's own identity regardless of its record,
/// since hasDominatingIteratorLoopGuard's own loop-guard match is by
/// DeclRefExpr identity, not by type. Returns the receiver's own named
/// ValueDecl, or nullptr when Base is not this exact operator->() call
/// shape.
const clang::ValueDecl *arrowOperatorReceiver(const clang::Expr *Base);

/// The named CLASS receiver a collected overloaded-dereference site
/// designates, for either spelling: `it->m` (Base is the operator->
/// call, read by arrowOperatorReceiver) or `*it` (Base is the receiver
/// DeclRefExpr itself, since the collector records the operator* call as
/// the site and its own arg 0 as the base). nullptr for a raw pointer,
/// which is the caller's own separate arm.
const clang::ValueDecl *derefOperatorReceiver(const clang::Expr *Base);

/// True when Base, peeled of casts/parens, is `.first` of a
/// `<map-like>.try_emplace(...)`/`.insert(...)`/`.emplace(...)` call's
/// own result — [map.modifiers]'s own \returns clause for every one of
/// these three member functions states the pair's first element is
/// "an iterator to the ... element" — ALWAYS a valid, dereferenceable
/// iterator into the map (never the map's own end()), independent of
/// whether the key was already present or freshly inserted. A
/// MemberExpr reading `.first` off exactly one of these three named
/// calls is therefore provably valid at THIS use, the same
/// "call result whose validity the standard itself guarantees"
/// reasoning isNonNullConstructorExpr already gives a throwing `new`.
bool isMapInsertResultFirst(const clang::Expr *Base);

} // namespace null_dereference
} // namespace clang::tidy::refined

#endif
