//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The relational-facts reader: DeclaredJudgment.cpp's own flowingWindow/
// operandWindow ladder narrows ONE name's window by every enclosing
// guard's OWN literal bounds on THAT name (narrowWindowByCondition,
// WindowNarrowing.h) — a guard relating TWO names (`i < n`, `lo <= x &&
// x <= hi`, a field window `x >= r.lo && x <= r.hi`) is invisible to
// that reader, since neither side is a literal. This unit reads exactly
// those two-name facts out of an enclosing condition list and answers
// one TIGHTENING question: given a name A's own base window (however
// the caller already derived it) and a name B whose window the caller
// can also derive (recursively, through the SAME caller-supplied
// reader), does any enclosing relation `A <op> B` narrow A's window
// past what A's own literal bounds already state.
//
// OPERANDS: a relation's two sides are read generally enough to name
// both a plain parameter/local (`i`, `n`, `x`) and a field access
// through a local/parameter of record type (`r.lo`, `r.hi`,
// B6.keep.trans's own row) — RelationalOperand below is the identity
// key both a comparison's LHS/RHS and a caller's own site value peel
// to, generalizing WindowNarrowing.h's own ParmVarDecl-only
// signedParam/narrowWindowByCondition pair (which cannot name a
// MemberExpr at all) to the wider set of names a relation's own two
// sides actually are in the corpus.
//
// FACT SHAPE: a TRUE `&&`-conjunction (mirrors narrowWindowByCondition's
// own BO_LAnd recursion) may state any number of ORDERING comparisons
// between two RelationalOperands (`a < b`, `a <= b`, `a > b`, `a >= b`)
// — read as a directed bound `a <= b + Delta` (Delta 0 for `<=`/`>=`,
// -1/+1 for the strict spellings, mirrored for the reversed operand
// order) the same interval-arithmetic shape [expr.rel] already gives an
// integer comparison's own true side. `==` is read as the two-sided
// pair (`a <= b` AND `a >= b`), the tightest a single relation can
// state.
//
// TIGHTENING: one substitution step (A <= B + Delta, so A's Hi tightens
// to min(A.Hi, B.Hi + Delta) when B's own window resolves; A >= B + Delta
// tightens A's Lo symmetrically), plus one TRANSITIVITY step (A rel B
// and B rel C combine to A rel C with the deltas summed, B6.keep.trans's
// own `x >= r.lo`/`r.lo >= 0` chain and B1.keep.trans's own `i < n`/`n
// <= m` chain) — never a general transitive closure, exactly the two
// hops the corpus's own relational rows need.
//
// REASSIGNMENT: a relation's own right-hand name is FORGOTTEN (the
// caller should not tighten by it) once that name is reassigned between
// the guard establishing the relation and the site reading it —
// nameReassignedBetween below answers exactly that question, the same
// "plain/compound assignment or increment/decrement on this name
// anywhere in the searched range" shape
// ReassignmentOrAddressTakenFinder (DeclaredJudgment.cpp) already reads
// for a DIFFERENT purpose (gating a second-pass initializer chase); this
// unit restates it scoped to a SourceRange rather than a whole function
// body, since a relation's own forgetting point is the guard-to-site
// span, not the function's whole lifetime.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_RELATIONALFACTS_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_RELATIONALFACTS_H

#include "WindowNarrowing.h"
#include "clang/Basic/SourceLocation.h"
#include <functional>
#include <optional>
#include <vector>

namespace clang {
class ASTContext;
class CompoundStmt;
class Expr;
class Stmt;
class ValueDecl;
} // namespace clang

namespace clang::tidy::refined {

/// One name a relation's own side can be: a plain DeclRefExpr to a
/// ParmVarDecl/VarDecl (Field is nullptr), or a MemberExpr reading a
/// FieldDecl off a DeclRefExpr'd base (`r.lo` — Base names `r`, Field
/// names `lo`). Two RelationalOperands are the SAME name when Base and
/// Field both match by declaration identity — the same pointer-identity
/// test every other unit in this directory already uses for a
/// ValueDecl.
struct RelationalOperand {
  const clang::ValueDecl *Base = nullptr;
  const clang::ValueDecl *Field = nullptr; // nullptr for a plain name

  bool operator==(const RelationalOperand &Other) const {
    return Base == Other.Base && Field == Other.Field;
  }
};

/// Reads E (already stripped of parens/implicit casts) as a
/// RelationalOperand — a plain DeclRefExpr to a ParmVarDecl/VarDecl, or
/// a MemberExpr `base.field` where base itself peels to a DeclRefExpr.
/// std::nullopt for any other shape (a call, an arithmetic expression,
/// an array subscript, ...) — this reader names only the two operand
/// shapes the corpus's own relational rows use, the same "read the
/// value a set rides on" floor every other reader in this directory
/// draws.
std::optional<RelationalOperand> relationalOperandOf(const clang::Expr *E);

/// Name's own declared type window (signedIntegerWindow over Name's
/// Field type when Field is set — a MemberExpr's own field type, e.g.
/// r.lo's int32_t — or Base's type otherwise), narrowed by every
/// LITERAL comparison (`name >= 0`, `name <= 150`, mirrored spellings,
/// `&&`-conjoined) TRUE across EnclosingConditions — the same
/// normalize-then-switch table applyComparisonBound (WindowNarrowing.h)
/// already runs for a ParmVarDecl, restated here over the wider
/// RelationalOperand identity so a MemberExpr operand (`r.lo`, `r.hi`)
/// gets the identical literal-bound reading a plain parameter already
/// has through narrowWindowByCondition — a field access is otherwise
/// invisible to that reader entirely (signedParam only peels a
/// DeclRefExpr). std::nullopt when Name's own type is not a fixed-width
/// signed integer.
std::optional<SignedWindow>
relationalOperandLiteralWindow(clang::ASTContext &Context,
                               const RelationalOperand &Name,
                               const std::vector<const clang::Expr *>
                                   &EnclosingConditions);

/// One directed ordering fact this unit reads out of an enclosing
/// condition: A <= B + Delta (an `A >= B + Delta` fact is stored as its
/// own separate entry with A/B swapped conceptually — see
/// collectRelationalFacts's own doc comment — so every fact in the
/// returned list is spelled uniformly as this one upper-bound shape).
struct RelationalFact {
  RelationalOperand A;
  RelationalOperand B;
  int64_t Delta; // A <= B + Delta
};

/// Every two-operand ordering fact TRUE across EnclosingConditions
/// states (each Cond read as an `&&`-conjunction the same way
/// narrowWindowByCondition recurses through BO_LAnd; an `||` or any
/// other top-level shape contributes nothing). `a < b` contributes `a
/// <= b + (-1)`; `a <= b` contributes `a <= b + 0`; `a > b` and `a >=
/// b` contribute the MIRRORED fact `b <= a + (-1)`/`b <= a + 0` (always
/// spelled A <= B + Delta, never a lower-bound shape, so every
/// consumer reads one uniform table); `a == b` contributes BOTH `a <=
/// b + 0` and `b <= a + 0`. Only comparisons where BOTH sides read as a
/// RelationalOperand (relationalOperandOf succeeds on each) are
/// collected — a comparison against a literal is
/// narrowWindowByCondition's own construct, not this one's.
std::vector<RelationalFact>
collectRelationalFacts(const std::vector<const clang::Expr *> &EnclosingConditions);

/// True when Name is the LHS of a plain/compound assignment, or an
/// increment/decrement operand, anywhere in the statement range
/// [SearchFrom, UseLoc) inside Body — the same shape
/// ReassignmentOrAddressTakenFinder (DeclaredJudgment.cpp) reads over a
/// whole function body, restated here over a caller-supplied
/// SourceRange so a relation's own right-hand name can be checked for
/// reassignment between the GUARD that established the relation and
/// the SITE reading it, rather than over the function's whole
/// lifetime. Body may be nullptr (no source to search — answers false,
/// the caller then applies the relation as if never reassigned, mirrored
/// by every OTHER reader in this directory that takes a nullable Body).
bool nameReassignedBetween(const clang::CompoundStmt *Body,
                            const RelationalOperand &Name,
                            clang::SourceLocation SearchFrom,
                            clang::SourceLocation UseLoc);

/// The window relational tightening derives for Name, given Name's own
/// BASE window (Base — however the caller already derived it from
/// Name's own literal bounds, e.g. flowingWindow's guard-narrowed
/// declared-type window) and Facts (collectRelationalFacts's own
/// output, already filtered by the caller for whichever conditions
/// dominate Name's use site). OperandWindow is the caller's own reader
/// for another name's window WITHOUT relational tightening applied to
/// it (only Name's own literal bounds — passing a relationally-
/// tightened reader here would let the two-hop transitivity fold
/// beyond the one extra hop this unit states, see this header's own
/// TRANSITIVITY section), used to resolve a fact's own B operand's
/// window before substituting it into Name's bound; a B this reader
/// cannot resolve (returns std::nullopt) contributes nothing.
///
/// One substitution step: every fact `Name <= B + Delta` tightens
/// Base.Hi by min(Base.Hi, B.Hi + Delta) once OperandWindow(B)
/// resolves and B is not reassigned between the fact's own dominating
/// guard and UseLoc (Reassigned, supplied per-fact by the caller —
/// this unit does not itself walk Body, since dominance is the
/// caller's own EnclosingConditions bookkeeping); every fact `B <=
/// Name + Delta` (Name on the right) tightens Base.Lo symmetrically
/// (Base.Lo >= B.Lo - Delta). One TRANSITIVITY step: when Name <= B +
/// D1 and B <= C + D2 both hold (chained through the SAME Facts list),
/// Name <= C + D1 + D2 also tightens Base.Hi once OperandWindow(C)
/// resolves — the one extra hop B1.keep.trans's/B6.keep.trans's own
/// rows need, never a longer chain.
SignedWindow relationallyTightenedWindow(
    const RelationalOperand &Name, const SignedWindow &Base,
    const std::vector<RelationalFact> &Facts,
    const std::function<std::optional<SignedWindow>(const RelationalOperand &)>
        &OperandWindow,
    const std::function<bool(const RelationalOperand &)> &Reassigned);

/// The SHIFT-preserves-order reading B1.keep.offset's own row needs: a
/// site value `A + K` (Root, already IgnoreParenImpCasts'd, a BO_Add
/// whose LHS reads as a RelationalOperand and whose RHS is some
/// offset expression K) under a relation `A < B` (or `A <= B`, read
/// via Facts) PLUS a literal fact bounding the SAME offset expression
/// applied to B — syntactically `B + K <= literal` (or `<`) found
/// verbatim among EnclosingConditions, K matched by identical AST
/// shape (both K expressions are the SAME DeclRefExpr-to-parameter, the
/// one offset shape the corpus states) — returns the tightened UPPER
/// BOUND for `A + K`: literal − 1 (the strict A<B case: A+K <= B+K−1 <=
/// literal−1) or literal (the non-strict A<=B case). The caller
/// combines this with whatever LOWER bound its own independent
/// interval-arithmetic reading of A+K already derives — this reader
/// states only the relational tightening on the high side, not a whole
/// replacement window, since A's and K's own independently-derived Lo
/// values remain valid lower bounds regardless of the relation. This is
/// a THIRD, narrower reading than relationallyTightenedWindow's own
/// single-operand substitution: adding the SAME K to both sides of an
/// ordering relation preserves it ([expr.add]'s associativity over the
/// integers), which a per-operand tightening cannot state (K's own
/// window is independent per side under plain interval arithmetic,
/// losing the correlation `A+K < B+K` restates exactly). std::nullopt
/// when Root is not a BO_Add over a RelationalOperand LHS, no `A rel B`
/// fact holds (Facts, from collectRelationalFacts over the SAME
/// EnclosingConditions), or no literal fact bounds `B + K` with the
/// identical K by AST shape.
std::optional<int64_t>
offsetRelationUpperBound(const clang::Expr *Root,
                         const std::vector<const clang::Expr *> &EnclosingConditions,
                         const std::vector<RelationalFact> &Facts);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_RELATIONALFACTS_H
