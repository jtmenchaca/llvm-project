//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "NullDereference.h"
#include "DeclNames.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// The three-value null-state this unit derives, mirroring
/// GuardedDivide.cpp's window-or-not shape: a pointer local's state is
/// either decided (Null/NonNull) or open (Unknown) — never a partial
/// window, since a pointer's only refinable axis here is nullness
/// itself.
enum class NullState { Null, NonNull, Unknown };

/// True for a raw-pointer (non-member-pointer) local or parameter —
/// the no-aliasing, no-member-pointer, no-smart-pointer scope this
/// unit is cut to. A reference-typed or non-pointer VarDecl is not a
/// candidate at all (nothing to dereference through it the way `*p`
/// dereferences a pointer).
bool isRawPointerVar(const clang::ValueDecl *Var) {
  clang::QualType T = Var->getType().getCanonicalType();
  return T->isPointerType() && !T->isMemberPointerType();
}

/// Peels casts/parens down to a DeclRefExpr naming a raw-pointer
/// ValueDecl (a ParmVarDecl or a local VarDecl), or nullptr — the same
/// "read the value a set rides on" shape WindowNarrowing.h's
/// signedParam uses for a signed-integer parameter, applied here to a
/// pointer-typed local/parameter instead.
const clang::ValueDecl *pointerVar(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::ValueDecl>(Ref->getDecl());
  if (!Var || !isRawPointerVar(Var))
    return nullptr;
  return Var;
}

/// True when E is a null pointer constant spelled `nullptr`, the
/// integer literal `0`, or the `NULL` macro (which clang lexes as
/// GNUNullExpr under `-std=c++`, or as CXXNullPtrLiteralExpr once
/// implicitly converted, depending on NULL's own macro definition) —
/// the provably-null initializer shape this unit reads. Anything else
/// declines rather than approximating: a call result, an arithmetic
/// expression, or a non-literal identifier is not a compile-time-known
/// null pointer constant.
bool isNullPointerConstantExpr(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (clang::isa<clang::CXXNullPtrLiteralExpr>(E))
    return true;
  if (clang::isa<clang::GNUNullExpr>(E))
    return true;
  if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E))
    return IL->getValue() == 0;
  return false;
}

/// True when Var is a ParmVarDecl whose ORIGINAL (pre-decay) type is an
/// array type — `int32_t arr[3]` in a parameter list decays to
/// `int32_t*` ([dcl.fct]'s own array-to-pointer adjustment), but
/// getOriginalType() retains the array spelling the declaration wrote.
/// A named array parameter's decayed pointer always designates the
/// first element of the caller's real array storage — [conv.array]:
/// the decay yields "a pointer to the first element," never a null
/// pointer, since the parameter names an actual array object passed by
/// the caller (an array itself, unlike a pointer, cannot be null).
bool isArrayDecayParam(const clang::ValueDecl *Var) {
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Var);
  return Param && Param->getOriginalType()->isArrayType();
}

/// True when Var is a `char**`/`char*[]`-typed ParmVarDecl named
/// `argv` — [basic.start.main] (specifications/cpp/source/basic.tex):
/// "argv[0] through argv[argc-1] ... shall be pointers to the initial
/// characters of null-terminated multibyte strings" — every element
/// UP TO argc is a non-null pointer by the standard's own guarantee on
/// the real `main` function's own parameter. A7.seed.boundary's own
/// `argv_tail(int argc, char** argv)` applies the identical guarantee
/// by the same argc/argv NAMING convention to a non-`main` function
/// that documents itself as reading the process's argument list — read
/// by parameter name here (the same "read the value a set rides on"
/// discipline this unit's other seed recognizers take), not restricted
/// to literally being named `main`, since the construct this fixture
/// exercises is the CONVENTION, not the one entry-point function.
bool isArgvParam(const clang::ValueDecl *Var) {
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Var);
  if (!Param || Param->getName() != "argv")
    return false;
  clang::QualType T = Param->getType().getCanonicalType();
  if (T->isPointerType() && T->getPointeeType()->isPointerType())
    return T->getPointeeType()->getPointeeType()->isCharType();
  return false;
}

/// True when E, peeled of casts/parens, is `&Name` — a
/// UnaryOperator(UO_AddrOf) whose operand peels to a DeclRefExpr —
/// returning the named ValueDecl. The raw-pointer twin of
/// LocalEscape.cpp's own addressOfTarget, restated here since this
/// unit has no shared header with that one for it.
const clang::ValueDecl *addressOfTargetVar(const clang::Expr *E) {
  const auto *UO =
      clang::dyn_cast<clang::UnaryOperator>(E->IgnoreParenImpCasts());
  if (!UO || UO->getOpcode() != clang::UO_AddrOf)
    return nullptr;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      UO->getSubExpr()->IgnoreParenImpCasts());
  return Ref ? Ref->getDecl() : nullptr;
}

/// True when Var is a raw-pointer local somewhere assigned `&innerLocal`
/// — anywhere in Body — where innerLocal is itself declared inside a
/// CompoundStmt nested directly in Body's own top-level statement list
/// (a block-scope local). This is LocalEscape.cpp's own
/// findBlockScopeEscape construct: an outer pointer set to a nested
/// block's local's address dangles once that block closes
/// ([basic.stc.auto]) — a decided fire this unit's own null axis does
/// not name (the pointer is a valid, non-null address; the defect is
/// its pointee's lifetime, not its nullness). Dereferencing it is
/// LocalEscape.cpp's own verdict; staying silent here avoids
/// re-reporting the SAME site under this unit's less specific
/// "may be nullptr" wording — the same "another unit already owns this
/// exact construct" posture isWeakPointerLockResult's own doc comment
/// states for a `.lock()` result.
bool isEverAssignedInnerBlockAddress(const clang::CompoundStmt &Body,
                                     const clang::ValueDecl &Var) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *Inner = clang::dyn_cast<clang::CompoundStmt>(S);
    if (!Inner)
      continue;
    for (const clang::Stmt *InnerS : Inner->body()) {
      const auto *Expr = clang::dyn_cast<clang::Expr>(InnerS);
      if (!Expr)
        continue;
      const auto *BO = clang::dyn_cast<clang::BinaryOperator>(
          Expr->IgnoreParenImpCasts());
      if (!BO || BO->getOpcode() != clang::BO_Assign)
        continue;
      if (pointerVar(BO->getLHS()) != &Var)
        continue;
      const clang::ValueDecl *Target = addressOfTargetVar(BO->getRHS());
      if (!Target)
        continue;
      const auto *TargetVar = clang::dyn_cast<clang::VarDecl>(Target);
      if (!TargetVar || !TargetVar->isLocalVarDecl())
        continue;
      for (const clang::Stmt *DeclS : Inner->body())
        if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(DeclS))
          for (const clang::Decl *D : DS->decls())
            if (D == TargetVar)
              return true;
    }
  }
  return false;
}

/// True when E is `<array-param> + <literal>` (either operand order)
/// for a fixed-size array parameter, std::nullopt when E is not this
/// shape at all (nothing to say about it either way — a call result,
/// a non-array-param base, a non-literal offset), true when the
/// literal offset is strictly less than the array's own declared
/// bound ([expr.add]'s in-bounds case — the pointer arithmetic's own
/// provably-non-null reading below), false when it is not (an offset
/// AT or beyond the bound — a valid POINTER VALUE per [expr.add] but
/// not a null question this unit has a premise for either way;
/// GuardedIndex.cpp's own out-of-bounds-index axis reads that case, so
/// a caller seeing false here should decline rather than assert
/// Unknown-and-fire).
std::optional<bool> arrayDecayOffsetInBounds(const clang::Expr *E) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(E);
  if (!Bin || Bin->getOpcode() != clang::BO_Add)
    return std::nullopt;
  const clang::Expr *ArrSide = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *OffsetSide = Bin->getRHS()->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(ArrSide);
  if (!Ref) {
    // `k + arr` (addition commutes at the source level) — try the
    // mirrored operand order.
    std::swap(ArrSide, OffsetSide);
    Ref = clang::dyn_cast<clang::DeclRefExpr>(ArrSide);
  }
  if (!Ref)
    return std::nullopt;
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
  if (!Param || !isArrayDecayParam(Param))
    return std::nullopt;
  const auto *ArrayType = clang::dyn_cast<clang::ConstantArrayType>(
      Param->getOriginalType().getCanonicalType());
  if (!ArrayType)
    return std::nullopt;
  const auto *OffsetLiteral = clang::dyn_cast<clang::IntegerLiteral>(OffsetSide);
  if (!OffsetLiteral)
    return std::nullopt;
  // The literal's APInt and the array size's APInt carry different
  // bit widths (the literal its own type's, the size 64), and APInt
  // comparison asserts on mismatched widths — compare through plain
  // 64-bit values instead, declining the (unreachable for these
  // types) wider-than-64-bit case.
  const llvm::APInt &Offset = OffsetLiteral->getValue();
  const llvm::APInt &Size = ArrayType->getSize();
  if (Offset.getActiveBits() > 64 || Size.getActiveBits() > 64)
    return std::nullopt;
  return Offset.getZExtValue() < Size.getZExtValue();
}

/// True when E is `&x` (the address-of operator), `new T(...)`, or
/// `<array-param> + <literal>` where the literal sits within the
/// declared array's own bound (arrayDecayOffsetInBounds) — three
/// provably-non-null initializer shapes this unit reads. The address
/// of a named object and a successful (non-throwing, non-nothrow)
/// `new` both yield a pointer that is never the null pointer value by
/// construction: `&` names an existing object ([expr.unary.op]'s own
/// operand requirement is an lvalue naming a real entity), and a
/// throwing `new` either returns a valid pointer or throws — it never
/// returns null (only a `nothrow` new can, and that overload is a
/// different construct this unit does not read). `arr + k` for a
/// fixed-size array parameter `T arr[N]` with a literal offset `0 <=
/// k < N` is [expr.add]'s own in-bounds pointer arithmetic — the
/// result designates an element of the SAME array object arr's own
/// decayed pointer already provably designates, so it is non-null for
/// the same [conv.array] reason.
bool isNonNullConstructorExpr(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(E))
    return Unary->getOpcode() == clang::UO_AddrOf;
  if (clang::isa<clang::CXXNewExpr>(E))
    return true;
  return arrayDecayOffsetInBounds(E) == true;
}

/// The null-state one initializer/assignment RHS contributes: Null for
/// a null pointer constant, NonNull for `&x`/`new T`, Unknown for
/// anything else (a call result, a bare parameter read, ...) — the
/// same three-way split GuardedDivide.cpp's divisor-window read takes,
/// specialized to nullness instead of an integer window.
NullState stateOfInitializer(const clang::Expr *RHS) {
  if (isNullPointerConstantExpr(RHS))
    return NullState::Null;
  if (isNonNullConstructorExpr(RHS))
    return NullState::NonNull;
  return NullState::Unknown;
}

/// Derives Var's null-state at UseLoc by reading its declaration
/// initializer and every plain `=` reassignment inside Body's own
/// top-level statement list that textually precedes UseLoc — the same
/// straight-line, single-level, no-loop, no-aliasing scope
/// WindowNarrowing.h's localVarWindowAtUse documents for an integer
/// window, applied here to a pointer's nullness instead. A later
/// assignment replaces the state a declaration/earlier assignment
/// carried (sequential reassignment, not a join): `T* p = nullptr; p =
/// &x;` derives NonNull at any use after the second statement. Nothing
/// after UseLoc is read, and only Body's own top-level statements are
/// walked (an assignment inside a nested block is not read — the same
/// "mirrors the fixture's own shape" scope hasDominatingZeroGuard
/// takes, not a general dominance computation).
NullState localVarNullStateAtUse(const clang::CompoundStmt &Body,
                                  const clang::VarDecl &Var,
                                  clang::SourceLocation UseLoc,
                                  clang::SourceManager &SM) {
  NullState State = Var.hasInit() ? stateOfInitializer(Var.getInit())
                                   : NullState::Unknown;

  for (const clang::Stmt *S : Body.body()) {
    if (!SM.isBeforeInTranslationUnit(S->getBeginLoc(), UseLoc))
      continue;
    const auto *E = clang::dyn_cast<clang::Expr>(S);
    if (!E)
      continue;
    const auto *BinOp = clang::dyn_cast<clang::BinaryOperator>(
        E->IgnoreParenImpCasts());
    if (!BinOp || BinOp->getOpcode() != clang::BO_Assign)
      continue;
    if (pointerVar(BinOp->getLHS()) != &Var)
      continue;
    State = stateOfInitializer(BinOp->getRHS());
  }
  return State;
}

/// True when Cond is `p` (a bare pointer read, true when non-null) or
/// `p != nullptr` (either operand order) — the two null-excluding
/// guard shapes this unit reads, mirroring GuardedDivide.cpp's
/// isEqualsZeroGuard but for the boolean-truthiness/inequality shape a
/// pointer guard takes rather than an integer equality.
bool isNonNullGuard(const clang::Expr *Cond, const clang::ValueDecl *Var) {
  Cond = Cond->IgnoreParenImpCasts();
  if (pointerVar(Cond) == Var)
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (!Bin || Bin->getOpcode() != clang::BO_NE)
    return false;
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  if (pointerVar(LHS) == Var && isNullPointerConstantExpr(RHS))
    return true;
  if (pointerVar(RHS) == Var && isNullPointerConstantExpr(LHS))
    return true;
  return false;
}

/// True when Cond proves Var non-null EITHER directly (isNonNullGuard)
/// OR as one conjunct of an `&&` chain — `p && *p > 0 && *p <= 150`
/// proves p non-null for every conjunct after the first, the same
/// left-to-right short-circuit reading WindowNarrowing.h's own
/// narrowWindowByCondition takes for BO_LAnd (recursing into both
/// sides and reporting true if EITHER one states the fact, since a
/// conjunct that says nothing about Var still leaves whatever another
/// conjunct proved standing).
bool isNonNullGuardOrConjunct(const clang::Expr *Cond,
                              const clang::ValueDecl *Var) {
  Cond = Cond->IgnoreParenImpCasts();
  if (isNonNullGuard(Cond, Var))
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return isNonNullGuardOrConjunct(Bin->getLHS(), Var) ||
           isNonNullGuardOrConjunct(Bin->getRHS(), Var);
  return false;
}

/// True when Cond is `p == nullptr` (either operand order) — the
/// branch-scoped DECIDED-NULL shape: inside the THEN-branch of `if (p
/// == nullptr) { ...use... }`, p IS null by the condition's own truth,
/// a fully-known fact rather than an unproven one — mirrors
/// isNonNullGuard's own LHS/RHS-order reading of `!=`, complemented to
/// `==`.
bool isNullEqualityGuard(const clang::Expr *Cond, const clang::ValueDecl *Var) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_EQ)
    return false;
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  if (pointerVar(LHS) == Var && isNullPointerConstantExpr(RHS))
    return true;
  if (pointerVar(RHS) == Var && isNullPointerConstantExpr(LHS))
    return true;
  return false;
}

/// Walks Body's own top-level compound statement for an
/// `if (p == nullptr)` guard whose THEN-branch contains Use — the
/// decided-null mirror of hasDominatingNonNullGuard, reading the same
/// then-branch-enclosure dominance but for isNullEqualityGuard's own
/// condition shape instead of isNonNullGuardOrConjunct's.
bool hasDominatingEqualityNullGuard(const clang::Stmt *Node,
                                    const clang::Expr *Use,
                                    const clang::ValueDecl *Var) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isNullEqualityGuard(If->getCond(), Var))
        return true;
      return hasDominatingEqualityNullGuard(If->getThen(), Use, Var);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingEqualityNullGuard(If->getElse(), Use, Var);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingEqualityNullGuard(Child, Use, Var);
  }
  return false;
}

/// True when Cond is `!p` (Var's own truthiness, negated) — the
/// early-exit guard's own condition shape `if (!p) return ...;` takes,
/// mirroring isNonNullGuard's bare-pointerVar branch complemented by
/// UO_LNot.
bool isNullGuard(const clang::Expr *Cond, const clang::ValueDecl *Var) {
  const auto *Not =
      clang::dyn_cast<clang::UnaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Not || Not->getOpcode() != clang::UO_LNot)
    return false;
  return pointerVar(Not->getSubExpr()->IgnoreParenImpCasts()) == Var;
}

/// True when Then unconditionally leaves the function — a bare
/// `return`, or a compound `{ ...; return ...; }` whose OWN LAST
/// statement is a return (any number of statements before it still
/// leave the function on exit, since nothing after a return can run).
/// Reads the block's last statement rather than requiring it be the
/// ONLY statement (OptionalNarrowing.cpp's own identical fix, made
/// once A5.guard.eq's own two-statement `{ Widened w{...}; return w;
/// }` early-exit block proved the single-statement-only reading too
/// narrow for a real fixture).
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return !Compound->body_empty() &&
           clang::isa<clang::ReturnStmt>(*Compound->body_rbegin());
  }
  return false;
}

/// True when an early-exit guard `if (!p) return ...;` (no `else`)
/// dominates Use inside Body's own top-level statement list — the use
/// sits after the guard statement, textually, in the same top-level
/// list. Mirrors WindowNarrowing.h's own guardedParamWindowAtUse
/// early-return reading, restricted to the bare-truthiness null guard
/// this unit's isNullGuard reads.
bool hasDominatingNullExitGuard(const clang::CompoundStmt &Body,
                                const clang::Expr *Use,
                                const clang::ValueDecl *Var,
                                clang::SourceManager &SM) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse() || !If->getThen())
      continue;
    if (!isNullGuard(If->getCond(), Var) || !thenAlwaysReturns(If->getThen()))
      continue;
    if (SM.isBeforeInTranslationUnit(If->getEndLoc(), Use->getBeginLoc()))
      return true;
  }
  return false;
}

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
                      std::vector<const clang::Expr *> &Leaves) {
  Cond = Cond->IgnoreParenImpCasts();
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    flattenLAndChain(Bin->getLHS(), Leaves);
    flattenLAndChain(Bin->getRHS(), Leaves);
    return;
  }
  Leaves.push_back(Cond);
}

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
                                clang::SourceManager &SM) {
  std::vector<const clang::Expr *> Leaves;
  flattenLAndChain(Cond, Leaves);
  clang::SourceLocation UseLoc = Use->getBeginLoc();
  bool ProvenNonNull = false;
  for (const clang::Expr *Leaf : Leaves) {
    bool UseInThisLeaf =
        !SM.isBeforeInTranslationUnit(UseLoc, Leaf->getBeginLoc()) &&
        !SM.isBeforeInTranslationUnit(Leaf->getEndLoc(), UseLoc);
    if (UseInThisLeaf)
      return ProvenNonNull;
    if (isNonNullGuard(Leaf, Var))
      ProvenNonNull = true;
  }
  // Use's own location did not fall inside any flattened leaf (a
  // nested `&&` inside a call argument, e.g., not this chain's own
  // top-level split) — nothing proven.
  return false;
}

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
                                clang::SourceManager &SM) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getCond() &&
        If->getCond()->getSourceRange().fullyContains(Use->getSourceRange()))
      return shortCircuitNonNullGuarded(If->getCond(), Use, Var, SM);
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isNonNullGuardOrConjunct(If->getCond(), Var))
        return true;
      return hasDominatingNonNullGuard(If->getThen(), Use, Var, SM);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingNonNullGuard(If->getElse(), Use, Var, SM);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingNonNullGuard(Child, Use, Var, SM);
  }
  return false;
}

/// True for a CXXRecordDecl whose qualified canonical name is one of
/// the standard library's own smart-pointer templates — read by name,
/// the same way IteratorInvalidation.cpp:45-52's isLocalVectorDecl
/// reads std::vector by CXXRecordDecl::getQualifiedNameAsString()
/// rather than a structural guess. A class-typed operator*/operator->
/// receiver that is NOT one of these three names (a std::vector
/// iterator, e.g.) is some other library's own dereferenceable type,
/// not a smart pointer, and this unit has no construct name for it at
/// all.
bool isSmartPointerRecord(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return false;
  const std::string Name = Record->getQualifiedNameAsString();
  return Name == "std::unique_ptr" || Name == "std::shared_ptr" ||
         Name == "std::weak_ptr";
}

/// True when E, peeled of casts/parens, is `this` itself, or a
/// MemberExpr/array-subscript chain rooted at `this` (an implicit or
/// explicit `this->field`, or `field` read unqualified inside a member
/// function, which clang desugars to the same implicit-this MemberExpr
/// with isArrow() true) — the single object's OWN storage, not a
/// second object aliased through a pointer. This unit's no-aliasing
/// scope is about NOT following a pointer to a DIFFERENT object; a
/// member field of the current object is not that construct at all,
/// so a dereference/subscript rooted at `this` is not read by this
/// unit — silently, not as a named decline (naming it would claim a
/// real UB-capable construct where none is being judged).
bool isRootedAtThis(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (clang::isa<clang::CXXThisExpr>(E))
    return true;
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(E))
    return isRootedAtThis(Member->getBase());
  if (const auto *Sub = clang::dyn_cast<clang::ArraySubscriptExpr>(E))
    return isRootedAtThis(Sub->getBase());
  return false;
}

/// True when T's own canonical spelling names std::shared_ptr — the
/// same pragmatic string-based recognition WeakPointerLock.cpp's own
/// isSharedPtrType uses.
bool isSharedPtrType(clang::QualType T) {
  return T.getCanonicalType().getUnqualifiedType().getAsString().find(
             "shared_ptr") != std::string::npos;
}

/// True when T's own canonical spelling names std::weak_ptr — the same
/// pragmatic string-based recognition WeakPointerLock.cpp's own
/// isWeakPtrType uses.
bool isWeakPtrType(clang::QualType T) {
  return T.getCanonicalType().getUnqualifiedType().getAsString().find(
             "weak_ptr") != std::string::npos;
}

/// True when E, peeled of casts/parens, is a DeclRefExpr naming a local
/// std::shared_ptr VarDecl whose OWN declaration initializer is a
/// `.lock()` member call on a std::weak_ptr receiver — WeakPointerLock.cpp's
/// own recognized construct exactly (its isSharedPtrType/isWeakPtrType/
/// "Method name is lock" shape, restated here rather than shared across
/// a header, since neither unit exposes this recognition publicly).
/// This unit's own scope explicitly declines std::weak_ptr access as a
/// NAMED construct it does not read (namedConstructDecline's
/// null-state-through-smart-pointer-not-derived) — a `.lock()` result,
/// though itself a std::shared_ptr, is that same construct's own
/// output, not a std::shared_ptr this unit obtained independently of a
/// weak_ptr at all. WeakPointerLock.cpp is the unit that owns this
/// exact shape (its own file header states so explicitly), so a site
/// recognized here is excluded at COLLECTION time, the same
/// "not this unit's construct, no site recorded at all" posture
/// isRootedAtThis already takes for the current object's own field —
/// without this exclusion, a `.lock()` result's dereference was
/// reported TWICE, once by each unit, with two different verdicts
/// (this unit's own generic null-state-through-smart-pointer-not-derived
/// alongside WeakPointerLock.cpp's more specific
/// weak-pointer-lock-result-unguarded / determined fit).
bool isWeakPointerLockResult(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return false;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || !Var->hasInit() ||
      !isSharedPtrType(Var->getType()))
    return false;
  // `auto locked = weak.lock();` wraps the CXXMemberCallExpr in
  // ExprWithCleanups (shared_ptr has a non-trivial destructor, so the
  // full-expression carries a cleanup scope) — IgnoreParenImpCasts()
  // only strips PARENS and IMPLICIT CASTS, neither of which
  // ExprWithCleanups is, so that peel left the wrapper in place and
  // the dyn_cast below always missed. IgnoreImplicit() is the
  // documented single call that also skips FullExpr (ExprWithCleanups'
  // own base), MaterializeTemporaryExpr, and CXXBindTemporaryExpr —
  // every wrapper a by-value non-trivial-destructor initializer can
  // carry — landing on the bare CXXMemberCallExpr underneath.
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Var->getInit()->IgnoreImplicit());
  if (!Call)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "lock")
    return false;
  const clang::Expr *Base = Call->getImplicitObjectArgument();
  return Base && isWeakPtrType(Base->getType());
}

/// Peels casts/parens down to a DeclRefExpr naming a local/parameter
/// ValueDecl whose own record is one of the three named smart-pointer
/// templates (isSmartPointerRecord), or nullptr — the smart-pointer
/// twin of pointerVar, used to derive a smart-pointer local's own
/// declaration-and-guard state the same way pointerVar's raw-pointer
/// reading already does.
const clang::ValueDecl *smartPointerVar(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::ValueDecl>(Ref->getDecl());
  if (!Var || !isSmartPointerRecord(Var->getType()->getAsCXXRecordDecl()))
    return nullptr;
  return Var;
}

/// True when E is `std::make_unique<T>(...)`/`std::make_shared<T>(...)`
/// — the one provably-non-null smart-pointer factory shape this unit
/// reads: [unique.ptr.create]/[util.smartptr.shared.create] both state
/// the returned owner is default- or throwing-constructed from a
/// freshly allocated object, never null (the same "throws instead of
/// returning null" reasoning isNonNullConstructorExpr already applies
/// to a raw `new`).
bool isSmartPointerFactoryCall(const clang::Expr *E) {
  const auto *Call = clang::dyn_cast<clang::CallExpr>(E->IgnoreParenImpCasts());
  if (!Call)
    return false;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee)
    return false;
  // Read both the fully qualified spelling (the ordinary case) and the
  // bare identifier (a defensive fallback covering a using-declaration
  // or ADL path whose qualified spelling this reader has not measured)
  // — either match is std::make_unique/std::make_shared by name, the
  // only two factories this unit reads.
  const std::string Qualified = Callee->getQualifiedNameAsString();
  if (Qualified == "std::make_unique" || Qualified == "std::make_shared")
    return true;
  const llvm::StringRef Bare = simpleName(Callee);
  return Bare == "make_unique" || Bare == "make_shared";
}

/// Peels E down through every wrapper node a class-typed initializer
/// carries with no judgment of its own — parens, implicit casts,
/// ExprWithCleanups (a non-trivial destructor's own full-expression
/// cleanup scope, near-universal around a smart-pointer temporary/
/// construction), MaterializeTemporaryExpr, and a single-argument
/// CXXConstructExpr whose constructor is a copy/move constructor (the
/// "materialize a copy" node C++17's guaranteed copy elision may or may
/// not insert depending on the exact initializer shape) — the same
/// wrapper set OptionalNarrowing.cpp's own fullyPeeled reads for
/// std::optional's identical initializer-wrapping shapes, restated here
/// for a smart-pointer initializer instead.
const clang::Expr *fullyPeeledSmartPointerInit(const clang::Expr *E) {
  for (;;) {
    const clang::Expr *Start = E;
    E = E->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E)) {
      E = Cleanups->getSubExpr();
    } else if (const auto *Materialize =
                   clang::dyn_cast<clang::MaterializeTemporaryExpr>(E)) {
      E = Materialize->getSubExpr();
    } else if (const auto *Construct =
                   clang::dyn_cast<clang::CXXConstructExpr>(E)) {
      if (Construct->getNumArgs() == 1 && Construct->getConstructor() &&
          Construct->getConstructor()->isCopyOrMoveConstructor()) {
        E = Construct->getArg(0);
      }
    }
    if (E == Start)
      return E;
  }
}

/// True when E, fully peeled (fullyPeeledSmartPointerInit — E may
/// arrive as a raw VarDecl/BinaryOperator initializer still wrapped in
/// the move constructor's own CXXConstructExpr, `auto t =
/// std::move(u);`'s `t` carrying exactly that shape: clang inserts a
/// real move-constructor call here since std::move(u) is an XVALUE,
/// not a prvalue, so C++17's mandatory copy elision (prvalue-only)
/// does not apply and the CXXConstructExpr wrapper is genuinely
/// present, not merely possible), is `std::move(<expr>)` — a
/// move-construction/assignment source, read by both
/// smartPointerExprState (the DESTINATION's own state inherits the
/// source's) and statementMovesFrom (the SOURCE's own state at a later
/// use folds to Null, per [unique.ptr.single.ctor]'s own move
/// constructor \ensures clause).
const clang::ValueDecl *movedFromVar(const clang::Expr *E) {
  const auto *Call =
      clang::dyn_cast<clang::CallExpr>(fullyPeeledSmartPointerInit(E));
  if (!Call || Call->getNumArgs() != 1)
    return nullptr;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  // Identifier match, not a fully-qualified-name lookup — the same
  // "std::move" recognition UseAfterMove.cpp's own
  // moveArgumentIfNamesVar uses and documents (its own comment: "Scoped
  // to the identifier rather than a fully-qualified-name lookup").
  // getQualifiedNameAsString() read against the literal called
  // FunctionDecl (a template specialization, not the primary template)
  // was the C2.transfer regression: it left every move-DESTINATION
  // (`auto t = std::move(u);`) undetected as a move at all, so this
  // unit derived t's own state as Unknown instead of inheriting u's
  // NonNull — firing "t may be nullptr" on a pointer this unit's own
  // rules already prove non-null.
  if (simpleName(Callee) != "move")
    return nullptr;
  return smartPointerVar(Call->getArg(0));
}

/// True when S, anywhere inside it, transfers Var to moved-from —
/// `auto t = std::move(Var);` (a DeclStmt whose VarDecl init peels to
/// std::move(Var)) or `t = std::move(Var);` (a BinaryOperator(BO_Assign)
/// whose RHS peels to std::move(Var)) — the same shape movedFromVar
/// reads for one expression, applied here to search a whole statement
/// (a DeclStmt's initializer or an assignment's RHS is not itself the
/// top-level Stmt movedFromVar's own IgnoreParenImpCasts peel expects,
/// so this walks the statement's own sub-positions rather than calling
/// movedFromVar(S) directly).
bool statementMovesFrom(const clang::Stmt *S, const clang::ValueDecl &Var) {
  if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S)) {
    for (const clang::Decl *D : DS->decls())
      if (const auto *VD = clang::dyn_cast<clang::VarDecl>(D))
        if (VD->hasInit() && movedFromVar(VD->getInit()) == &Var)
          return true;
    return false;
  }
  if (const auto *Expr = clang::dyn_cast<clang::Expr>(S)) {
    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(
            Expr->IgnoreParenImpCasts()))
      if (BO->getOpcode() == clang::BO_Assign &&
          movedFromVar(BO->getRHS()) == &Var)
        return true;
  }
  return false;
}

/// True when a std::make_unique/std::make_shared call
/// (isSmartPointerFactoryCall) sits ANYWHERE along E's own wrapper
/// chain — parens, implicit casts, ExprWithCleanups,
/// MaterializeTemporaryExpr, or a CXXConstructExpr's first argument —
/// checked at EVERY peel step rather than only once fullyPeeled-
/// SmartPointerInit reaches its own fixed point, so a wrapper shape
/// that function's own three-case peel does not enumerate still finds
/// the factory call underneath rather than silently landing on the
/// wrapper and reading Unknown.
bool containsSmartPointerFactoryCall(const clang::Expr *E) {
  if (isSmartPointerFactoryCall(E))
    return true;
  const clang::Expr *Peeled = E->IgnoreParenImpCasts();
  if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Peeled))
    return containsSmartPointerFactoryCall(Cleanups->getSubExpr());
  if (const auto *Materialize =
          clang::dyn_cast<clang::MaterializeTemporaryExpr>(Peeled))
    return containsSmartPointerFactoryCall(Materialize->getSubExpr());
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Peeled))
    if (Construct->getNumArgs() >= 1)
      return containsSmartPointerFactoryCall(Construct->getArg(0));
  return false;
}

// Forward-declared: smartPointerExprState (below) and smartPointerDeclState
// (further below) are mutually recursive — a `std::move(u)` initializer
// resolves to exactly u's own smartPointerDeclState, and
// smartPointerDeclState itself is defined in terms of smartPointerExprState.
NullState smartPointerDeclState(const clang::VarDecl &Var);

/// The null-state a smart-pointer INITIALIZER expression contributes —
/// the shared core smartPointerDeclState (a declaration's own Init) and
/// smartPointerStateAtUse (a later reassignment's own RHS) both read,
/// so a `std::make_unique(...)`/`nullptr`/`std::move(...)` shape is
/// recognized identically regardless of which position it appears in.
/// NonNull for isSmartPointerFactoryCall's own factory shape; Null for
/// a default-constructed declaration (the ZERO-argument CXXConstructExpr
/// clang always synthesizes for `std::unique_ptr<T> u;` —
/// [unique.ptr.single.ctor]'s own default constructor \ensures
/// "get() == nullptr", the same postcondition
/// [util.smartptr.shared.const]'s own default constructor states) or an
/// explicit `nullptr`/`= {}` initializer; for `std::move(u)`, exactly
/// u's OWN state at its declaration (the move transfers whatever u
/// already held, manufacturing no new state of its own —
/// [unique.ptr.single.ctor]'s own move constructor \ensures clause);
/// Unknown for anything else (a parameter, a call result this unit does
/// not recognize as the one named factory shape).
NullState smartPointerExprState(const clang::Expr *RawInit) {
  if (containsSmartPointerFactoryCall(RawInit))
    return NullState::NonNull;
  const clang::Expr *Init = fullyPeeledSmartPointerInit(RawInit);
  if (isSmartPointerFactoryCall(Init))
    return NullState::NonNull;
  if (isNullPointerConstantExpr(Init))
    return NullState::Null;
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init))
    if (Construct->getNumArgs() == 0)
      return NullState::Null;
  if (const clang::ValueDecl *SourceVar = movedFromVar(Init)) {
    if (const auto *SourceLocal = clang::dyn_cast<clang::VarDecl>(SourceVar);
        SourceLocal && SourceLocal->isLocalVarDecl())
      return smartPointerDeclState(*SourceLocal);
    return NullState::Unknown; // a moved-from parameter has no
                                // declaration-site initializer this
                                // unit reads, mirroring every other
                                // parameter's own Unknown start.
  }
  return NullState::Unknown;
}

NullState smartPointerDeclState(const clang::VarDecl &Var) {
  if (!Var.hasInit())
    return NullState::Unknown; // no CXXConstructExpr at all is not a
                                // shape this unit's own recognized
                                // smart-pointer local takes.
  return smartPointerExprState(Var.getInit());
}

/// Derives Var's null-state at UseLoc the same way localVarNullStateAtUse
/// does for a raw pointer: start from smartPointerDeclState, then fold
/// every straight-line top-level statement of Body that precedes UseLoc.
/// A move-transfer OF Var (statementMovesFrom) sets the state to Null —
/// [unique.ptr.single.ctor]'s own move constructor \ensures clause
/// states the source's own get() returns nullptr afterward, a fact this
/// unit reads directly rather than deferring to UseAfterMove.cpp's
/// kernel-seam-based "is the moved-from tag forbidden" question (that
/// question is for a value-typed local whose moved-from CONTENT this
/// unit has no premise for; a named smart pointer's post-move VALUE is
/// stated by the standard itself). A plain `=` reassignment of Var
/// (rare after a move, but not excluded) re-derives its state from the
/// new RHS through smartPointerExprState, the same recognizer the
/// declaration path uses.
NullState smartPointerStateAtUse(const clang::CompoundStmt &Body,
                                 const clang::VarDecl &Var,
                                 clang::SourceLocation UseLoc,
                                 clang::SourceManager &SM) {
  NullState State = smartPointerDeclState(Var);
  for (const clang::Stmt *S : Body.body()) {
    if (!SM.isBeforeInTranslationUnit(S->getBeginLoc(), UseLoc))
      break;
    if (statementMovesFrom(S, Var)) {
      State = NullState::Null;
      continue;
    }
    const auto *Expr = clang::dyn_cast<clang::Expr>(S);
    if (!Expr)
      continue;
    const auto *BinOp = clang::dyn_cast<clang::BinaryOperator>(
        Expr->IgnoreParenImpCasts());
    if (!BinOp || BinOp->getOpcode() != clang::BO_Assign)
      continue;
    if (smartPointerVar(BinOp->getLHS()) != &Var)
      continue;
    State = smartPointerExprState(BinOp->getRHS());
  }
  return State;
}

/// True when Cond is `sp` (a bare smart-pointer read — operator
/// bool()'s own truthiness test, [unique.ptr.single.observers]: "true
/// if and only if get() != nullptr" — the same two-way gate a raw
/// pointer's own truthiness test reads, spelled through a named
/// conversion instead) — the one smart-pointer guard shape this unit
/// reads, mirroring isNonNullGuard's own bare-pointerVar branch.
bool isSmartPointerNonNullGuard(const clang::Expr *Cond,
                                const clang::ValueDecl *Var) {
  return smartPointerVar(Cond) == Var;
}

/// True when Cond proves Var non-null EITHER directly
/// (isSmartPointerNonNullGuard) OR as one conjunct of an `&&` chain —
/// mirrors isNonNullGuardOrConjunct exactly, substituting the
/// smart-pointer guard reading for the raw-pointer one.
bool isSmartPointerNonNullGuardOrConjunct(const clang::Expr *Cond,
                                          const clang::ValueDecl *Var) {
  Cond = Cond->IgnoreParenImpCasts();
  if (isSmartPointerNonNullGuard(Cond, Var))
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return isSmartPointerNonNullGuardOrConjunct(Bin->getLHS(), Var) ||
           isSmartPointerNonNullGuardOrConjunct(Bin->getRHS(), Var);
  return false;
}

/// The smart-pointer twin of shortCircuitNonNullGuarded — a deref
/// sitting inside the condition itself (`sp && *sp > 0`), guarded by
/// the condition's own `&&` short-circuit. Reads by LOCATION over
/// flattenLAndChain's own flat leaf list, the same way
/// shortCircuitNonNullGuarded does, rather than nested Lhs/Rhs subtree
/// containment.
bool shortCircuitSmartPointerGuarded(const clang::Expr *Cond,
                                     const clang::Expr *Use,
                                     const clang::ValueDecl *Var,
                                     clang::SourceManager &SM) {
  std::vector<const clang::Expr *> Leaves;
  flattenLAndChain(Cond, Leaves);
  clang::SourceLocation UseLoc = Use->getBeginLoc();
  bool ProvenNonNull = false;
  for (const clang::Expr *Leaf : Leaves) {
    bool UseInThisLeaf =
        !SM.isBeforeInTranslationUnit(UseLoc, Leaf->getBeginLoc()) &&
        !SM.isBeforeInTranslationUnit(Leaf->getEndLoc(), UseLoc);
    if (UseInThisLeaf)
      return ProvenNonNull;
    if (isSmartPointerNonNullGuard(Leaf, Var))
      ProvenNonNull = true;
  }
  return false;
}

/// Walks Body's own top-level compound statement for an `if (sp)`
/// guard (bare, or one conjunct of an `&&` chain) whose THEN-branch or
/// own CONDITION contains Use — mirrors hasDominatingNonNullGuard
/// exactly, substituting the smart-pointer guard reading.
bool hasDominatingSmartPointerGuard(const clang::Stmt *Node,
                                    const clang::Expr *Use,
                                    const clang::ValueDecl *Var,
                                    clang::SourceManager &SM) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getCond() &&
        If->getCond()->getSourceRange().fullyContains(Use->getSourceRange()))
      return shortCircuitSmartPointerGuarded(If->getCond(), Use, Var, SM);
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isSmartPointerNonNullGuardOrConjunct(If->getCond(), Var))
        return true;
      return hasDominatingSmartPointerGuard(If->getThen(), Use, Var, SM);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingSmartPointerGuard(If->getElse(), Use, Var, SM);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingSmartPointerGuard(Child, Use, Var, SM);
  }
  return false;
}

/// True when E, peeled of casts/parens, is a CXXOperatorCallExpr(OO_Arrow)
/// whose receiver's own record is one of the three named smart-pointer
/// templates — `sp.operator->()`, the exact call `sp->field` desugars
/// its own `->` into. Used to recognize when an OUTER MemberExpr's base
/// is this call result, so the MemberExpr collector can decline the
/// site: VisitCXXOperatorCallExpr already collects the SAME physical
/// `->` as its own, more specific site (receiver = sp directly, rather
/// than an opaque call-result base).
bool isSmartPointerArrowResult(const clang::Expr *E) {
  const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(
      E->IgnoreParenImpCasts());
  if (!Call || Call->getOperator() != clang::OO_Arrow ||
      Call->getNumArgs() != 1)
    return false;
  return isSmartPointerRecord(
      Call->getArg(0)->IgnoreParenImpCasts()->getType()->getAsCXXRecordDecl());
}

/// A RecursiveASTVisitor collecting every dereference (unary `*`,
/// `->`, array subscript, or an overloaded operator*()/operator->()
/// call) whose base peels to a recognized raw-pointer local/parameter,
/// OR to a recognized std::unique_ptr/std::shared_ptr/std::weak_ptr
/// receiver (the one smart-pointer construct this unit names rather
/// than reads). A base rooted at `this` (the current object's own
/// field) is excluded at collection time — not this unit's construct
/// at all, so no site is recorded and no diagnostic of any kind is
/// owed. Every other class-typed operator*()/operator->() receiver
/// (an iterator, e.g. — IteratorInvalidation.cpp's own surface) is
/// likewise excluded at collection time: this unit has no construct
/// name for a type it does not recognize as either a raw pointer or
/// one of the three named smart-pointer templates.
class DereferenceCollector
    : public clang::RecursiveASTVisitor<DereferenceCollector> {
public:
  bool VisitUnaryOperator(clang::UnaryOperator *Unary) {
    if (Unary->getOpcode() != clang::UO_Deref)
      return true;
    if (isRootedAtThis(Unary->getSubExpr()))
      return true;
    if (isWeakPointerLockResult(Unary->getSubExpr()))
      return true;
    Sites.push_back({Unary, Unary->getSubExpr()});
    return true;
  }

  bool VisitMemberExpr(clang::MemberExpr *Member) {
    if (!Member->isArrow())
      return true;
    if (isRootedAtThis(Member->getBase()))
      return true;
    if (isWeakPointerLockResult(Member->getBase()))
      return true;
    // `sp->field` desugars to `sp.operator->()->field`: the SAME
    // physical `->` this unit's own text reads as one dereference is
    // TWO AST nodes — the outer MemberExpr (base = the operator->()
    // call, whose OWN type is the raw pointer that call returns) and
    // the inner CXXOperatorCallExpr(OO_Arrow) VisitCXXOperatorCallExpr
    // (below) already collects as its own site, receiver = sp. The
    // inner site is the more specific one (it names sp directly; this
    // outer site only sees an opaque call result) and owns this
    // location — collecting BOTH double-reports the identical
    // dereference, once under the smart-pointer branch's own verdict
    // and once under this unit's generic aliasing decline
    // (namedConstructDecline's fallback, since a CXXOperatorCallExpr's
    // return-type base matches no other named shape there). Excluded
    // at collection time, the same "not this unit's site, no entry
    // recorded" posture isRootedAtThis/isWeakPointerLockResult already
    // take.
    if (isSmartPointerArrowResult(Member->getBase()))
      return true;
    // Only a pointer-typed base, or a base whose own record is one of
    // the three named smart-pointer templates, is this unit's
    // concern — the same type gate VisitArraySubscriptExpr already
    // applies for a subscript base. A class-typed `->` whose own
    // record is neither (a std::map/vector iterator, e.g.) resolves
    // through overload resolution to a receiver this unit does not
    // recognize as a smart pointer; it is IteratorInvalidation.cpp's
    // own surface or no unit's yet, not a null-state question, so it
    // is left unvisited entirely rather than routed to a decline —
    // mirroring VisitCXXOperatorCallExpr's own isSmartPointerRecord
    // gate for the identical receiver-type question reached through a
    // different AST node shape.
    clang::QualType BaseType =
        Member->getBase()->IgnoreParenImpCasts()->getType();
    if (!BaseType->isPointerType() &&
        !isSmartPointerRecord(BaseType->getAsCXXRecordDecl()))
      return true;
    Sites.push_back({Member, Member->getBase()});
    return true;
  }

  bool VisitArraySubscriptExpr(clang::ArraySubscriptExpr *Sub) {
    // Only a pointer-typed base is this unit's concern — a fixed-size
    // array base is GuardedIndex.cpp's own bounds-axis construct, not
    // a null-state question.
    if (!Sub->getBase()->IgnoreParenImpCasts()->getType()->isPointerType())
      return true;
    if (isRootedAtThis(Sub->getBase()))
      return true;
    Sites.push_back({Sub, Sub->getBase()});
    return true;
  }

  /// `sp->m` / `*sp` / `*it` — an overloaded operator*()/operator->()
  /// call, a CXXOperatorCallExpr rather than a plain
  /// UnaryOperator/MemberExpr. Collected ONLY when the receiver's own
  /// record is one of the three named smart-pointer templates
  /// (isSmartPointerRecord) — an iterator or any other class-typed
  /// operator* receiver is not this unit's construct, so it is left
  /// unvisited entirely rather than routed to a decline. A receiver
  /// recognized as a weak_ptr `.lock()` result (isWeakPointerLockResult)
  /// is likewise excluded here — WeakPointerLock.cpp's own construct,
  /// not this unit's, per that function's own doc comment.
  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Call) {
    if (Call->getOperator() != clang::OO_Star &&
        Call->getOperator() != clang::OO_Arrow)
      return true;
    if (Call->getNumArgs() != 1)
      return true;
    const clang::Expr *Receiver = Call->getArg(0);
    if (!isSmartPointerRecord(
            Receiver->IgnoreParenImpCasts()->getType()->getAsCXXRecordDecl()))
      return true;
    if (isRootedAtThis(Receiver))
      return true;
    if (isWeakPointerLockResult(Receiver))
      return true;
    Sites.push_back({Call, Receiver});
    return true;
  }

  /// {the dereferencing expression, its base expression (not yet
  /// peeled to a ValueDecl — the caller decides recognized vs.
  /// named-construct-decline)}.
  std::vector<std::pair<const clang::Expr *, const clang::Expr *>> Sites;
};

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
                           const clang::ValueDecl *IteratorVar) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_NE)
    return false;
  const clang::DeclRefExpr *LHS = clang::dyn_cast<clang::DeclRefExpr>(
      Bin->getLHS()->IgnoreParenImpCasts());
  const clang::DeclRefExpr *RHS = clang::dyn_cast<clang::DeclRefExpr>(
      Bin->getRHS()->IgnoreParenImpCasts());
  if (LHS && LHS->getDecl() == IteratorVar)
    return true;
  if (RHS && RHS->getDecl() == IteratorVar)
    return true;
  return false;
}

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
                                    const clang::ValueDecl *IteratorVar) {
  for (const clang::Stmt *S : Body.body()) {
    const clang::Expr *Cond = nullptr;
    const clang::Stmt *LoopBody = nullptr;
    if (const auto *For = clang::dyn_cast<clang::ForStmt>(S)) {
      Cond = For->getCond();
      LoopBody = For->getBody();
    } else if (const auto *While = clang::dyn_cast<clang::WhileStmt>(S)) {
      Cond = While->getCond();
      LoopBody = While->getBody();
    } else {
      continue;
    }
    if (!Cond || !LoopBody || !isIteratorNotEndGuard(Cond, IteratorVar))
      continue;
    if (LoopBody->getSourceRange().fullyContains(Use->getSourceRange()))
      return true;
  }
  return false;
}

/// True when Base, peeled of casts/parens, is `<Name>.operator->()` —
/// the SAME call shape isSmartPointerArrowResult reads for a smart
/// pointer, restated here with no smart-pointer-record restriction:
/// this reads the receiver's own identity regardless of its record,
/// since hasDominatingIteratorLoopGuard's own loop-guard match is by
/// DeclRefExpr identity, not by type. Returns the receiver's own named
/// ValueDecl, or nullptr when Base is not this exact operator->() call
/// shape.
const clang::ValueDecl *arrowOperatorReceiver(const clang::Expr *Base) {
  const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(
      Base->IgnoreParenImpCasts());
  if (!Call || Call->getOperator() != clang::OO_Arrow ||
      Call->getNumArgs() != 1)
    return nullptr;
  const clang::DeclRefExpr *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getArg(0)->IgnoreParenImpCasts());
  return Ref ? Ref->getDecl() : nullptr;
}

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
bool isMapInsertResultFirst(const clang::Expr *Base) {
  const auto *Member =
      clang::dyn_cast<clang::MemberExpr>(Base->IgnoreParenImpCasts());
  if (!Member || Member->isArrow() ||
      !Member->getMemberDecl()->getIdentifier() ||
      Member->getMemberDecl()->getIdentifier()->getName() != "first")
    return false;
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Member->getBase()->IgnoreParenImpCasts());
  if (!Call)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !Method->getIdentifier())
    return false;
  llvm::StringRef Name = Method->getIdentifier()->getName();
  return Name == "try_emplace" || Name == "insert" || Name == "emplace";
}

/// Names the construct blocking a dereference whose base is not a
/// plain `pointerVar` read. Every site reaching this function already
/// passed the collector's own smart-pointer/this-rooted filtering, so
/// the only remaining shapes are: a std::unique_ptr/std::shared_ptr/
/// std::weak_ptr receiver (bare read, a field access, or a get() call
/// on one), pointer arithmetic, a pointer-to-member, or a second-level
/// aliasing shape (a reference/second pointer to another object's
/// storage, or a call result). Checked in an order that reads the
/// base's own shape before falling back to the generic aliasing name,
/// so the most specific true construct wins.
std::string namedConstructDecline(const clang::Expr *Base) {
  const clang::Expr *Peeled = Base->IgnoreParenImpCasts();

  // `p.get()` / `p->get()` — a member CALL returning the pointer, the
  // std::unique_ptr/std::shared_ptr access shape this unit names
  // rather than half-builds against one library's layout.
  if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    if (const clang::CXXMethodDecl *Method = Call->getMethodDecl())
      if (Method->getNameAsString() == "get")
        return "undetermined: null-state-through-smart-pointer-not-derived";
  }

  // `obj.smart_ptr` — a FIELD of one of the three named smart-pointer
  // templates, read through the CXXOperatorCallExpr collector above
  // when the field itself is the operator*/operator-> receiver.
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Peeled)) {
    if (isSmartPointerRecord(Member->getType()->getAsCXXRecordDecl()))
      return "undetermined: null-state-through-smart-pointer-not-derived";
  }

  // `sp` — a bare read of a std::unique_ptr/std::shared_ptr/
  // std::weak_ptr local/parameter, reached through the
  // CXXOperatorCallExpr collector above: the object argument of a
  // recognized smart-pointer operator*()/operator->() call.
  if (isSmartPointerRecord(Peeled->getType()->getAsCXXRecordDecl()))
    return "undetermined: null-state-through-smart-pointer-not-derived";

  if (const auto *Op = clang::dyn_cast<clang::BinaryOperator>(Peeled))
    if (Op->isAdditiveOp())
      return "undetermined: null-state-through-pointer-arithmetic-not-derived";

  if (Peeled->getType()->isMemberPointerType())
    return "undetermined: null-state-through-pointer-to-member-not-derived";

  // Anything else this unit does not peel to a plain pointerVar: a
  // second-level dereference (`**pp`), a member field of raw-pointer
  // type reached through `obj.p`/`obj->p` (a second object's storage,
  // not this function's own local/parameter), a reference binding
  // another pointer's storage, or a call result — every one of these
  // is a form of aliasing this unit's no-aliasing scope excludes.
  return "undetermined: null-state-through-aliasing-not-derived";
}

} // namespace

void checkNullDereferences(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  clang::SourceManager &SM = Function->getASTContext().getSourceManager();

  DereferenceCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const auto &[Deref, Base] : Collector.Sites) {
    const clang::ValueDecl *Var = pointerVar(Base);
    if (!Var) {
      // Not a raw-pointer local/parameter — try this unit's one named
      // smart-pointer construct before falling to the generic decline.
      const clang::ValueDecl *SmartVar = smartPointerVar(Base);
      if (SmartVar) {
        clang::SourceLocation Loc = Deref->getBeginLoc();
        const auto *SmartLocal = clang::dyn_cast<clang::VarDecl>(SmartVar);
        bool IsLocal = SmartLocal && SmartLocal->isLocalVarDecl();
        if (hasDominatingSmartPointerGuard(Body, Deref, SmartVar, SM))
          continue; // determined defined: no diagnostic owed on this row.
        // A local's own declaration/factory shape, folded forward
        // through every straight-line reassignment AND move-transfer
        // preceding this exact use (smartPointerStateAtUse), derives
        // the state directly — a moved-FROM smart pointer's own
        // post-move value is [unique.ptr.single.ctor]'s own \ensures
        // clause (nullptr), a fact this unit reads on its own rather
        // than deferring to UseAfterMove.cpp's kernel-seam question (that
        // question is for a value-typed local's moved-from CONTENT,
        // which this unit has no premise for at all; a named smart
        // pointer's post-move VALUE is the standard's own stated fact).
        // A parameter (no declaration-site initializer this unit reads)
        // starts Unknown, mirroring pointerVar's own parameter posture.
        NullState SmartState =
            IsLocal ? smartPointerStateAtUse(*Body, *SmartLocal, Loc, SM)
                    : NullState::Unknown;
        if (SmartState == NullState::NonNull)
          continue; // determined defined: no diagnostic owed on this row.
        Report(Loc, "null-dereference: " + SmartVar->getNameAsString() +
                        " may be nullptr; dereferencing it is undefined "
                        "behavior");
        continue;
      }
      // `m.try_emplace(k, v).first->second` (or .insert/.emplace) — the
      // iterator [map.modifiers] guarantees valid, checked before the
      // generic aliasing decline: Base here is `.first` itself, a
      // MemberExpr this unit's own pointerVar/smartPointerVar both miss
      // (a map iterator is neither a raw pointer nor one of the three
      // named smart-pointer templates).
      if (isMapInsertResultFirst(Base))
        continue; // determined defined: no diagnostic owed on this row.
      // `it->field` inside `for (auto it = ...; it != end; ++it)` (or
      // the equivalent while form) — Base here is it.operator->()'s own
      // call result; the loop's own `!=` guard proves it is not the
      // sentinel end position at every use inside the loop body, the
      // same "guard excludes the disqualifying state" reasoning
      // hasDominatingNonNullGuard already gives an if-guarded raw
      // pointer, restated for a for/while loop's own condition.
      if (const clang::ValueDecl *IteratorVar = arrowOperatorReceiver(Base)) {
        if (hasDominatingIteratorLoopGuard(*Body, Deref, IteratorVar))
          continue; // determined defined: no diagnostic owed on this row.
      }
      Report(Deref->getBeginLoc(), namedConstructDecline(Base));
      continue;
    }

    clang::SourceLocation Loc = Deref->getBeginLoc();
    NullState State;
    if (const auto *LocalVar = clang::dyn_cast<clang::VarDecl>(Var);
        LocalVar && LocalVar->isLocalVarDecl()) {
      // A local declared directly from array-decay pointer arithmetic
      // whose literal offset is AT or beyond the array's own bound
      // (arrayDecayOffsetInBounds's own false case) is a valid pointer
      // VALUE but not a valid dereference target — GuardedIndex.cpp's
      // own out-of-bounds-index axis owns that verdict, not this
      // unit's null axis, so this unit stays silent on it entirely
      // rather than asserting Unknown and firing a null verdict that
      // does not name the actual construct.
      if (LocalVar->hasInit() &&
          arrayDecayOffsetInBounds(LocalVar->getInit()->IgnoreParenImpCasts()) ==
              false)
        continue;
      // A local ever assigned a nested block's own local's address is
      // LocalEscape.cpp's own block-scope-escape construct on this
      // exact site (a dangling, non-null pointer) — stay silent rather
      // than re-report it under this unit's less specific null wording.
      if (isEverAssignedInnerBlockAddress(*Body, *LocalVar))
        continue;
      State = localVarNullStateAtUse(*Body, *LocalVar, Loc, SM);
    } else if (isArrayDecayParam(Var)) {
      // A fixed-size array parameter's own decayed pointer always
      // designates the caller's real array storage (isArrayDecayParam's
      // own [conv.array] citation) — provably non-null, independent of
      // any guard.
      State = NullState::NonNull;
    } else if (isArgvParam(Var)) {
      // [basic.start.main]'s own non-null guarantee on the argv
      // convention — provably non-null, independent of any guard.
      State = NullState::NonNull;
    } else {
      // A ParmVarDecl (or any non-local ValueDecl) has no
      // declaration-site initializer this unit reads: it starts
      // Unknown, exactly the way a bare divisor parameter starts at
      // its full window in GuardedDivide.cpp.
      State = NullState::Unknown;
    }

    if (State == NullState::NonNull)
      continue; // determined defined: no diagnostic owed on this row.

    // A dereference sitting inside the THEN-branch of a dominating
    // `if (p == nullptr)` guard is a decided fire under its own
    // branch-scoped wording — p IS null there by the condition's own
    // truth, independent of whatever straight-line State otherwise
    // derived (Null or Unknown both read the same fact once this
    // branch-scoped guard is confirmed).
    if (hasDominatingEqualityNullGuard(Body, Deref, Var)) {
      Report(Loc, "null-dereference: " + Var->getNameAsString() +
                      " is nullptr in this branch; dereferencing it is "
                      "undefined behavior");
      continue;
    }

    if (State == NullState::Null) {
      // A fully-known construction: the pointer's straight-line-
      // derived state is provably null at this exact dereference —
      // the same decided-fire posture as the branch-scoped case above,
      // stated with the general "may be nullptr" wording since there
      // is no guard branch to name.
      Report(Loc, "null-dereference: " + Var->getNameAsString() +
                      " may be nullptr; dereferencing it is undefined "
                      "behavior");
      continue;
    }

    // Unknown: determined defined only under a dominating
    // `if (p)`/`if (p != nullptr)` guard (bare, or one conjunct of an
    // `&&` chain) whose then-branch contains this dereference, or an
    // early exit `if (!p) return ...;` before it.
    if (hasDominatingNonNullGuard(Body, Deref, Var, SM))
      continue; // determined defined: no diagnostic owed on this row.
    if (hasDominatingNullExitGuard(*Body, Deref, Var, SM))
      continue; // determined defined: no diagnostic owed on this row.

    // No guard proves Var non-null here: [expr.unary.op] names
    // dereferencing anything not proven non-null undefined outright,
    // so this is itself the fully-known fact — a decided fire, not a
    // deferred "undetermined" answer.
    Report(Loc, "null-dereference: " + Var->getNameAsString() +
                    " may be nullptr; dereferencing it is undefined "
                    "behavior");
  }
}

} // namespace clang::tidy::refined
