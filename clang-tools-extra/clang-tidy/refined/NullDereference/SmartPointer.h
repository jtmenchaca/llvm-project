//
// std::unique_ptr / std::shared_ptr / std::weak_ptr recognition, state
// derivation (including move-from), and dominating smart-pointer
// truthiness guards.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_SMARTPOINTER_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_SMARTPOINTER_H

#include "NullDereference/State.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"
#include <optional>

namespace clang::tidy::refined {
namespace null_dereference {

/// True for a CXXRecordDecl whose qualified canonical name is one of
/// the standard library's own smart-pointer templates — read by name,
/// the same way IteratorInvalidation.cpp:45-52's isLocalVectorDecl
/// reads std::vector by CXXRecordDecl::getQualifiedNameAsString()
/// rather than a structural guess. A class-typed operator*/operator->
/// receiver that is NOT one of these three names (a std::vector
/// iterator, e.g.) is some other library's own dereferenceable type,
/// not a smart pointer, and this unit has no construct name for it at
/// all.
bool isSmartPointerRecord(const clang::CXXRecordDecl *Record);

/// True when T's own canonical spelling names std::shared_ptr — the
/// same pragmatic string-based recognition WeakPointerLock.cpp's own
/// isSharedPtrType uses.
bool isSharedPtrType(clang::QualType T);

/// True when T's own canonical spelling names std::weak_ptr — the same
/// pragmatic string-based recognition WeakPointerLock.cpp's own
/// isWeakPtrType uses.
bool isWeakPtrType(clang::QualType T);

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
bool isWeakPointerLockResult(const clang::Expr *E);

/// Peels casts/parens down to a DeclRefExpr naming a local/parameter
/// ValueDecl whose own record is one of the three named smart-pointer
/// templates (isSmartPointerRecord), or nullptr — the smart-pointer
/// twin of pointerVar, used to derive a smart-pointer local's own
/// declaration-and-guard state the same way pointerVar's raw-pointer
/// reading already does.
const clang::ValueDecl *smartPointerVar(const clang::Expr *E);

/// True when E is `std::make_unique<T>(...)`/`std::make_shared<T>(...)`
/// — the one provably-non-null smart-pointer factory shape this unit
/// reads: [unique.ptr.create]/[util.smartptr.shared.create] both state
/// the returned owner is default- or throwing-constructed from a
/// freshly allocated object, never null (the same "throws instead of
/// returning null" reasoning isNonNullConstructorExpr already applies
/// to a raw `new`).
bool isSmartPointerFactoryCall(const clang::Expr *E);

/// True when E is an ELEMENT read of a sequence — `c[0]`, `c.at(0)`,
/// `c.front()`, `c.back()` — whose construction places a
/// std::make_shared/std::make_unique call at EVERY position. Both
/// factory clauses ([util.smartptr.shared.create],
/// [unique.ptr.create]) state the returned owner as freshly allocated
/// and never null, so no position of such a container holds a null
/// handle and the element read here is non-null.
///
/// Walks through a COPY construction (`std::vector<...> copy(outer)`) to
/// the braced list underneath: [class.copy.ctor]'s memberwise copy
/// carries the same handles, so a copy's elements are non-null exactly
/// when the original's are.
///
/// smartPointerVar cannot answer this: it requires a NAME, and an
/// element read is not one, so every such dereference reached the
/// generic aliasing decline with no state derived.
bool smartPointerElementIsFactoryConstructed(const clang::Expr *E);

/// Peels E down through every wrapper node a class-typed initializer
/// carries with no judgment of its own — parens, implicit casts,
/// ExprWithCleanups (a non-trivial destructor's own full-expression
/// cleanup scope, near-universal around a smart-pointer temporary/
/// construction), CXXBindTemporaryExpr (the node marking that same
/// temporary as needing its destructor run — present whenever the
/// factory call's OWN argument builds a temporary, e.g.
/// `std::make_unique<Holder>(Holder{seed})`, and neither a Paren nor a
/// CastExpr, so IgnoreParenImpCasts leaves it in place),
/// MaterializeTemporaryExpr, and a single-argument
/// CXXConstructExpr whose constructor is a copy/move constructor (the
/// "materialize a copy" node C++17's guaranteed copy elision may or may
/// not insert depending on the exact initializer shape) — the same
/// wrapper set OptionalNarrowing.cpp's own fullyPeeled reads for
/// std::optional's identical initializer-wrapping shapes, restated here
/// for a smart-pointer initializer instead.
const clang::Expr *fullyPeeledSmartPointerInit(const clang::Expr *E);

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
const clang::ValueDecl *movedFromVar(const clang::Expr *E);

/// True when S, anywhere inside it, transfers Var to moved-from —
/// `auto t = std::move(Var);` (a DeclStmt whose VarDecl init peels to
/// std::move(Var)) or `t = std::move(Var);` (a BinaryOperator(BO_Assign)
/// whose RHS peels to std::move(Var)) — the same shape movedFromVar
/// reads for one expression, applied here to search a whole statement
/// (a DeclStmt's initializer or an assignment's RHS is not itself the
/// top-level Stmt movedFromVar's own IgnoreParenImpCasts peel expects,
/// so this walks the statement's own sub-positions rather than calling
/// movedFromVar(S) directly).
bool statementMovesFrom(const clang::Stmt *S, const clang::ValueDecl &Var);

/// True when a std::make_unique/std::make_shared call
/// (isSmartPointerFactoryCall) sits ANYWHERE along E's own wrapper
/// chain — parens, implicit casts, ExprWithCleanups,
/// CXXBindTemporaryExpr, MaterializeTemporaryExpr, or a
/// CXXConstructExpr's first argument —
/// checked at EVERY peel step rather than only once fullyPeeled-
/// SmartPointerInit reaches its own fixed point, so a wrapper shape
/// that function's own three-case peel does not enumerate still finds
/// the factory call underneath rather than silently landing on the
/// wrapper and reading Unknown.
bool containsSmartPointerFactoryCall(const clang::Expr *E);

/// The null-state a smart-pointer INITIALIZER expression contributes —
/// the shared core smartPointerDeclState (a declaration's own Init) and
/// smartPointerStateAtUse (a later reassignment's own RHS) both read,
/// so a `std::make_unique(...)`/`nullptr`/`std::move(...)` shape is
/// recognized identically regardless of which position it appears in.
NullState smartPointerExprState(const clang::Expr *RawInit);

NullState smartPointerDeclState(const clang::VarDecl &Var);

/// smartPointerStateAtUse's own result: the null-state itself, plus —
/// when that state is Null AND its most recent cause was a move
/// transfer rather than a declaration/reassignment shape — the move
/// statement's own location. A later reassignment (the "rare after a
/// move, but not excluded" arm below) clears MovedFromLoc the same way
/// it overwrites State, so a moved-from-then-reassigned pointer never
/// carries a stale move location into a diagnostic about its NEW
/// (reassigned) null-state.
struct SmartPointerState {
  NullState State;
  std::optional<clang::SourceLocation> MovedFromLoc;
};

/// Derives Var's null-state at UseLoc the same way localVarNullStateAtUse
/// does for a raw pointer: start from smartPointerDeclState, then fold
/// every straight-line top-level statement of Body that precedes UseLoc.
SmartPointerState smartPointerStateAtUse(const clang::CompoundStmt &Body,
                                         const clang::VarDecl &Var,
                                         clang::SourceLocation UseLoc,
                                         clang::SourceManager &SM);

/// True when Cond is `sp` (a bare smart-pointer read — operator
/// bool()'s own truthiness test) or a CXXMemberCallExpr calling the
/// conversion to bool on Var — the one smart-pointer guard shape this
/// unit reads.
bool isSmartPointerNonNullGuard(const clang::Expr *Cond,
                                const clang::ValueDecl *Var);

/// True when Cond proves Var non-null EITHER directly
/// (isSmartPointerNonNullGuard) OR as one conjunct of an `&&` chain —
/// mirrors isNonNullGuardOrConjunct exactly, substituting the
/// smart-pointer guard reading for the raw-pointer one.
bool isSmartPointerNonNullGuardOrConjunct(const clang::Expr *Cond,
                                          const clang::ValueDecl *Var);

/// The smart-pointer twin of shortCircuitNonNullGuarded — a deref
/// sitting inside the condition itself (`sp && *sp > 0`), guarded by
/// the condition's own `&&` short-circuit.
bool shortCircuitSmartPointerGuarded(const clang::Expr *Cond,
                                     const clang::Expr *Use,
                                     const clang::ValueDecl *Var,
                                     clang::SourceManager &SM);

/// Walks Body's own top-level compound statement for an `if (sp)`
/// guard (bare, or one conjunct of an `&&` chain) whose THEN-branch or
/// own CONDITION contains Use — mirrors hasDominatingNonNullGuard
/// exactly, substituting the smart-pointer guard reading.
bool hasDominatingSmartPointerGuard(const clang::Stmt *Node,
                                    const clang::Expr *Use,
                                    const clang::ValueDecl *Var,
                                    clang::SourceManager &SM);

/// True when E, peeled of casts/parens, is a CXXOperatorCallExpr(OO_Arrow)
/// whose receiver's own record is one of the three named smart-pointer
/// templates — `sp.operator->()`, the exact call `sp->field` desugars
/// its own `->` into.
bool isSmartPointerArrowResult(const clang::Expr *E);

/// True when E, peeled of casts/parens, is a CXXOperatorCallExpr(OO_Arrow)
/// whose receiver's own record is std::optional — `opt.operator->()`, the
/// exact call `opt->field` desugars its own `->` into.
///
/// The presence question for that read belongs to OptionalNarrowing.cpp,
/// which reads the same site with std::optional's own has_value()/
/// operator bool() gate ([optional.observe]) and reports there. This unit
/// would otherwise collect it anyway — the call's own RESULT TYPE is a raw
/// pointer, which passes VisitMemberExpr's pointer-type gate — and answer
/// its generic aliasing decline over an opaque call result, double-reading
/// the identical dereference. The same exclusion isSmartPointerArrowResult
/// already provides for the smart-pointer spelling of the same shape.
bool isOptionalArrowResult(const clang::Expr *E);

} // namespace null_dereference
} // namespace clang::tidy::refined

#endif
