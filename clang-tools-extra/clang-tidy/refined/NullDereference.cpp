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

/// True when E is `&x` (the address-of operator) or `new T(...)` — the
/// two provably-non-null initializer shapes this unit reads. The
/// address of a named object and a successful (non-throwing,
/// non-nothrow) `new` both yield a pointer that is never the null
/// pointer value by construction: `&` names an existing object
/// ([expr.unary.op]'s own operand requirement is an lvalue naming a
/// real entity), and a throwing `new` either returns a valid pointer
/// or throws — it never returns null (only a `nothrow` new can, and
/// that overload is a different construct this unit does not read).
bool isNonNullConstructorExpr(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(E))
    return Unary->getOpcode() == clang::UO_AddrOf;
  return clang::isa<clang::CXXNewExpr>(E);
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

/// Walks the statements preceding Use inside Body's own top-level
/// compound statement for an `if (p)`/`if (p != nullptr)` guard whose
/// THEN-branch contains Use — mirroring GuardedDivide.cpp's
/// hasDominatingZeroGuard, but reading dominance by "the use sits
/// inside the guard's own then-branch" rather than "the use sits after
/// an early-return guard," since a null check's natural shape in the
/// fixture is `if (p) { ...use... }` rather than an early return.
bool hasDominatingNonNullGuard(const clang::Stmt *Node, const clang::Expr *Use,
                                const clang::ValueDecl *Var) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isNonNullGuard(If->getCond(), Var))
        return true;
      return hasDominatingNonNullGuard(If->getThen(), Use, Var);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingNonNullGuard(If->getElse(), Use, Var);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingNonNullGuard(Child, Use, Var);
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
      Report(Deref->getBeginLoc(), namedConstructDecline(Base));
      continue;
    }

    clang::SourceLocation Loc = Deref->getBeginLoc();
    NullState State;
    if (const auto *LocalVar = clang::dyn_cast<clang::VarDecl>(Var);
        LocalVar && LocalVar->isLocalVarDecl()) {
      State = localVarNullStateAtUse(*Body, *LocalVar, Loc, SM);
    } else {
      // A ParmVarDecl (or any non-local ValueDecl) has no
      // declaration-site initializer this unit reads: it starts
      // Unknown, exactly the way a bare divisor parameter starts at
      // its full window in GuardedDivide.cpp.
      State = NullState::Unknown;
    }

    if (State == NullState::NonNull)
      continue; // determined defined: no diagnostic owed on this row.

    if (State == NullState::Null) {
      // A fully-known construction: the pointer's straight-line-
      // derived state is provably null at this exact dereference, so
      // this is a decided fire, not a deferred answer — the same
      // "both operands are compile-time constants" shape
      // StringIndexBounds.cpp's literal_index_out_of_range row
      // reports as a determined defect rather than an undetermined
      // one.
      Report(Loc, "null-dereference: " + Var->getNameAsString() +
                      " is provably null at this dereference");
      continue;
    }

    // Unknown: determined defined only under a dominating
    // `if (p)`/`if (p != nullptr)` guard whose then-branch contains
    // this dereference.
    if (hasDominatingNonNullGuard(Body, Deref, Var))
      continue; // determined defined: no diagnostic owed on this row.

    Report(Loc, "undetermined: null-state-not-derived (" +
                    Var->getNameAsString() +
                    " may be null; no dominating guard excludes it)");
  }
}

} // namespace clang::tidy::refined
