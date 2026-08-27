#include "NullDereference/Collect.h"
#include "NullDereference/SmartPointer.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace null_dereference {

namespace {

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
    // `opt->field` on a std::optional is the same two-node shape, and
    // the operator->() call's own result type is a raw pointer, so the
    // pointer-type gate below admits it. OptionalNarrowing.cpp owns that
    // read — it names opt directly and reports with std::optional's own
    // presence wording — so collecting it here reports the identical
    // dereference twice, once determined and once as this unit's generic
    // aliasing decline over an opaque call result.
    if (isOptionalArrowResult(Member->getBase()))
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
    const clang::CXXRecordDecl *Record = Receiver->IgnoreParenImpCasts()
                                             ->getType()
                                             .getCanonicalType()
                                             .getNonReferenceType()
                                             ->getAsCXXRecordDecl();
    if (!Record)
      return true;
    // std::optional's own `*opt` is OptionalNarrowing.cpp's site, with
    // its own presence wording — never collected here.
    if (Record->getQualifiedNameAsString() == "std::optional")
      return true;
    // A smart pointer keeps this unit's own null verdict; every OTHER
    // class receiver — a container iterator first among them — is read
    // for the not-end premise [iterator.requirements.general] states,
    // which Check.cpp answers alongside the arrow spelling of the same
    // read. Collected rather than skipped: `*it` with no `it != end`
    // guard is a decided defect, and leaving the site unvisited left
    // that position with no answer at all.
    if (isRootedAtThis(Receiver))
      return true;
    if (isWeakPointerLockResult(Receiver))
      return true;
    Sites.push_back({Call, Receiver});
    return true;
  }

  std::vector<DerefSite> Sites;
};

} // namespace

std::vector<DerefSite> collectDereferenceSites(clang::Stmt *Body) {
  DereferenceCollector Collector;
  Collector.TraverseStmt(Body);
  return std::move(Collector.Sites);
}

} // namespace null_dereference
} // namespace clang::tidy::refined
