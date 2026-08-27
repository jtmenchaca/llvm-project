#include "NullDereference/Diagnose.h"
#include "NullDereference/SmartPointer.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace null_dereference {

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
    if (isSmartPointerRecord(Member->getType()
                                 .getCanonicalType()
                                 .getNonReferenceType()
                                 ->getAsCXXRecordDecl()))
      return "undetermined: null-state-through-smart-pointer-not-derived";
  }

  // `sp` — a bare read of a std::unique_ptr/std::shared_ptr/
  // std::weak_ptr local/parameter, reached through the
  // CXXOperatorCallExpr collector above: the object argument of a
  // recognized smart-pointer operator*()/operator->() call.
  if (isSmartPointerRecord(Peeled->getType()
                               .getCanonicalType()
                               .getNonReferenceType()
                               ->getAsCXXRecordDecl()))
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

} // namespace null_dereference
} // namespace clang::tidy::refined
