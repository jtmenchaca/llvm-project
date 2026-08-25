#include "DeclaredJudgment/SelfType.h"
#include "DeclaredRefinement.h"
#include "clang/AST/Expr.h"
#include "llvm/Support/Casting.h"
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgeSelfTypePassthrough(clang::ASTContext &Context,
                              const ConstructionSite &Site) {
  if (Site.Declared.AliasName.empty())
    return false;

  auto sameAlias = [&](clang::QualType CandidateType,
                       clang::SourceRange Range) {
    std::optional<DeclaredRefinement> SourceDeclared =
        readDeclaredValidator(Context, CandidateType, Range);
    if (!SourceDeclared || SourceDeclared->AliasName.empty())
      return false;
    if (SourceDeclared->AliasName != Site.Declared.AliasName)
      return false;
    return SourceDeclared->UnderlyingType.getCanonicalType() ==
           Site.Declared.UnderlyingType.getCanonicalType();
  };

  if (sameAlias(Site.Value->getType(), Site.Value->getSourceRange()))
    return true;

  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(
          Site.Value->IgnoreParenImpCasts())) {
    if (Member->getMemberDecl()->getName() == "value_") {
      const clang::Expr *Base = Member->getBase()->IgnoreParenImpCasts();
      if (sameAlias(Base->getType(), Base->getSourceRange()))
        return true;
    }
  }

  return false;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
