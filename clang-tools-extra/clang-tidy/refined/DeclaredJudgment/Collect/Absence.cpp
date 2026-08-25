#include "DeclaredJudgment/Collect/Absence.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

bool namesNulloptType(clang::QualType QT) {
  if (const auto *Record = QT.getCanonicalType()->getAsCXXRecordDecl())
    return Record->getName() == "nullopt_t" && Record->isInStdNamespace();
  return false;
}

} // namespace

bool isExplicitAbsence(const clang::Expr *Init) {
  if (namesNulloptType(Init->getType()))
    return true;
  if (const auto *DeclRef = clang::dyn_cast<clang::DeclRefExpr>(Init)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(DeclRef->getDecl())) {
      if (Var->getName() == "nullopt") {
        const clang::DeclContext *Ctx = Var->getDeclContext();
        const auto *NS = clang::dyn_cast_or_null<clang::NamespaceDecl>(Ctx);
        if (NS && NS->getName() == "std")
          return true;
      }
    }
  }
  if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Init))
    return List->getNumInits() == 0;
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init))
    return Construct->getNumArgs() == 0;
  return false;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
