#include "ChronoCalendar/Peel.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/IgnoreExpr.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace chrono_calendar {

const clang::Expr *peelToRealExpr(const clang::Expr *E) {
  return clang::IgnoreExprNodes(const_cast<clang::Expr *>(E),
                                clang::IgnoreParensSingleStep,
                                clang::IgnoreImplicitSingleStep);
}

bool isStdChronoRecord(const clang::CXXRecordDecl *Record,
                       llvm::StringRef ClassName) {
  if (!Record || Record->getName() != ClassName)
    return false;
  const auto *ChronoNs =
      clang::dyn_cast<clang::NamespaceDecl>(Record->getDeclContext());
  if (!ChronoNs || ChronoNs->getName() != "chrono")
    return false;
  const auto *StdNs =
      clang::dyn_cast<clang::NamespaceDecl>(ChronoNs->getDeclContext());
  return StdNs && StdNs->isStdNamespace();
}

bool isStdIstringstreamRecord(const clang::CXXRecordDecl *Record) {
  return Record && Record->getName() == "basic_istringstream" &&
         Record->isInStdNamespace();
}

std::optional<int64_t> integerLiteralOrNegated(const clang::Expr *E) {
  // `months{1}`'s own constructor takes `const int&`
  // (measured: `CXXTemporaryObjectExpr 'void (const int &)'`), so its
  // one argument is ITSELF wrapped in a MaterializeTemporaryExpr
  // around the IntegerLiteral — peelToRealExpr, not the narrower
  // IgnoreParenImpCasts, for the same reason every other entry point
  // in this unit needed it.
  E = peelToRealExpr(E);
  if (const auto *Lit = clang::dyn_cast<clang::IntegerLiteral>(E))
    return static_cast<int64_t>(Lit->getValue().getSExtValue());
  if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(E)) {
    if (Unary->getOpcode() == clang::UO_Minus) {
      if (const auto *Lit = clang::dyn_cast<clang::IntegerLiteral>(
              peelToRealExpr(Unary->getSubExpr())))
        return -static_cast<int64_t>(Lit->getValue().getSExtValue());
    }
  }
  return std::nullopt;
}

std::optional<int64_t> chronoFieldLiteral(const clang::Expr *E,
                                          llvm::StringRef FieldClassName) {
  // A field construction (`year{Y}`, `month{M}`, `day{D}`) is a
  // class-typed temporary at every call site that feeds this function
  // an operator/ chain's own argument — peelToRealExpr for the same
  // ExprWithCleanups/MaterializeTemporaryExpr reason
  // recognizeDurationLiteral's own entry takes.
  E = peelToRealExpr(E);
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Var->getInit())
        return chronoFieldLiteral(Var->getInit(), FieldClassName);
    }
    return std::nullopt;
  }
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E);
  if (!Construct || Construct->getNumArgs() != 1)
    return std::nullopt;
  if (!isStdChronoRecord(Construct->getConstructor()->getParent(),
                         FieldClassName))
    return std::nullopt;
  return integerLiteralOrNegated(Construct->getArg(0));
}

} // namespace chrono_calendar
} // namespace clang::tidy::refined
