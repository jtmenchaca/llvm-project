#include "DeclaredJudgment/Collect/Golden.h"
#include "DeclaredRefinement.h"
#include "clang/AST/Decl.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

const char *const OptionalScalarBaseSetGoldenWire =
    R"({"set":{"forms":[{"form":"atLeast","a":{"num":0,"exp":0}},{"form":"integer"}]},"absent":true})";

namespace {

std::optional<std::string>
optionalLowerBoundWire(const DeclaredRefinement &Declared) {
  if (!Declared.Absent || Declared.UnderlyingType.isNull() ||
      !Declared.UnderlyingType->isIntegerType())
    return std::nullopt;
  if (Declared.Constraints.size() != 1)
    return std::nullopt;
  const NumericBound *Bound = std::get_if<NumericBound>(&Declared.Constraints[0]);
  if (!Bound || Bound->BoundSide != NumericBound::Side::Lower || Bound->Open)
    return std::nullopt;
  return R"({"set":{"forms":[{"form":"atLeast","a":{"num":)" +
         std::to_string(Bound->Threshold) +
         R"(,"exp":0}},{"form":"integer"}]},"absent":true})";
}

class GoldenDeclarationCollector
    : public clang::RecursiveASTVisitor<GoldenDeclarationCollector> {
public:
  explicit GoldenDeclarationCollector(clang::ASTContext &Context)
      : Context(Context) {}

  bool VisitFieldDecl(clang::FieldDecl *Field) {
    visitOne(Field->getType(), Field->getSourceRange());
    return true;
  }
  bool VisitParmVarDecl(clang::ParmVarDecl *Param) {
    visitOne(Param->getType(), Param->getSourceRange());
    return true;
  }
  bool VisitVarDecl(clang::VarDecl *Var) {
    if (clang::isa<clang::ParmVarDecl>(Var))
      return true;
    visitOne(Var->getType(), Var->getSourceRange());
    return true;
  }

  std::vector<std::pair<clang::SourceLocation, std::string>> Matches;

private:
  void visitOne(clang::QualType QT, clang::SourceRange Range) {
    std::optional<DeclaredRefinement> Declared =
        readDeclaredValidator(Context, QT, Range);
    if (!Declared)
      return;
    std::optional<std::string> Wire = optionalLowerBoundWire(*Declared);
    if (!Wire)
      return;
    Matches.emplace_back(Range.getBegin(), *Wire);
  }

  clang::ASTContext &Context;
};

} // namespace

std::vector<std::pair<clang::SourceLocation, std::string>>
collectGoldenWires(clang::ASTContext &Context,
                   const clang::TranslationUnitDecl *TU) {
  GoldenDeclarationCollector Collector(Context);
  Collector.TraverseDecl(const_cast<clang::TranslationUnitDecl *>(TU));
  return std::move(Collector.Matches);
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
