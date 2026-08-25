#include "BoolSortCrossing.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when T (after canonicalization) is the bool type — the target
/// sort this unit fires against, read the same way
/// IntegralConversion.cpp's isBoolType reads the SOURCE sort for its
/// own (opposite-direction) bool-to-int arm.
bool isBoolType(clang::QualType T) {
  return T.getCanonicalType()->isBooleanType();
}

/// One RecursiveASTVisitor collecting every bool-typed VarDecl whose
/// initializer peels down to a DeclRefExpr naming a fixed-width signed
/// integer ParmVarDecl — b-guards.cpp's narrowed_but_wrong_target_sort
/// shape (`bool as_flag = y;`, y an int32_t parameter). An explicit
/// comparison initializer (`bool ok = y > 0;`) is a BinaryOperator, not
/// a DeclRefExpr, so signedParam declines it and this collector never
/// records it.
class BoolSortCollector
    : public clang::RecursiveASTVisitor<BoolSortCollector> {
public:
  struct Found {
    const clang::VarDecl *Target;
    const clang::ParmVarDecl *Source;
  };

  explicit BoolSortCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitVarDecl(clang::VarDecl *VD) {
    if (!isBoolType(VD->getType()))
      return true;

    const clang::Expr *Init = VD->getInit();
    if (!Init)
      return true;

    const clang::ParmVarDecl *Source = signedParam(Init);
    if (!Source)
      return true;

    // The SOURCE must be int-sorted for this to be a crossing at all. A
    // bool source into a bool target crosses no sort — it is the same
    // two-element set on both sides — so it is excluded by name here
    // rather than by signedIntegerWindow's own answer, which windows
    // bool as [0, 1] like any other integer sort.
    if (isBoolType(Source->getType()))
      return true;

    if (!signedIntegerWindow(Context, Source->getType()))
      return true;

    Crossings.push_back({VD, Source});
    return true;
  }

  std::vector<Found> Crossings;

private:
  clang::ASTContext &Context;
};

} // namespace

void checkBoolSortCrossings(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  BoolSortCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const BoolSortCollector::Found &Found : Collector.Crossings) {
    Report(Found.Target->getBeginLoc(),
           "bool-sort-crossing-assignment: an int32_t-sorted value is "
           "assigned into a bool-sorted local with no named int-to-bool "
           "refinement fold");
  }
}

} // namespace clang::tidy::refined
