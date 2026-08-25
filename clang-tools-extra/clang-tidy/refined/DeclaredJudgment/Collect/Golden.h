//
// declare.9 golden-wire byte-identity over optional lower-bound wires.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_COLLECT_GOLDEN_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_COLLECT_GOLDEN_H

#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/Basic/SourceLocation.h"
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// Exact wire bytes of packages/conformance-twins/testdata/
/// optional-scalar-base-set.json.
extern const char *const OptionalScalarBaseSetGoldenWire;

/// Every FieldDecl/ParmVarDecl/VarDecl whose declared type spells the
/// optional-scalar-base-set shape — (Loc, built wire) pairs.
std::vector<std::pair<clang::SourceLocation, std::string>>
collectGoldenWires(clang::ASTContext &Context,
                   const clang::TranslationUnitDecl *TU);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
