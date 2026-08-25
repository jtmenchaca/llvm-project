//
// Deep Module: derive a StringImage from a non-literal flowing value.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_DERIVE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_DERIVE_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

std::optional<StringImage> deriveStringImage(clang::ASTContext &Context,
                                             const clang::Expr *Init,
                                             const ConstructionSite &Site);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
