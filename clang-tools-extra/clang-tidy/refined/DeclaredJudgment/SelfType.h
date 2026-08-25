//
// Same declared alias flowing into itself — silent FIT by type identity.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_SELFTYPE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_SELFTYPE_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/ASTContext.h"

namespace clang::tidy::refined {
namespace declared_judgment {

/// True when Site.Value (or its `.value_` base) carries the SAME
/// declared alias as Site.Declared — containment of a set in itself.
bool judgeSelfTypePassthrough(clang::ASTContext &Context,
                              const ConstructionSite &Site);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
