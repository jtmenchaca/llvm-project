//
// Function-pointer identity through a dominating `Callee == <function>`
// guard — resolves a call through Callee to that FunctionDecl's body.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_FUNCTIONIDENTITY_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_FUNCTIONIDENTITY_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/Decl.h"
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// Among EnclosingConditions, a TRUE fact proving `Callee == <function>`
/// (either side order, including inside `&&`) — the FunctionDecl with a
/// body in this TU, or nullptr.
const clang::FunctionDecl *
guardedFunctionIdentity(const clang::ValueDecl *Callee,
                        const std::vector<GuardFact> &EnclosingConditions);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
