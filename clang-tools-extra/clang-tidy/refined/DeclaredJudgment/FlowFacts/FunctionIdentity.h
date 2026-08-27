//
// Function-pointer identity through a dominating `Callee == <function>`
// guard — resolves a call through Callee to that FunctionDecl's body.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_FUNCTIONIDENTITY_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_FUNCTIONIDENTITY_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Stmt.h"
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// Among EnclosingConditions, a TRUE fact proving `Callee == <function>`
/// (either side order, including inside `&&`) — the FunctionDecl with a
/// body in this TU, or nullptr.
const clang::FunctionDecl *
guardedFunctionIdentity(const clang::ValueDecl *Callee,
                        const std::vector<GuardFact> &EnclosingConditions);

/// The FunctionDecl a function-pointer LOCAL is initialized to, when
/// that initializer is provably the local's only value for its whole
/// lifetime in Body (isSingleAssignmentLocal) — `int32_t (*f)(int32_t)
/// = identity;` then calls `f(x)` with identity's own body, exactly the
/// way a dominating `f == identity` guard already resolves it above.
/// The two are siblings on one axis: a guard PROVES the identity at a
/// point, an unreassigned initializer FIXES it for the lifetime; both
/// end at the same resolved body. nullptr when Callee is not a local
/// with an initializer naming a FunctionDecl that has a body in this
/// TU, or when the local is assigned anywhere else in Body.
const clang::FunctionDecl *
initializedFunctionIdentity(const clang::ValueDecl *Callee,
                            const clang::CompoundStmt *Body);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
