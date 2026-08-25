//
// Switch-arm termination and label-value facts Collect stamps onto each
// ConstructionSite, and case-label evaluation FlowingWindow / Collect share.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_SWITCHARMS_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_SWITCHARMS_H

#include "clang/AST/ASTContext.h"
#include "clang/AST/Stmt.h"
#include <map>
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

std::optional<int64_t> caseLabelValue(clang::ASTContext &Context,
                                      const clang::Expr *Label);

/// Whether S provably transfers control out of its switch arm —
/// return/break/continue/throw (or a compound ending in one).
bool armStatementTerminates(const clang::Stmt *S);

/// Per arm of Switch's body: whether label narrowing may apply — true
/// only when every preceding arm's segment ends in a control transfer.
std::map<const clang::SwitchCase *, bool>
armNarrowingApplicable(const clang::SwitchStmt *Switch);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
