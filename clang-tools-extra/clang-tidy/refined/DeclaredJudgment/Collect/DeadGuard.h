//
// Dead-guard sentence: a condition whose true side empties every tested
/// parameter's window. Used by Sites' if-traversal.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_COLLECT_DEADGUARD_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_COLLECT_DEADGUARD_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include "clang/Basic/SourceLocation.h"
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {

class KernelSeam;

namespace declared_judgment {

/// When Cond is provably false for every value its tested names admit
/// under ActiveConditions, appends the dead-guard sentence to Declines
/// (one sentence per condition).
///
/// Seam serves the string arm alone: an equality guard against a
/// literal is dead when the enclosing guards already proved a grammar
/// the literal is not a member of, and membership is the kernel's
/// question. The integer and float arms need no seam.
///
/// Body is the enclosing function's own top-level CompoundStmt, or
/// nullptr outside one. A tested name that is a LOCAL reads its window
/// from its declaration initializer through Body (localVarWindowAtUse) —
/// `bool b = true; if (!b)` proves b is {1}, which the negation empties,
/// so the arm never runs. A local with no derivable window contributes
/// nothing, exactly as an unreadable parameter guard does.
///
/// Returns true when the arm under Cond was proved dead. The caller does
/// not COLLECT construction sites inside a dead arm: no value reaches
/// them, so there is no judgment to attempt there and no membership
/// claim is owed — the one error the defect earns sits at the condition,
/// which is the claim's own construct.
bool reportDeadGuard(
    clang::ASTContext &Context, KernelSeam *Seam,
    const std::vector<GuardFact> &ActiveConditions, const clang::Expr *Cond,
    const clang::CompoundStmt *Body,
    std::vector<std::pair<clang::SourceLocation, std::string>> &Declines);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
