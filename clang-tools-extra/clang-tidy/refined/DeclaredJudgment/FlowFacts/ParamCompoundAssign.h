//
// Private to FlowingWindow: fold straight-line compound assignments /
// increments on a parameter into its guard-narrowed window. Not part of
// FlowFacts' external-to-Numeric Interface — one consumer forever.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_PARAMCOMPOUNDASSIGN_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_PARAMCOMPOUNDASSIGN_H

#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceLocation.h"

namespace clang::tidy::refined {
namespace declared_judgment {

/// Folds every straight-line CompoundAssignOperator or ++/-- on Param
/// sitting before UseLoc into Window. Returns false when the fold must
/// decline the whole flowing-window read.
bool foldParamCompoundAssignmentsUpTo(const clang::VarDecl &Param,
                                      const clang::Stmt &Stmts,
                                      clang::SourceLocation UseLoc,
                                      clang::ASTContext &Context,
                                      SignedWindow &Window);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
