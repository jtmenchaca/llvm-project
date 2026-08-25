//
// Raw-pointer dereference shape test and null-excluded pointee window.
// Comparison / null-exclusion helpers stay private to this Module.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_RAWPOINTERDEREF_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_RAWPOINTERDEREF_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// Shape-only: true when E is `*p` for any raw-pointer DeclRefExpr p.
bool isRawPointerDerefExpr(const clang::Expr *E);

/// `*P`'s flowing window when a TRUE enclosing fact excludes null on P
/// and any `*P <op> literal` conjuncts narrow the pointee window.
std::optional<SignedWindow>
rawPointerDerefWindow(clang::ASTContext &Context, const clang::ValueDecl *P,
                      const std::vector<GuardFact> &EnclosingConditions);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
