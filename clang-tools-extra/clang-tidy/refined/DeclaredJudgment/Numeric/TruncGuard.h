//
// trunc-equality guard: `std::trunc(d) == d` proves integrality without
// a numeric bound — Numeric reports that honestly rather than
// "could not be derived."
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRUNCGUARD_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRUNCGUARD_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// True when Value's declaration initializer is
/// `static_cast<IntegerType>(d)` for a bare float ParmVarDecl d, AND
/// Conditions proves d integral via trunc-equality with no bound.
bool truncEqualityGuardedUnboundedCast(
    clang::ASTContext &Context, const clang::Expr *Value,
    const clang::VarDecl &FlowingLocal,
    const std::vector<GuardFact> &Conditions);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
