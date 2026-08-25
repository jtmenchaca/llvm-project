//
// Whether a Var is named by any enclosing GuardFact's condition —
// gates Numeric's second-pass initializer read off when a guard tests
// the local without reassigning it.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_GUARDNAMING_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_GUARDNAMING_H

#include "DeclaredJudgment/ConstructionSite.h"
#include <vector>

namespace clang {
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {
namespace declared_judgment {

/// True when Var is named (a plain DeclRefExpr naming it, anywhere in
/// the condition's own expression tree) by ANY of Conditions' own Cond
/// expressions.
bool localNamedInAnyCondition(const clang::VarDecl &Var,
                              const std::vector<GuardFact> &Conditions);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
