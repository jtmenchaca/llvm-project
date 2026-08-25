//
// declare.1: NumericBound-only declared window over an integer (or float —
// delegated to judgeFloatWindowSite) underlying type.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_INTEGER_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_INTEGER_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "KernelSeam.h"

namespace clang::tidy::refined {
namespace declared_judgment {

/// True when applied (NumericBound-only declared set). FIT silent;
/// FIRE / undetermined via Report.
bool judgeNumericSite(clang::ASTContext &Context, KernelSeam *Seam,
                      const ConstructionSite &Site, const ReportFn &Report);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
