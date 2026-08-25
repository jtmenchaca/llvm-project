//
// declare.4/8: rfl::Pattern vs a flowing string image.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_JUDGE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_JUDGE_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "KernelSeam.h"
#include "clang/AST/ASTContext.h"

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgePatternSite(clang::ASTContext &Context, KernelSeam *Seam,
                      const ConstructionSite &Site, const ReportFn &Report);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
