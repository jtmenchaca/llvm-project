//
// declare.5: SizeWindow length bound vs a flowing string-literal length.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_SIZE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_SIZE_H

#include "DeclaredJudgment/ConstructionSite.h"

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgeSizeSite(const ConstructionSite &Site, const ReportFn &Report);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
