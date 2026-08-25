//
// declare.2: rfl::Literal closed string-member set vs a flowing literal.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_LITERAL_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_LITERAL_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "KernelSeam.h"

namespace clang::tidy::refined {
namespace declared_judgment {

/// True when applied (site carries a LiteralConstraint). FIT silent;
/// FIRE / undetermined via Report.
bool judgeLiteralSite(KernelSeam *Seam, const ConstructionSite &Site,
                      const ReportFn &Report);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
