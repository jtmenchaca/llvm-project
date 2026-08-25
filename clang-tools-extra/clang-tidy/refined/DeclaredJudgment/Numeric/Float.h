//
// declare.1 float-underlying twin: sin/cos/NaN images and finite
// FloatWindow containment against a NumericBound-declared window.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_FLOAT_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_FLOAT_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "FloatPremise.h"
#include <optional>
#include <vector>

namespace clang::tidy::refined {

class KernelSeam;

namespace declared_judgment {

std::optional<FloatWindow>
declaredFloatWindow(const std::vector<DeclaredConstraint> &Constraints);

/// True when applied (Site is NumericBound-only over a float underlying
/// type with a recognizable flowing image). Carries no error on a
/// contained value; reports the refutation via Report otherwise.
///
/// Seam is the kernel seam mathCallImage asks for the approximated
/// <cmath> families (exp/log/trig/…); it may be null or dead, and those
/// families then decline rather than serving an uncertified window.
bool judgeFloatWindowSite(clang::ASTContext &Context, KernelSeam *Seam,
                          const ConstructionSite &Site, const ReportFn &Report);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
