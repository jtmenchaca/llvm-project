//
// Kernel-facing tail: judge one StringImage against a PatternConstraint.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_JUDGEIMAGE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_JUDGEIMAGE_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "DeclaredRefinement.h"
#include "KernelSeam.h"
#include "clang/AST/ASTContext.h"
#include "clang/Basic/SourceLocation.h"

namespace clang::tidy::refined {
namespace declared_judgment {

/// Context is read for the flowing expression's SOURCE SPELLING — the
/// value-out-of-range sentence an exactly-known string takes names the
/// position it is about (`s is "0.5"`), which is the spelling.
bool judgeStringImage(clang::ASTContext &Context, KernelSeam *Seam,
                      const ConstructionSite &Site,
                      const PatternConstraint &Pattern,
                      const StringImage &Image, clang::SourceLocation Loc,
                      const ReportFn &Report);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
