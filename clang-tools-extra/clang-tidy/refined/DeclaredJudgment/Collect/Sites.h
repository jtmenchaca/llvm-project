//
// Deep Module: walk a TU for construction sites flowing into declared
/// Validator/Literal/Pattern positions. Absence fits are silent (not
/// surfaced). Declines carry dead-guard sentences.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_COLLECT_SITES_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_COLLECT_SITES_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/Basic/SourceLocation.h"
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {

class KernelSeam;

namespace declared_judgment {

struct CollectedSites {
  std::vector<ConstructionSite> Sites;
  std::vector<std::pair<clang::SourceLocation, std::string>> Declines;
};

/// Seam is passed through to the dead-guard reader, whose string arm
/// asks the kernel whether an equality guard's literal is a member of
/// the grammar the enclosing guards already proved. A null or non-live
/// seam leaves that arm unanswered; the numeric arms need no seam.
CollectedSites collectConstructionSites(clang::ASTContext &Context,
                                        KernelSeam *Seam,
                                        const clang::TranslationUnitDecl *TU);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
