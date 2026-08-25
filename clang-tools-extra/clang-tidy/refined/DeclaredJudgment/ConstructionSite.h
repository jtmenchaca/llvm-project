//
// Shared site types for the DeclaredJudgment Module's Implementation.
// Not part of the external Interface (DeclaredJudgment.h) — Collect and
// the declare.* judges cross this internal Seam only.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_CONSTRUCTIONSITE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_CONSTRUCTIONSITE_H

#include "DeclaredRefinement.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <string>
#include <vector>

namespace clang {
class CompoundStmt;
class Expr;
class SwitchStmt;
} // namespace clang

namespace clang::tidy::refined {
namespace declared_judgment {

using ReportFn =
    std::function<void(clang::SourceLocation, llvm::StringRef)>;

/// One enclosing guard fact at a construction site: the condition
/// expression and the SIDE the site sits on — true for a then-branch,
/// false for an else-branch or for the statements after an early-exit
/// `if (C) <terminating>;` (they run only when C was false).
struct GuardFact {
  const clang::Expr *Cond;
  bool Truth;
};

/// One enclosing switch-arm context at a construction site
/// ([stmt.switch]: control jumps to the matched label, so inside a
/// case arm the switch condition holds one of exactly that arm's
/// label values; inside the default arm it holds none of the listed
/// values). LabelValues carries every stacked label's value for a
/// case arm and stays empty for the default arm (IsDefault). Valid is
/// cleared when the narrowing is unsound for this arm.
struct CaseArmContext {
  const clang::Expr *SwitchCond;
  const clang::SwitchStmt *Switch;
  std::vector<int64_t> LabelValues;
  bool IsDefault;
  bool Valid;
};

/// One recognized construction site: the flowing value expression, the
/// target's own name (for the diagnostic), and the DeclaredRefinement
/// the target position declares — judges dispatch on
/// Declared.Constraints' own shape rather than pre-classifying at
/// collection time.
struct ConstructionSite {
  const clang::Expr *Value;
  std::string TargetName;
  DeclaredRefinement Declared;
  std::vector<GuardFact> EnclosingConditions;
  std::vector<CaseArmContext> EnclosingCaseArms;
  /// The enclosing function's own body, when the site sits inside one —
  /// what localVarWindowAtUse reads a flowing LOCAL's window against.
  const clang::CompoundStmt *Body;
};

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_CONSTRUCTIONSITE_H
