#include "DeclaredJudgment/Size.h"
#include "DeclaredJudgment/Diagnose.h"
#include "clang/AST/Expr.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgeSizeSite(const ConstructionSite &Site, const ReportFn &Report) {
  std::optional<LengthWindow> Length =
      declaredLengthWindow(Site.Declared.Constraints);
  if (!Length)
    return false;
  clang::SourceLocation Loc = Site.Value->getBeginLoc();

  const clang::StringLiteral *Flowing = literalStringArgument(Site.Value);
  if (!Flowing) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing value is not a straight-line string "
                    "literal — this unit judges a Size/length window only "
                    "against a literal's own compile-time length, not a "
                    "std::string variable's own (untracked) length)");
    return true;
  }
  int64_t Len = static_cast<int64_t>(Flowing->getLength());
  bool BelowFloor = Length->Lo && Len < *Length->Lo;
  bool AboveCeiling = Length->Hi && Len > *Length->Hi;
  if (BelowFloor || AboveCeiling) {
    std::string WindowText =
        "[" + (Length->Lo ? std::to_string(*Length->Lo) : "-inf") + ", " +
        (Length->Hi ? std::to_string(*Length->Hi) : "+inf") + "]";
    Report(Loc, "declared-refinement-value-out-of-range: " + Site.TargetName +
                    "'s length " + std::to_string(Len) +
                    " is outside its declared length window " + WindowText +
                    " (a decided defect, not an open question — both the "
                    "literal's length and the declared window are "
                    "compile-time constants)");
  }
  return true;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
