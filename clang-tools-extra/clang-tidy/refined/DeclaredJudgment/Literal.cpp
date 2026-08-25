#include "DeclaredJudgment/Literal.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredRefinement.h"
#include "KernelSeam.h"
#include "StringSets.h"
#include "clang/AST/Expr.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgeLiteralSite(KernelSeam *Seam, const ConstructionSite &Site,
                      const ReportFn &Report) {
  const LiteralConstraint *Literal = nullptr;
  for (const DeclaredConstraint &Constraint : Site.Declared.Constraints) {
    if (const auto *L = std::get_if<LiteralConstraint>(&Constraint)) {
      Literal = L;
      break;
    }
  }
  if (!Literal || Literal->Members.empty())
    return false;
  clang::SourceLocation Loc = Site.Value->getBeginLoc();

  const clang::StringLiteral *Flowing = literalStringArgument(Site.Value);
  if (!Flowing) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing value is not a straight-line string "
                    "literal — this unit judges rfl::Literal's closed set "
                    "only against a literal flowing value)");
    return true;
  }
  if (!Seam || !Seam->IsLive()) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — membership in " +
                    Site.TargetName + "'s declared literal set could not be "
                    "asked)");
    return true;
  }
  std::string SetWire = wordUnionSetWire(Literal->Members);
  std::string TupleWire = stringLiteralByteTupleWire(*Flowing);
  std::optional<std::string> Answer =
      Seam->Ask2("kernel_member", SetWire, TupleWire);
  if (!Answer) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — the membership question "
                "returned nothing)");
    return true;
  }
  if (Answer->find(R"("member":true)") != std::string::npos)
    return true;
  Report(Loc, "declared-refinement-containment-refuted: a value of type '\"" +
                  Flowing->getString().str() + "\"' is not assignable to "
                  "type '" + declaredTypeName(Site.Declared) +
                  "' — the flowing value is not a member of the declared "
                  "literal set");
  return true;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
