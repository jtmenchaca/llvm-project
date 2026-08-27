//
// Orchestrator for the DeclaredJudgment Module — the sole definition of
// checkDeclaredJudgments. External Interface stays DeclaredJudgment.h.
//
//===----------------------------------------------------------------------===//

#include "DeclaredJudgment.h"
#include "DeclaredJudgment/ArrayLength.h"
#include "DeclaredJudgment/Collect.h"
#include "DeclaredJudgment/Literal.h"
#include "DeclaredJudgment/Numeric.h"
#include "DeclaredJudgment/SelfType.h"
#include "DeclaredJudgment/Pattern.h"
#include "DeclaredJudgment/Size.h"
#include "KernelSeam.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include <set>
#include <string>

namespace clang::tidy::refined {

void checkDeclaredJudgments(
    const clang::TranslationUnitDecl *TU, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  using namespace declared_judgment;
  clang::ASTContext &Context = TU->getASTContext();

  for (const auto &Match : collectGoldenWires(Context, TU)) {
    bool ByteIdentical = Match.second == OptionalScalarBaseSetGoldenWire;
    std::string Message =
        ByteIdentical
            ? "golden-wire-byte-identical: matches packages/"
              "conformance-twins/testdata/optional-scalar-base-set.json's "
              "own declared set exactly (" +
                  Match.second + ")"
            : "undetermined: golden-wire-byte-mismatch (this declaration's "
              "own wire, " +
                  Match.second +
                  ", differs from packages/conformance-twins/testdata/"
                  "optional-scalar-base-set.json's own bytes, " +
                  std::string(OptionalScalarBaseSetGoldenWire) + ")";
    Report(Match.first, Message);
  }

  // A std::array<T, N> position declares its LENGTH in the type
  // ([array.overview]: "size() == N is an invariant"), which no
  // Validator-shaped constraint states — so the site collector below,
  // which reads only declared refinements, never sees one and every
  // array-length position went unjudged. This walk owns that half.
  checkArrayLengths(Context, TU, Report);

  CollectedSites Collected = collectConstructionSites(Context, Seam, TU);
  for (const auto &Decline : Collected.Declines)
    Report(Decline.first, Decline.second);

  std::set<unsigned> JudgedValueLocations;
  for (const ConstructionSite &Site : Collected.Sites) {
    if (!JudgedValueLocations
             .insert(Site.Value->getBeginLoc().getRawEncoding())
             .second)
      continue;
    if (judgeSelfTypePassthrough(Context, Site))
      continue;
    if (judgeNumericSite(Context, Seam, Site, Report))
      continue;
    if (judgeLiteralSite(Seam, Site, Report))
      continue;
    if (judgeSizeSite(Site, Report))
      continue;
    if (judgePatternSite(Context, Seam, Site, Report))
      continue;

    Report(Site.Value->getBeginLoc(),
           "undetermined: declared-refinement-judgment-not-attempted (" +
               Site.TargetName +
               "'s declared set carries a constraint shape this unit has "
               "no judge for)");
  }
}

} // namespace clang::tidy::refined
