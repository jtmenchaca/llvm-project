#include "DeclaredJudgment/Pattern/JudgeImage.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "KernelSeam.h"
#include "StringSets.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgeStringImage(KernelSeam *Seam, const ConstructionSite &Site,
                      const PatternConstraint &Pattern,
                      const StringImage &Image, clang::SourceLocation Loc,
                      const ReportFn &Report) {
  std::string DeclaredPatternText = anchoredRegexText(Pattern.RegexText);
  StringGrammarResult DeclaredGrammar =
      compileStringGrammar(DeclaredPatternText);
  if (!DeclaredGrammar.Ok) {
    Report(Loc, "undetermined: regex-pattern-not-modeled (" +
                    DeclaredGrammar.DeclineMessage + ")");
    return true;
  }
  if (!Seam || !Seam->IsLive()) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — containment against " +
                    Site.TargetName + "'s declared pattern could not be "
                    "asked)");
    return true;
  }

  if (Image.ExactValue) {
    std::string TupleWire = "[";
    for (size_t I = 0; I < Image.ExactValue->size(); ++I) {
      if (I != 0)
        TupleWire += ",";
      TupleWire += "{\"num\":" +
                   std::to_string(static_cast<unsigned char>(
                       (*Image.ExactValue)[I])) +
                   ",\"exp\":0}";
    }
    TupleWire += "]";
    std::optional<std::string> Answer =
        Seam->Ask2("kernel_member", DeclaredGrammar.Wire, TupleWire);
    if (!Answer) {
      Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                  "(the kernel seam did not answer — the membership "
                  "question returned nothing)");
      return true;
    }
    if (Answer->find(R"("member":true)") != std::string::npos)
      return true;
    Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                    Image.Spelling + "' is not assignable to type '" +
                    declaredTypeName(Site.Declared) +
                    "' — the flowing value is not a member of the declared "
                    "pattern's set");
    return true;
  }

  std::string FlowingWire;
  if (Image.SetWire) {
    FlowingWire = *Image.SetWire;
  } else {
    StringGrammarResult FlowingGrammar =
        compileStringGrammar(anchoredRegexText(*Image.GrammarSource));
    if (!FlowingGrammar.Ok) {
      Report(Loc, "undetermined: regex-pattern-not-modeled (" +
                      FlowingGrammar.DeclineMessage + ")");
      return true;
    }
    FlowingWire = FlowingGrammar.Wire;
  }
  std::optional<std::string> Answer =
      Seam->Ask2("kernel_seq_subset", FlowingWire, DeclaredGrammar.Wire);
  if (!Answer) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — the subset question "
                "returned nothing)");
    return true;
  }
  if (Answer->find(R"("subset":true)") != std::string::npos)
    return true;
  Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                  Image.Spelling + "' is not assignable to type '" +
                  declaredTypeName(Site.Declared) + "' (/" +
                  DeclaredPatternText +
                  "/) — the flowing set admits values outside the declared "
                  "set");
  return true;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
