#include "DeclaredJudgment/Pattern/JudgeImage.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "DerivationTrace.h"
#include "KernelSeam.h"
#include "StringSets.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgeStringImage(clang::ASTContext &Context, KernelSeam *Seam,
                      const ConstructionSite &Site,
                      const PatternConstraint &Pattern,
                      const StringImage &Image, clang::SourceLocation Loc,
                      const ReportFn &Report) {
  // The DISPATCH seam for the declared-pattern judgment. The kernel
  // asks below record their own `kernel.<op>` children under this span
  // through KernelSeam's chokepoint.
  SpanScope Span("declared-pattern-judgment", Site.Value);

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
    if (Answer->find(R"("member":true)") != std::string::npos) {
      Span.answered(Image.Spelling);
      return true;
    }
    // A SINGLETON is a decided defect, not a containment question, and
    // the string axis reaches one exactly here: ExactValue means the
    // derivation named ONE string, and the declared pattern is a
    // compile-time constant, so nothing about the answer is open. It
    // speaks the same value-out-of-range sentence the integer axis
    // does — naming the POSITION and the string it holds — where the
    // containment sentence described that decided fact as an unresolved
    // subset question and named the set instead. The multi-member arm
    // below keeps containment: more than one string flows and which one
    // arrives is exactly the open question that sentence states.
    //
    // The value slot is the string with its quotes (`"aa"`), not
    // Image.Spelling's brace-wrapped set form (`{"aa"}`) — the sentence
    // is about a value, and the set braces are the containment family's
    // way of talking.
    Report(Loc, valueOutOfRangeSentence(Context, Site.Value, Site.Declared,
                                        "\"" + *Image.ExactValue + "\"",
                                        "/" + DeclaredPatternText + "/"));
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
  if (Answer->find(R"("subset":true)") != std::string::npos) {
    Span.answered(Image.Spelling);
    return true;
  }
  // The Report below is DETERMINED prose either way — a refutation, not
  // an "undetermined: " leaf — so declineSpan's own returned projection
  // is never used here; the call still records WHICH premise stopped
  // this span short of "subset":true, which without it closed declined
  // with no refinery.gate at all. Two shapes reach here under the same
  // sentence: an ordinary "subset":false (the flowing grammar this call
  // built IS a recognized sequence shape, and it is compared and found
  // not contained), and a kernel-side `{"error":...}` reply (the
  // grammar's own form — e.g. the four-or-five-digit signed integer
  // image std::format("{:%Y}", ymd) derives — is not one
  // kernel_seq_subset recognizes as a sequence shape to compare at
  // all, so the question itself is refused rather than answered
  // false). Naming which one happened is the whole point of the gate.
  if (Answer->find(R"("error")") != std::string::npos) {
    declineSpan(Context, "kernel-seq-subset-shape-not-recognized", Site.Value,
                Site.Value,
                "a flowing grammar of form '" + FlowingWire +
                    "' that kernel_seq_subset answered with " + *Answer +
                    " rather than a subset verdict — its own shape is not "
                    "one the kernel's sequence-subset decider compares");
  } else {
    declineSpan(Context, "kernel-seq-subset-answered-false", Site.Value,
                Site.Value,
                "a value of type '" + Image.Spelling +
                    "' that kernel_seq_subset answered is not a subset of "
                    "the declared pattern '" + DeclaredPatternText + "'");
  }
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
