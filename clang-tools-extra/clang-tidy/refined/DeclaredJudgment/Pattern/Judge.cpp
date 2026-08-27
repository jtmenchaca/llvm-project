#include "DeclaredJudgment/Pattern/Judge.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "DeclaredJudgment/Pattern/Derive.h"
#include "DeclaredJudgment/Pattern/JudgeImage.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "DeclaredJudgment/Pattern/ToStringGrammar.h"
#include "DeclaredJudgment/Numeric/Transfer.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
#include "DerivationTrace.h"
#include "KernelSeam.h"
#include "StringSets.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <variant>

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgePatternSite(clang::ASTContext &Context, KernelSeam *Seam,
                      const ConstructionSite &Site, const ReportFn &Report) {
  const PatternConstraint *Pattern = nullptr;
  for (const DeclaredConstraint &Constraint : Site.Declared.Constraints) {
    if (const auto *P = std::get_if<PatternConstraint>(&Constraint)) {
      Pattern = P;
      break;
    }
  }
  if (!Pattern)
    return false;

  // The DISPATCH seam for the declared-pattern judgment, mirroring
  // Numeric/Integer.cpp's own declared-numeric-judgment and
  // Pattern/JudgeImage.cpp's own declared-pattern-judgment (opened again
  // here, one level up, for the arms below that decline BEFORE ever
  // reaching judgeStringImage — the final catch-all at this function's
  // own end had no span open at all, so its declineSpan call wrote onto
  // no span, and the position it named undetermined carried no declined
  // span in the trace).
  SpanScope Span("declared-pattern-judgment", Site.Value);

  clang::SourceLocation Loc = Site.Value->getBeginLoc();

  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(
          Site.Value->IgnoreParenImpCasts())) {
    if (Member->getMemberDecl()->getName() == "value_") {
      clang::QualType BaseType =
          Member->getBase()->IgnoreParenImpCasts()->getType();
      if (std::optional<DeclaredRefinement> BaseDeclared = readDeclaredValidator(
              Context, BaseType, Member->getBase()->getSourceRange())) {
        for (const DeclaredConstraint &Constraint : BaseDeclared->Constraints) {
          if (const auto *BaseP = std::get_if<PatternConstraint>(&Constraint)) {
            if (BaseP->RegexText == Pattern->RegexText &&
                BaseDeclared->UnderlyingType.getCanonicalType() ==
                    Site.Declared.UnderlyingType.getCanonicalType())
              return true;
            break;
          }
        }
      }
    }
  }

  const clang::StringLiteral *Flowing = literalStringArgument(Site.Value);
  if (!Flowing) {
    const clang::Expr *Peeled = peelConvertingConstruction(Site.Value);
    const clang::VarDecl *StringVar = nullptr;
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled))
      StringVar = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    const clang::Expr *ToStringArg = nullptr;
    const clang::Expr *HexFormatArg = nullptr;
    if (StringVar && StringVar->isLocalVarDecl() && StringVar->hasInit()) {
      const clang::Expr *Init =
          peelConvertingConstruction(StringVar->getInit());
      if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Init)) {
        const clang::FunctionDecl *Callee = Call->getDirectCallee();
        if (Callee && !clang::isa<clang::CXXMethodDecl>(Callee) &&
            simpleName(Callee) == "to_string" && Call->getNumArgs() == 1) {
          ToStringArg = Call->getArg(0);
        } else if (Callee && !clang::isa<clang::CXXMethodDecl>(Callee) &&
                   simpleName(Callee) == "format" && Call->getNumArgs() == 2) {
          const clang::StringLiteral *FmtLiteral =
              literalStringArgument(Call->getArg(0)->IgnoreParenImpCasts());
          if (FmtLiteral && FmtLiteral->getString() == "{:x}")
            HexFormatArg = Call->getArg(1);
        }
      }
    }
    std::optional<SignedWindow> ArgWindow;
    if (ToStringArg || HexFormatArg) {
      const clang::Expr *ToStringArgOrHex =
          ToStringArg ? ToStringArg : HexFormatArg;
      const clang::Expr *Arg = ToStringArgOrHex->IgnoreParenImpCasts();
      if (std::optional<int64_t> Literal = integerLiteralValue(Arg)) {
        ArgWindow = SignedWindow{*Literal, *Literal};
      } else if (const auto *ArgRef =
                     clang::dyn_cast<clang::DeclRefExpr>(Arg)) {
        if (const auto *ArgVar =
                clang::dyn_cast<clang::VarDecl>(ArgRef->getDecl())) {
          if (ArgVar->isLocalVarDecl() &&
              !clang::isa<clang::ParmVarDecl>(ArgVar) && Site.Body)
            ArgWindow = localVarWindowAtUse(Context, *Site.Body, *ArgVar,
                                            Arg->getBeginLoc());
          else
            ArgWindow = flowingWindow(Context, Arg, Site.EnclosingConditions,
                                      Site.EnclosingCaseArms, Site.Body);
        }
      }
      // Every other argument shape — `std::to_string(a + b)`,
      // `std::to_string(!b)`, a call — goes through the same transfer
      // ladder the numeric judge uses, so the digit grammar below is
      // derived from whatever set the argument actually has rather than
      // from the two shapes read above.
      if (!ArgWindow)
        ArgWindow = computeTransferred(Context, Site, ToStringArgOrHex).Window;
    }
    if (HexFormatArg && ArgWindow && ArgWindow->Lo >= 0) {
      if (std::optional<HexDigitGrammar> HexGrammar =
              hexDigitGrammar(ArgWindow->Lo, ArgWindow->Hi)) {
        StringGrammarResult FlowingGrammar =
            compileStringGrammar(HexGrammar->RegexText);
        if (FlowingGrammar.Ok) {
          std::string DeclaredPatternText =
              anchoredRegexText(Pattern->RegexText);
          StringGrammarResult DeclaredGrammar =
              compileStringGrammar(DeclaredPatternText);
          if (DeclaredGrammar.Ok && Seam && Seam->IsLive()) {
            std::optional<std::string> Answer =
                Seam->Ask2("kernel_seq_subset", FlowingGrammar.Wire,
                           DeclaredGrammar.Wire);
            if (Answer) {
              if (Answer->find(R"("subset":true)") != std::string::npos)
                return true;
              Report(Loc,
                     "declared-refinement-containment-refuted: a value of "
                     "type '" +
                         HexGrammar->Naming + "' is not assignable to type '" +
                         declaredTypeName(Site.Declared) + "' (/" +
                         DeclaredPatternText +
                         "/) — the flowing set admits values outside the "
                         "declared set");
              return true;
            }
          }
        }
      }
    }
    if (ToStringArg && ArgWindow && ArgWindow->Lo >= 0) {
      std::string LoDigits = std::to_string(digitCount(ArgWindow->Lo));
      std::string HiDigits = std::to_string(digitCount(ArgWindow->Hi));
      std::string DigitGrammarText =
          "^[0-9]{" + LoDigits + "," + HiDigits + "}$";
      StringGrammarResult DigitGrammar = compileStringGrammar(DigitGrammarText);
      if (DigitGrammar.Ok) {
        std::string DeclaredPatternText =
            anchoredRegexText(Pattern->RegexText);
        StringGrammarResult DeclaredGrammar =
            compileStringGrammar(DeclaredPatternText);
        if (DeclaredGrammar.Ok && Seam && Seam->IsLive()) {
          std::optional<std::string> Answer = Seam->Ask2(
              "kernel_seq_subset", DigitGrammar.Wire, DeclaredGrammar.Wire);
          if (Answer) {
            if (Answer->find(R"("subset":true)") != std::string::npos)
              return true;
            Report(Loc,
                   "declared-refinement-containment-refuted: a value of "
                   "type 'string' (decimal digit grammar) is not "
                   "assignable to type '" +
                       declaredTypeName(Site.Declared) + "' (/" +
                       DeclaredPatternText +
                       "/) — the flowing set admits values outside the "
                       "declared set");
            return true;
          }
        }
      }
    }
    if (std::optional<StringImage> Image =
            deriveStringImage(Context, Site.Value, Site))
      return judgeStringImage(Context, Seam, Site, *Pattern, *Image, Loc,
                              Report);

    // Every arm above declined. Without a span the trace carried nothing
    // at all for this position — it named neither the construct nor the
    // premise, so the leaf read as "the trace carries no declined span"
    // and the position pointed at no fix. The gate says which premise
    // failed: no string reader derived an image for this flowing value.
    Report(Loc, "undetermined: " +
                    declineSpan(Context, "string-flowing-image-not-derived",
                                Site.Value, Site.Value,
                                "no string image — the flowing value is "
                                "not a literal, a straight-line local "
                                "whose initializer this unit reads, or a "
                                "recognized string-producing call, so "
                                "nothing states which strings it can be"));
    return true;
  }

  return judgeStringImage(
      Context, Seam, Site, *Pattern,
      StringImage{Flowing->getString().str(), std::nullopt,
                  "\"" + Flowing->getString().str() + "\""},
      Loc, Report);
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
