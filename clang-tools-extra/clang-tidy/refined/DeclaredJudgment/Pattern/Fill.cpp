#include "DeclaredJudgment/Pattern/Fill.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "WindowNarrowing.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

std::optional<FillConstruction>
readFillConstruction(clang::ASTContext &Context, const clang::Expr *Init,
                     const ConstructionSite &Site) {
  const auto *Construct =
      clang::dyn_cast<clang::CXXConstructExpr>(peelConvertingConstruction(Init));
  if (!Construct)
    Construct =
        clang::dyn_cast<clang::CXXConstructExpr>(Init->IgnoreParenImpCasts());
  if (!Construct || Construct->getNumArgs() != 2)
    return std::nullopt;
  const clang::CXXRecordDecl *Record = Construct->getConstructor()->getParent();
  if (!Record || !Record->isInStdNamespace() ||
      Record->getName() != "basic_string")
    return std::nullopt;
  const clang::Expr *CountArg = Construct->getArg(0)->IgnoreParenCasts();
  // The fill character is spelled `static_cast<char>(65)` as often as
  // `'A'`; IgnoreParenCasts drops the explicit cast as well as the
  // implicit ones, so both spellings reach the literal underneath. The
  // cast is value-preserving for every byte the fill constructor can
  // take, so the character it names is the operand's own value.
  const clang::Expr *CharArg = Construct->getArg(1)->IgnoreParenCasts();
  FillConstruction Result{0, std::optional<int64_t>(0), std::nullopt};
  if (std::optional<int64_t> Literal = integerLiteralValue(CountArg)) {
    Result.CountLo = *Literal;
    Result.CountHi = *Literal;
  } else if (const clang::ParmVarDecl *Count = signedParam(CountArg)) {
    std::optional<SignedWindow> Window = flowingWindow(
        Context, CountArg, Site.EnclosingConditions, Site.EnclosingCaseArms,
        Site.Body);
    if (!Window)
      return std::nullopt;
    Result.CountLo = Window->Lo;
    Result.CountHi = Window->Hi;
    // An unguarded signed parameter carries its type's own full range, and
    // that range is the whole story about the count: the fill constructor's
    // own position is a `size_type` ([string.cons]), so every value the
    // parameter admits names some non-negative repeat count and the
    // resulting length has no upper bound this reader can state. Read that
    // as the length window [0, ∞) rather than declining — a sequence of
    // unbounded length is a SET the containment judgment decides (it is
    // not a subset of any fixed-length declared pattern), and declining
    // here is what left the whole construction undetermined.
    std::optional<SignedWindow> Declared =
        signedIntegerWindow(Context, Count->getType());
    if (Declared && Window->Lo <= Declared->Lo && Window->Hi >= Declared->Hi)
      Result.CountHi = std::nullopt;
  } else {
    return std::nullopt;
  }
  if (Result.CountLo < 0)
    Result.CountLo = 0;
  if (Result.CountHi && *Result.CountHi < Result.CountLo)
    Result.CountHi = std::nullopt;
  if (std::optional<int64_t> CharLiteral = integerLiteralValue(CharArg)) {
    // Only a value the cast to char preserves names a known character;
    // a literal outside [0, 127] would be reshaped by the conversion
    // (implementation-defined for a plain char), so it stays unread and
    // the caller falls back to the length-only image.
    if (*CharLiteral >= 0 && *CharLiteral <= 127)
      Result.Char = static_cast<char>(*CharLiteral);
  } else if (const auto *CharLit =
                 clang::dyn_cast<clang::CharacterLiteral>(CharArg)) {
    Result.Char = static_cast<char>(CharLit->getValue());
  }
  return Result;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
