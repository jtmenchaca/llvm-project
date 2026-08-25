#include "DeclaredJudgment/Numeric/FloatToInt.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/GuardNaming.h"
#include "DeclaredJudgment/FlowFacts/SingleAssignment.h"
#include "FloatPremise.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include "llvm/Support/Casting.h"
#include <cmath>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// The explicit cast to an integer type that Value flows, either
/// directly or as the single initializer of the straight-line local
/// Value names. nullptr when Value is neither.
const clang::ExplicitCastExpr *
flowingIntegerCast(const ConstructionSite &Site, const clang::Expr *Value) {
  auto asCast = [](const clang::Expr *E) -> const clang::ExplicitCastExpr * {
    const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(E->IgnoreParens());
    if (!Cast || !Cast->getType()->isIntegerType())
      return nullptr;
    // The operand is read past any implicit conversion clang inserted
    // INSIDE the explicit cast: a `static_cast<int32_t>(x)` over a double
    // carries a FloatingToIntegral ImplicitCastExpr as its own
    // subexpression, whose type is already the integer one — so a test
    // against getSubExpr()'s type alone never sees the float source.
    if (!Cast->getSubExpr()->IgnoreParenImpCasts()->getType()->isFloatingType())
      return nullptr;
    return Cast;
  };
  if (const clang::ExplicitCastExpr *Direct = asCast(Value))
    return Direct;
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Value->IgnoreParenImpCasts());
  if (!Ref || !Site.Body)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || clang::isa<clang::ParmVarDecl>(Var) ||
      !Var->hasInit())
    return nullptr;
  if (!isSingleAssignmentLocal(*Var, *Site.Body))
    return nullptr;
  if (localNamedInAnyCondition(*Var, Site.EnclosingConditions))
    return nullptr;
  return asCast(Var->getInit()->IgnoreParenImpCasts());
}

/// The source text of E, for the undefined-behavior sentence — the
/// operand as the program itself spells it, so the reader can check the
/// representability claim against the code rather than against a
/// re-derived number.
std::string spelledText(clang::ASTContext &Context, const clang::Expr *E) {
  clang::SourceManager &SM = Context.getSourceManager();
  clang::CharSourceRange Range =
      clang::CharSourceRange::getTokenRange(E->getSourceRange());
  bool Invalid = false;
  llvm::StringRef Text =
      clang::Lexer::getSourceText(Range, SM, Context.getLangOpts(), &Invalid);
  if (Invalid || Text.empty())
    return "the operand";
  return Text.str();
}

} // namespace

std::optional<FloatToIntOutcome>
floatToIntOutcome(clang::ASTContext &Context, const ConstructionSite &Site,
                  const clang::Expr *Value) {
  const clang::ExplicitCastExpr *Cast = flowingIntegerCast(Site, Value);
  if (!Cast)
    return std::nullopt;

  FloatToIntOutcome Outcome;
  Outcome.DestinationName = Cast->getType().getAsString();

  std::optional<SignedWindow> Destination =
      signedIntegerWindow(Context, Cast->getType());
  if (!Destination)
    return std::nullopt;

  // The operand's own window, read the same way the integer ladder reads
  // it. Present means the ordinary truncated-window arm already declined
  // for a reason this unit names: the truncation does not fit.
  std::vector<const clang::Expr *> TrueConditions;
  for (const GuardFact &Fact : Site.EnclosingConditions)
    if (Fact.Truth)
      TrueConditions.push_back(Fact.Cond);
  std::optional<FloatWindow> Operand =
      Site.Body ? floatOperandWindow(Context, *Site.Body, Cast->getSubExpr()->IgnoreParenImpCasts(),
                                     TrueConditions)
                : std::nullopt;

  if (Operand && std::isfinite(Operand->Lo) && std::isfinite(Operand->Hi)) {
    double TruncLo = std::trunc(Operand->Lo);
    double TruncHi = std::trunc(Operand->Hi);
    bool Fits = TruncLo >= static_cast<double>(Destination->Lo) &&
                TruncHi <= static_cast<double>(Destination->Hi);
    if (Fits)
      // The ordinary determined outcome, already answered by the integer
      // window ladder — nothing for this unit to say.
      return std::nullopt;
    Outcome.Undefined = true;
    // Name the VALUE that cannot be represented, not the expression that
    // carries it: a point window states the one out-of-range value
    // exactly ("1e10"), which is what a reader checks the claim against.
    // A wider window falls back to the source text.
    Outcome.OperandText =
        Operand->Lo == Operand->Hi
            ? floatEndpointSpelling(Operand->Lo)
            : spelledText(Context, Cast->getSubExpr()->IgnoreParenImpCasts());
    return Outcome;
  }

  // No derivable operand window: the source is a double whose set is
  // every finite value plus both infinities and NaN. [conv.fpint] defines
  // the conversion only where the truncated value is representable, and
  // there it produces some value of the destination type — so nothing
  // narrower than the destination's own range is claimable here.
  return Outcome;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
