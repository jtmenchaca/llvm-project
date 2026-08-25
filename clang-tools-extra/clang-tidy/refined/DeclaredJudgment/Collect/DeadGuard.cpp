#include "DeclaredJudgment/Collect/DeadGuard.h"
#include "DeclaredJudgment/Numeric/FloatGuards.h"
#include "DeclaredJudgment/Pattern/LengthGuards.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "StringSets.h"
#include "WindowNarrowing.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// Every NAME the condition tests — a parameter or a local alike. A
/// local is collected on the same terms a parameter is: the guard reads
/// the same window table over it, and the caller seeds a local's window
/// from its own declaration rather than its declared type alone.
void collectConditionParams(
    const clang::Expr *E,
    llvm::SmallVectorImpl<const clang::VarDecl *> &Out) {
  if (!E)
    return;
  if (const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts())) {
    if (const auto *Named = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      for (const clang::VarDecl *Held : Out)
        if (Held == Named)
          return;
      Out.push_back(Named);
      return;
    }
  }
  for (const clang::Stmt *Child : E->children())
    if (const auto *ChildExpr = clang::dyn_cast_or_null<clang::Expr>(Child))
      collectConditionParams(ChildExpr, Out);
}

/// The float twin of the integer walk below: a `double`/`float`
/// parameter whose enclosing guards leave it a set, and a condition
/// whose true side leaves that set EMPTY. Reads the same FloatFacts
/// carrier the float containment judgment reads, so the two agree on
/// what each guard family proves — an exact member list emptied by the
/// tested condition, or an interval whose bounds cross.
///
/// A2.sink.dead's own shape: `x > 0 && x < 1` proves x ∈ (0, 1), and the
/// nested `x == 0` narrows that to the exact list {0} reconciled against
/// the interval, which keeps no member — 0 sits on the strict lower
/// endpoint, so the arm under the condition never runs.
bool floatConditionIsDead(const clang::VarDecl &Param,
                          const std::vector<GuardFact> &ActiveConditions,
                          const clang::Expr *Cond) {
  if (!isBinaryFloatType(Param.getType()))
    return false;
  std::optional<FloatFacts> Standing =
      floatGuardFacts(Param, ActiveConditions);
  if (!Standing)
    return false;
  // A set already empty before this condition is a different defect (a
  // dead arm further out); this reader answers only for the condition it
  // was handed.
  if (Standing->Lo > Standing->Hi ||
      (Standing->Exact && Standing->Exact->empty()))
    return false;

  std::vector<GuardFact> WithCondition = ActiveConditions;
  WithCondition.push_back({Cond, /*Truth=*/true});
  std::optional<FloatFacts> TrueSide =
      floatGuardFacts(Param, WithCondition);
  if (!TrueSide)
    return false;
  if (TrueSide->Exact && TrueSide->Exact->empty())
    return true;
  return TrueSide->Lo > TrueSide->Hi;
}

/// The string twin of the two numeric walks: a std::string parameter
/// whose enclosing guards already proved it matches one grammar, and a
/// condition testing it equal to a literal that grammar does not admit.
/// The true side of such a condition holds no value at all, so the arm
/// under it never runs.
///
/// A3.sink.dead's own shape: `std::regex_match(s, std::regex("[0-9]+"))`
/// proves s ∈ /^[0-9]+$/, and the nested `s == "abc"` names a literal
/// with no digit in it — the two sets share no member.
///
/// Membership is the kernel's question, asked exactly the way
/// JudgeImage.cpp asks it for a construction site: the grammar compiles
/// to a RefinedSet wire, the literal to its own byte tuple, and
/// kernel_member decides. A pattern outside the supported subset, or a
/// seam that does not answer, leaves this arm unanswered — the numeric
/// arms are unaffected either way.
bool stringConditionIsDead(KernelSeam *Seam, const clang::VarDecl &Param,
                           const std::vector<GuardFact> &ActiveConditions,
                           const clang::Expr *Cond) {
  if (!Seam || !Seam->IsLive())
    return false;
  std::optional<std::string> Grammar =
      regexMatchGuardGrammar(&Param, ActiveConditions);
  if (!Grammar)
    return false;
  std::optional<std::string> Literal =
      stringEqualityLeafLiteral(Cond, &Param);
  if (!Literal)
    return false;

  StringGrammarResult Compiled =
      compileStringGrammar(anchoredRegexText(*Grammar));
  if (!Compiled.Ok)
    return false;

  std::string TupleWire = "[";
  for (size_t I = 0; I < Literal->size(); ++I) {
    if (I != 0)
      TupleWire += ",";
    TupleWire +=
        "{\"num\":" +
        std::to_string(static_cast<unsigned char>((*Literal)[I])) +
        ",\"exp\":0}";
  }
  TupleWire += "]";

  std::optional<std::string> Answer =
      Seam->Ask2("kernel_member", Compiled.Wire, TupleWire);
  if (!Answer)
    return false;
  // Only a definite NON-membership makes the arm dead. An answer the
  // kernel could not decide reads as no answer here, never as a refusal.
  return Answer->find(R"("member":false)") != std::string::npos;
}

} // namespace

bool reportDeadGuard(
    clang::ASTContext &Context, KernelSeam *Seam,
    const std::vector<GuardFact> &ActiveConditions, const clang::Expr *Cond,
    const clang::CompoundStmt *Body,
    std::vector<std::pair<clang::SourceLocation, std::string>> &Declines) {
  llvm::SmallVector<const clang::VarDecl *, 4> Params;
  collectConditionParams(Cond, Params);
  for (const clang::VarDecl *Param : Params) {
    if (stringConditionIsDead(Seam, *Param, ActiveConditions, Cond)) {
      Declines.emplace_back(
          Cond->getBeginLoc(),
          "this condition is provably false on every run — the test can "
          "never pass, so the branch under it never runs");
      return true;
    }
    if (floatConditionIsDead(*Param, ActiveConditions, Cond)) {
      Declines.emplace_back(
          Cond->getBeginLoc(),
          "this condition is provably false on every run — the test can "
          "never pass, so the branch under it never runs");
      return true;
    }
    std::optional<SignedWindow> Window =
        signedIntegerWindow(Context, Param->getType());
    if (!Window)
      continue;
    // A LOCAL's declared type is only its outer bound; its declaration
    // says what it actually holds. `bool b = true;` is {1}, not bool's
    // whole [0, 1], and that is what makes `!b` provably false.
    // A local whose window this cannot derive keeps the type window
    // above, which is sound (wider) and simply proves fewer arms dead.
    if (Body && Param->isLocalVarDecl() &&
        !clang::isa<clang::ParmVarDecl>(Param)) {
      if (std::optional<SignedWindow> FromDecl = localVarWindowAtUse(
              Context, *Body, *Param, Cond->getBeginLoc()))
        Window = FromDecl;
    }
    for (const GuardFact &Fact : ActiveConditions) {
      if (Fact.Truth)
        narrowWindowByCondition(Fact.Cond, Param, *Window);
      else
        narrowWindowByConditionFalse(Fact.Cond, Param, *Window);
    }
    if (Window->Lo > Window->Hi)
      continue;
    SignedWindow TrueSide = *Window;
    narrowWindowByCondition(Cond, Param, TrueSide);
    if (TrueSide.Lo > TrueSide.Hi) {
      Declines.emplace_back(
          Cond->getBeginLoc(),
          "this condition is provably false on every run — the test can "
          "never pass, so the branch under it never runs");
      return true;
    }
  }
  return false;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
