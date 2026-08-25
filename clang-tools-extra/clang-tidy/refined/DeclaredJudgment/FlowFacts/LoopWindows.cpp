#include "DeclaredJudgment/FlowFacts/LoopWindows.h"
#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "WindowNarrowing.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <optional>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

bool isPlainCounterCopy(const clang::Stmt *S, const clang::VarDecl &Accumulator,
                        const clang::VarDecl &Counter) {
  const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S);
  if (!BO || BO->getOpcode() != clang::BO_Assign)
    return false;
  const auto *LHS = clang::dyn_cast<clang::DeclRefExpr>(
      BO->getLHS()->IgnoreParenImpCasts());
  const auto *RHS = clang::dyn_cast<clang::DeclRefExpr>(
      BO->getRHS()->IgnoreParenImpCasts());
  return LHS && LHS->getDecl() == &Accumulator && RHS &&
         RHS->getDecl() == &Counter;
}

/// The byte count of the single string literal `Var += "..."` appends,
/// when Body is exactly that one append on Var and nothing else.
/// Measured (`pnpm cpp:ast:dump ... A3.xfer.repeat.cpp`,
/// repeat_bounded_length_outside): `result += "AB"` on a std::string
/// resolves to the overloaded `operator+=` and arrives as a
/// CXXOperatorCallExpr — arg 0 the receiver's own DeclRefExpr, arg 1 the
/// StringLiteral under an ArrayToPointerDecay ImplicitCastExpr — never a
/// BinaryOperator, so matching only BinaryOperator here would read
/// nothing.
std::optional<int64_t> soleAppendedLiteralLength(const clang::Stmt *Body,
                                                 const clang::VarDecl &Var) {
  const clang::Stmt *Sole = Body;
  if (const auto *Compound = clang::dyn_cast_or_null<clang::CompoundStmt>(Body)) {
    if (Compound->size() != 1)
      return std::nullopt;
    Sole = *Compound->body_begin();
  }
  const auto *Append = clang::dyn_cast_or_null<clang::CXXOperatorCallExpr>(Sole);
  if (!Append || Append->getOperator() != clang::OO_PlusEqual ||
      Append->getNumArgs() != 2)
    return std::nullopt;
  const auto *Receiver = clang::dyn_cast<clang::DeclRefExpr>(
      Append->getArg(0)->IgnoreParenImpCasts());
  if (!Receiver || Receiver->getDecl() != &Var)
    return std::nullopt;
  const auto *Literal = clang::dyn_cast<clang::StringLiteral>(
      Append->getArg(1)->IgnoreParenImpCasts());
  if (!Literal)
    return std::nullopt;
  return static_cast<int64_t>(Literal->getLength());
}

/// True when Var is declared right here with a default (no-argument)
/// std::string construction — an empty string, so the loop's own
/// appends are the whole content and the seed length is 0.
bool isEmptyStringDeclaration(const clang::Stmt *S, const clang::VarDecl &Var) {
  const auto *Decl = clang::dyn_cast<clang::DeclStmt>(S);
  if (!Decl || !Decl->isSingleDecl() || Decl->getSingleDecl() != &Var)
    return false;
  if (!Var.hasInit())
    return true;
  const auto *Construct =
      clang::dyn_cast<clang::CXXConstructExpr>(Var.getInit()->IgnoreParenImpCasts());
  return Construct && Construct->getNumArgs() == 0;
}

} // namespace

std::optional<SignedWindow>
loopCounterWindowAt(clang::ASTContext &Context, const clang::Stmt &Scope,
                    const clang::VarDecl &Var, clang::SourceLocation UseLoc,
                    const std::vector<GuardFact> &EnclosingConditions,
                    const std::vector<CaseArmContext> &EnclosingCaseArms) {
  for (const clang::Stmt *Child : Scope.children()) {
    if (!Child)
      continue;
    if (const auto *For = clang::dyn_cast<clang::ForStmt>(Child)) {
      const bool UseInBody =
          For->getBody() &&
          For->getBody()->getSourceRange().fullyContains(
              clang::SourceRange(UseLoc));
      if (UseInBody) {
        const auto *InitDecl =
            clang::dyn_cast_or_null<clang::DeclStmt>(For->getInit());
        const clang::VarDecl *Counter =
            InitDecl && InitDecl->isSingleDecl()
                ? clang::dyn_cast<clang::VarDecl>(InitDecl->getSingleDecl())
                : nullptr;
        if (Counter == &Var && Counter->hasInit()) {
          std::optional<int64_t> Start =
              integerLiteralValue(Counter->getInit()->IgnoreParenImpCasts());
          const auto *Cond = clang::dyn_cast_or_null<clang::BinaryOperator>(
              For->getCond());
          const auto *Inc = clang::dyn_cast_or_null<clang::UnaryOperator>(
              For->getInc());
          const bool IncIsPlusPlus =
              Inc && (Inc->getOpcode() == clang::UO_PreInc ||
                      Inc->getOpcode() == clang::UO_PostInc);
          if (Start && Cond && IncIsPlusPlus &&
              (Cond->getOpcode() == clang::BO_LT ||
               Cond->getOpcode() == clang::BO_LE)) {
            const auto *Lhs = clang::dyn_cast<clang::DeclRefExpr>(
                Cond->getLHS()->IgnoreParenImpCasts());
            if (Lhs && Lhs->getDecl() == &Var) {
              if (std::optional<SignedWindow> Bound =
                      flowingWindow(Context, Cond->getRHS(),
                                    EnclosingConditions, EnclosingCaseArms)) {
                int64_t Hi = Cond->getOpcode() == clang::BO_LT
                                 ? Bound->Hi - 1
                                 : Bound->Hi;
                if (*Start <= Hi)
                  return SignedWindow{*Start, Hi};
              }
            }
          }
        }
        return loopCounterWindowAt(Context, *For->getBody(), Var, UseLoc,
                                   EnclosingConditions, EnclosingCaseArms);
      }
      continue;
    }
    if (Child->getSourceRange().fullyContains(clang::SourceRange(UseLoc)))
      return loopCounterWindowAt(Context, *Child, Var, UseLoc,
                                 EnclosingConditions, EnclosingCaseArms);
  }
  return std::nullopt;
}

std::optional<SignedWindow>
loopAccumulatorWindowAfter(clang::ASTContext &Context, const clang::Stmt &Scope,
                           const clang::VarDecl &Var,
                           clang::SourceLocation UseLoc,
                           const std::vector<GuardFact> &EnclosingConditions,
                           const std::vector<CaseArmContext> &EnclosingCaseArms) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(&Scope);
  if (!Compound) {
    for (const clang::Stmt *Child : Scope.children()) {
      if (Child && Child->getSourceRange().fullyContains(
                        clang::SourceRange(UseLoc)))
        return loopAccumulatorWindowAfter(Context, *Child, Var, UseLoc,
                                          EnclosingConditions,
                                          EnclosingCaseArms);
    }
    return std::nullopt;
  }
  clang::SourceManager &SM = Context.getSourceManager();
  std::optional<int64_t> SeedLiteral;
  const clang::ForStmt *Loop = nullptr;
  const clang::VarDecl *Counter = nullptr;
  for (const clang::Stmt *S : Compound->body()) {
    if (!SM.isBeforeInTranslationUnit(S->getBeginLoc(), UseLoc))
      break;
    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      if (If->getThen() &&
          If->getThen()->getSourceRange().fullyContains(
              clang::SourceRange(UseLoc)))
        return loopAccumulatorWindowAfter(Context, *If->getThen(), Var, UseLoc,
                                          EnclosingConditions,
                                          EnclosingCaseArms);
      continue;
    }
    if (const auto *Decl = clang::dyn_cast<clang::DeclStmt>(S)) {
      if (Decl->isSingleDecl() && Decl->getSingleDecl() == &Var) {
        if (!Var.hasInit())
          return std::nullopt;
        SeedLiteral =
            integerLiteralValue(Var.getInit()->IgnoreParenImpCasts());
        if (!SeedLiteral)
          return std::nullopt;
      }
      continue;
    }
    if (const auto *For = clang::dyn_cast<clang::ForStmt>(S)) {
      if (!SeedLiteral)
        continue;
      const auto *BodyCompound =
          clang::dyn_cast_or_null<clang::CompoundStmt>(For->getBody());
      const clang::Stmt *SoleBodyStmt =
          BodyCompound && BodyCompound->size() == 1
              ? *BodyCompound->body_begin()
              : For->getBody();
      const auto *InitDecl =
          clang::dyn_cast_or_null<clang::DeclStmt>(For->getInit());
      const clang::VarDecl *ThisCounter =
          InitDecl && InitDecl->isSingleDecl()
              ? clang::dyn_cast<clang::VarDecl>(InitDecl->getSingleDecl())
              : nullptr;
      if (ThisCounter && SoleBodyStmt &&
          isPlainCounterCopy(SoleBodyStmt, Var, *ThisCounter)) {
        Loop = For;
        Counter = ThisCounter;
      }
      continue;
    }
    if (Loop)
      break;
    continue;
  }
  if (!SeedLiteral || !Loop || !Counter || !Counter->hasInit())
    return std::nullopt;
  std::optional<int64_t> Start =
      integerLiteralValue(Counter->getInit()->IgnoreParenImpCasts());
  const auto *Cond =
      clang::dyn_cast_or_null<clang::BinaryOperator>(Loop->getCond());
  const auto *Inc =
      clang::dyn_cast_or_null<clang::UnaryOperator>(Loop->getInc());
  const bool IncIsPlusPlus =
      Inc && (Inc->getOpcode() == clang::UO_PreInc ||
              Inc->getOpcode() == clang::UO_PostInc);
  if (!Start || !Cond || !IncIsPlusPlus ||
      (Cond->getOpcode() != clang::BO_LT && Cond->getOpcode() != clang::BO_LE))
    return std::nullopt;
  const auto *Lhs =
      clang::dyn_cast<clang::DeclRefExpr>(Cond->getLHS()->IgnoreParenImpCasts());
  if (!Lhs || Lhs->getDecl() != Counter)
    return std::nullopt;
  std::optional<SignedWindow> Bound = flowingWindow(
      Context, Cond->getRHS(), EnclosingConditions, EnclosingCaseArms);
  if (!Bound)
    return std::nullopt;
  int64_t Hi = Cond->getOpcode() == clang::BO_LT ? Bound->Hi - 1 : Bound->Hi;
  if (*Start > Hi)
    return SignedWindow{*SeedLiteral, *SeedLiteral};
  return SignedWindow{std::min(*SeedLiteral, *Start),
                      std::max(*SeedLiteral, Hi)};
}

std::optional<SignedWindow> appendLoopStringLengthAt(
    clang::ASTContext &Context, const clang::Stmt &Scope,
    const clang::VarDecl &Var, clang::SourceLocation UseLoc,
    const std::vector<GuardFact> &EnclosingConditions,
    const std::vector<CaseArmContext> &EnclosingCaseArms) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(&Scope);
  if (!Compound) {
    for (const clang::Stmt *Child : Scope.children())
      if (Child &&
          Child->getSourceRange().fullyContains(clang::SourceRange(UseLoc)))
        return appendLoopStringLengthAt(Context, *Child, Var, UseLoc,
                                        EnclosingConditions,
                                        EnclosingCaseArms);
    return std::nullopt;
  }
  clang::SourceManager &SM = Context.getSourceManager();
  bool Declared = false;
  const clang::ForStmt *Loop = nullptr;
  int64_t LiteralLength = 0;
  for (const clang::Stmt *S : Compound->body()) {
    if (!SM.isBeforeInTranslationUnit(S->getBeginLoc(), UseLoc))
      break;
    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      if (If->getThen() && If->getThen()->getSourceRange().fullyContains(
                               clang::SourceRange(UseLoc)))
        return appendLoopStringLengthAt(Context, *If->getThen(), Var, UseLoc,
                                        EnclosingConditions,
                                        EnclosingCaseArms);
      continue;
    }
    if (isEmptyStringDeclaration(S, Var)) {
      Declared = true;
      continue;
    }
    if (const auto *For = clang::dyn_cast<clang::ForStmt>(S)) {
      if (!Declared)
        continue;
      if (std::optional<int64_t> Length =
              soleAppendedLiteralLength(For->getBody(), Var)) {
        Loop = For;
        LiteralLength = *Length;
      }
      continue;
    }
  }
  if (!Declared || !Loop || LiteralLength <= 0)
    return std::nullopt;

  // The trip count of `for (T i = start; i </<= bound; ++i)` is the
  // number of values i takes: bound − start for `<`, bound − start + 1
  // for `<=`, and zero when the condition is false at entry. The bound
  // itself carries a window from its own enclosing guards, so the trip
  // count is a window too — and a BOUNDED one names a finite list of
  // trip counts, which is what makes the length an exact scatter rather
  // than a hull.
  const auto *InitDecl = clang::dyn_cast_or_null<clang::DeclStmt>(Loop->getInit());
  const clang::VarDecl *Counter =
      InitDecl && InitDecl->isSingleDecl()
          ? clang::dyn_cast<clang::VarDecl>(InitDecl->getSingleDecl())
          : nullptr;
  if (!Counter || !Counter->hasInit())
    return std::nullopt;
  std::optional<int64_t> Start =
      integerLiteralValue(Counter->getInit()->IgnoreParenImpCasts());
  const auto *Cond =
      clang::dyn_cast_or_null<clang::BinaryOperator>(Loop->getCond());
  const auto *Inc =
      clang::dyn_cast_or_null<clang::UnaryOperator>(Loop->getInc());
  const bool IncIsPlusPlus =
      Inc && (Inc->getOpcode() == clang::UO_PreInc ||
              Inc->getOpcode() == clang::UO_PostInc);
  if (!Start || !Cond || !IncIsPlusPlus ||
      (Cond->getOpcode() != clang::BO_LT && Cond->getOpcode() != clang::BO_LE))
    return std::nullopt;
  const auto *Lhs =
      clang::dyn_cast<clang::DeclRefExpr>(Cond->getLHS()->IgnoreParenImpCasts());
  if (!Lhs || Lhs->getDecl() != Counter)
    return std::nullopt;
  std::optional<SignedWindow> Bound = flowingWindow(
      Context, Cond->getRHS(), EnclosingConditions, EnclosingCaseArms);
  if (!Bound)
    return std::nullopt;

  int64_t Adjust = Cond->getOpcode() == clang::BO_LE ? 1 : 0;
  int64_t TripLo = Bound->Lo - *Start + Adjust;
  int64_t TripHi = Bound->Hi - *Start + Adjust;
  if (TripLo < 0)
    TripLo = 0;
  if (TripHi < 0)
    TripHi = 0;
  if (TripLo > TripHi)
    return std::nullopt;
  // Enumerating is what turns the hull into the row's own claimed set;
  // a bound wide enough that the list would not be a set anyone reads
  // (an unguarded parameter's full type range) stays a hull.
  const int64_t EnumerationCeiling = 256;
  SignedWindow Out{TripLo * LiteralLength, TripHi * LiteralLength,
                   std::nullopt};
  if (TripHi - TripLo + 1 <= EnumerationCeiling) {
    std::vector<int64_t> Members;
    for (int64_t Trips = TripLo; Trips <= TripHi; ++Trips)
      Members.push_back(Trips * LiteralLength);
    Out.Exact = std::move(Members);
  }
  return Out;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
