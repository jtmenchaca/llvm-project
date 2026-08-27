#include "DeclaredJudgment/Collect/DeadGuard.h"
#include "DeclaredJudgment/FlowFacts/OptionalDeref.h"
#include "DeclaredJudgment/Numeric/FloatGuards.h"
#include "DeclaredJudgment/Pattern/LengthGuards.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "StringSets.h"
#include "DeclNames.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <optional>
#include <string>
#include <vector>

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

/// The std::optional twin of the three walks above: an optional an
/// enclosing TRUE fact already proved PRESENT, tested again by a
/// condition that can only hold when it is ABSENT. `!opt` /
/// `!opt.has_value()` is exactly the complement of the gate
/// [optional.observe] (utilities.tex line 4483-4484 and 4498-4499)
/// states — operator bool() and has_value() each return "true if and
/// only if *this contains a value" — so once presence is established,
/// the negation holds for no value at all and the arm under it never
/// runs.
///
/// A5.sink.dead's own shape: `if (opt.has_value() && ...)` proves opt
/// present, and the nested `if (!opt)` tests the one state that guard
/// excluded.
bool optionalConditionIsDead(const clang::VarDecl &Opt,
                             const std::vector<GuardFact> &ActiveConditions,
                             const clang::Expr *Cond) {
  bool Present = false;
  for (const GuardFact &Fact : ActiveConditions)
    if (Fact.Truth && optionalGuardProvesPresent(Fact.Cond, &Opt))
      Present = true;
  if (!Present)
    return false;
  // The tested condition must be the ABSENCE test — the negation of the
  // presence gate. Anything else says nothing about presence and leaves
  // this arm unanswered.
  const auto *Not =
      clang::dyn_cast<clang::UnaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Not || Not->getOpcode() != clang::UO_LNot)
    return false;
  return optionalGuardProvesPresent(Not->getSubExpr(), &Opt);
}

/// One `Receiver.accessor() == <constant>` equality over a NULLARY pure
/// accessor, as a (receiver decl, accessor name, constant spelling)
/// triple. Nothing when Cond is not that shape.
///
/// The accessor's own value type is irrelevant here — `ymd.year()`
/// answers a `std::chrono::year`, not an integer — because the reading
/// below is about EQUALITY ALONE, not about any window: two equalities
/// on one value against two different constants cannot both hold,
/// whatever the value's type is.
struct AccessorEquality {
  const clang::ValueDecl *Receiver = nullptr;
  llvm::StringRef Accessor;
  std::string Constant;
};

std::optional<AccessorEquality>
accessorEqualityOf(const clang::Expr *Cond,
                   const clang::SourceManager &SM,
                   const clang::LangOptions &LangOpts) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  const clang::Expr *Lhs = nullptr;
  const clang::Expr *Rhs = nullptr;
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
    if (Bin->getOpcode() != clang::BO_EQ)
      return std::nullopt;
    Lhs = Bin->getLHS();
    Rhs = Bin->getRHS();
  } else if (const auto *Call =
                 clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped)) {
    if (Call->getOperator() != clang::OO_EqualEqual ||
        Call->getNumArgs() != 2)
      return std::nullopt;
    Lhs = Call->getArg(0);
    Rhs = Call->getArg(1);
  } else if (const auto *Rewritten =
                 clang::dyn_cast<clang::CXXRewrittenBinaryOperator>(
                     Stripped)) {
    if (Rewritten->getOperator() != clang::BO_EQ)
      return std::nullopt;
    Lhs = Rewritten->getLHS();
    Rhs = Rewritten->getRHS();
  } else {
    return std::nullopt;
  }

  auto accessorOf =
      [](const clang::Expr *E) -> const clang::CXXMemberCallExpr * {
    const auto *Call =
        clang::dyn_cast<clang::CXXMemberCallExpr>(E->IgnoreParenImpCasts());
    return Call && Call->getNumArgs() == 0 && Call->getMethodDecl() ? Call
                                                                   : nullptr;
  };
  const clang::CXXMemberCallExpr *Accessor = accessorOf(Lhs);
  const clang::Expr *Constant = Rhs;
  if (!Accessor) {
    Accessor = accessorOf(Rhs);
    Constant = Lhs;
  }
  if (!Accessor)
    return std::nullopt;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Accessor->getImplicitObjectArgument()->IgnoreParenImpCasts());
  if (!Ref)
    return std::nullopt;

  // The constant side has to be a value the SOURCE pins — a literal
  // construction like `std::chrono::year{2024}`, whose spelling decides
  // it. Two spellings that differ textually but name one value would be
  // read as different constants, which only ever PROVES LESS (no dead
  // arm reported), never more.
  if (Constant->isValueDependent())
    return std::nullopt;
  clang::CharSourceRange Range =
      clang::CharSourceRange::getTokenRange(Constant->getSourceRange());
  llvm::StringRef Text =
      clang::Lexer::getSourceText(Range, SM, LangOpts);
  if (Text.empty() || Text.contains('('))
    // A call on the constant side is not a spelling this reader pins.
    return std::nullopt;
  return AccessorEquality{clang::dyn_cast<clang::ValueDecl>(Ref->getDecl()),
                          simpleName(Accessor->getMethodDecl()), Text.str()};
}

/// True when Named is assigned, incremented, or passed by non-const
/// reference anywhere under S — or has a non-const member function
/// called on it, which for a class receiver is the ordinary way it is
/// written.
bool receiverIsWritten(const clang::Stmt *S, const clang::ValueDecl *Named) {
  if (!S)
    return false;
  auto names = [&](const clang::Expr *E) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == Named;
  };
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(S))
    if (Bin->isAssignmentOp() && names(Bin->getLHS()))
      return true;
  if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(S))
    if (Unary->isIncrementDecrementOp() && names(Unary->getSubExpr()))
      return true;
  if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
    const clang::CXXMethodDecl *Method = Member->getMethodDecl();
    if (Method && !Method->isConst() &&
        names(Member->getImplicitObjectArgument()))
      return true;
  }
  if (const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(S)) {
    clang::OverloadedOperatorKind Op = OpCall->getOperator();
    bool Writes = Op == clang::OO_Equal || Op == clang::OO_PlusEqual ||
                  Op == clang::OO_MinusEqual || Op == clang::OO_PlusPlus ||
                  Op == clang::OO_MinusMinus;
    if (Writes && OpCall->getNumArgs() >= 1 && names(OpCall->getArg(0)))
      return true;
  }
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
    if (const clang::FunctionDecl *Callee = Call->getDirectCallee()) {
      unsigned Count = std::min<unsigned>(Call->getNumArgs(),
                                          Callee->getNumParams());
      for (unsigned I = 0; I < Count; ++I) {
        clang::QualType ParamType = Callee->getParamDecl(I)->getType();
        if (ParamType->isLValueReferenceType() &&
            !ParamType->getPointeeType().isConstQualified() &&
            names(Call->getArg(I)))
          return true;
      }
    }
  }
  for (const clang::Stmt *Child : S->children())
    if (receiverIsWritten(Child, Named))
      return true;
  return false;
}

/// True when Cond is `X.a() == c2` while some HELD enclosing fact is
/// `X.a() == c1` with c1 and c2 distinct spellings.
///
/// A nullary accessor is a pure function of its receiver, so both
/// equalities speak about ONE value; a value equal to c1 is not equal to
/// a different c2, and the tested branch never runs. That is the whole
/// reading — no window, no type knowledge, and so it serves a
/// class-typed component (`ymd.year() == year{2023}` under
/// `ymd.year() == year{2024}`, A6.sink.dead's own shape) exactly as it
/// would an integer one.
bool accessorConditionIsDead(const clang::Expr *Cond,
                             const std::vector<GuardFact> &ActiveConditions,
                             const clang::CompoundStmt *Body,
                             const clang::SourceManager &SM,
                             const clang::LangOptions &LangOpts) {
  std::optional<AccessorEquality> Tested =
      accessorEqualityOf(Cond, SM, LangOpts);
  if (!Tested || !Tested->Receiver)
    return false;
  // The receiver must hold ONE value across both guards. A write to it
  // anywhere in the body makes the held equality a statement about a
  // value the tested one is not about, and the contradiction does not
  // follow. Read over the whole body: a write anywhere withholds the
  // reading rather than risking a stale one.
  if (Body && receiverIsWritten(Body, Tested->Receiver))
    return false;
  for (const GuardFact &Fact : ActiveConditions) {
    if (!Fact.Truth)
      continue;
    std::optional<AccessorEquality> Held =
        accessorEqualityOf(Fact.Cond, SM, LangOpts);
    if (!Held || !Held->Receiver)
      continue;
    if (Held->Receiver == Tested->Receiver &&
        Held->Accessor == Tested->Accessor &&
        Held->Constant != Tested->Constant)
      return true;
  }
  return false;
}

} // namespace

bool reportDeadGuard(
    clang::ASTContext &Context, KernelSeam *Seam,
    const std::vector<GuardFact> &ActiveConditions, const clang::Expr *Cond,
    const clang::CompoundStmt *Body,
    std::vector<std::pair<clang::SourceLocation, std::string>> &Declines) {
  // A contradiction between two equalities on ONE pure accessor read.
  // Checked before the per-name walk below, because that walk keys on a
  // NAME whose own declared type carries a window — and the receiver
  // here is a class-typed value (`year_month_day`) the window table
  // skips entirely, even though the guards fully decide the branch.
  if (accessorConditionIsDead(Cond, ActiveConditions, Body,
                              Context.getSourceManager(),
                              Context.getLangOpts())) {
    Declines.emplace_back(
        Cond->getBeginLoc(),
        "this condition is provably false on every run — the test can "
        "never pass, so the branch under it never runs");
    return true;
  }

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
    if (optionalConditionIsDead(*Param, ActiveConditions, Cond)) {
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
