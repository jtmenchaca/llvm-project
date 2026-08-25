#include "DeclaredJudgment/Pattern/LengthGuards.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclNames.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <functional>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// One binary comparison read out of either spelling clang produces for
/// it. A comparison between two built-in operands (`s.size() >= 2`) is a
/// BinaryOperator; a comparison whose operands are class types
/// (`s == "AA"` on a std::string) resolves to an overloaded
/// operator==/!= and arrives as a CXXOperatorCallExpr instead. Both name
/// the same condition, so every guard reader below reads through this
/// one shape rather than matching a single AST node kind.
struct BinaryComparison {
  clang::BinaryOperatorKind Op;
  const clang::Expr *Lhs;
  const clang::Expr *Rhs;
};

std::optional<BinaryComparison> readBinaryComparison(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(E))
    return BinaryComparison{Bin->getOpcode(), Bin->getLHS(), Bin->getRHS()};
  if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
    if (Op->getNumArgs() != 2)
      return std::nullopt;
    clang::BinaryOperatorKind Kind;
    switch (Op->getOperator()) {
    case clang::OO_EqualEqual: Kind = clang::BO_EQ; break;
    case clang::OO_ExclaimEqual: Kind = clang::BO_NE; break;
    case clang::OO_Less: Kind = clang::BO_LT; break;
    case clang::OO_Greater: Kind = clang::BO_GT; break;
    case clang::OO_LessEqual: Kind = clang::BO_LE; break;
    case clang::OO_GreaterEqual: Kind = clang::BO_GE; break;
    case clang::OO_AmpAmp: Kind = clang::BO_LAnd; break;
    case clang::OO_PipePipe: Kind = clang::BO_LOr; break;
    default: return std::nullopt;
    }
    return BinaryComparison{Kind, Op->getArg(0), Op->getArg(1)};
  }
  return std::nullopt;
}

bool namesSizeCallOn(const clang::Expr *E, const clang::ValueDecl *Str) {
  E = E->IgnoreParenCasts();
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(E);
  if (!Call)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "size")
    return false;
  const auto *ReceiverRef = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getImplicitObjectArgument()->IgnoreParenCasts());
  return ReceiverRef && ReceiverRef->getDecl() == Str;
}

bool applySizeComparisonBound(const clang::Expr *Cond,
                               const clang::ValueDecl *Str, int64_t &Lo,
                               std::optional<int64_t> &Hi) {
  std::optional<BinaryComparison> Cmp = readBinaryComparison(Cond);
  if (!Cmp)
    return false;
  std::optional<int64_t> Literal;
  bool SizeOnLeft = false;
  if (namesSizeCallOn(Cmp->Lhs, Str)) {
    Literal = integerLiteralValue(Cmp->Rhs->IgnoreParenImpCasts());
    SizeOnLeft = true;
  } else if (namesSizeCallOn(Cmp->Rhs, Str)) {
    Literal = integerLiteralValue(Cmp->Lhs->IgnoreParenImpCasts());
  }
  if (!Literal || *Literal < 0)
    return false;
  clang::BinaryOperatorKind Op = Cmp->Op;
  if (!SizeOnLeft) {
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  switch (Op) {
  case clang::BO_GE:
    Lo = std::max(Lo, *Literal);
    return true;
  case clang::BO_GT:
    Lo = std::max(Lo, *Literal + 1);
    return true;
  case clang::BO_LE:
    Hi = Hi ? std::min(*Hi, *Literal) : *Literal;
    return true;
  case clang::BO_LT:
    Hi = Hi ? std::min(*Hi, *Literal - 1) : *Literal - 1;
    return true;
  case clang::BO_EQ:
    Lo = std::max(Lo, *Literal);
    Hi = Hi ? std::min(*Hi, *Literal) : *Literal;
    return true;
  default:
    return false;
  }
}

std::optional<std::string> equalityLeafLiteral(const clang::Expr *Cond,
                                               const clang::ValueDecl *Str) {
  std::optional<BinaryComparison> Cmp = readBinaryComparison(Cond);
  if (!Cmp || Cmp->Op != clang::BO_EQ)
    return std::nullopt;
  const clang::Expr *Lhs = Cmp->Lhs->IgnoreParenImpCasts();
  const clang::Expr *Rhs = Cmp->Rhs->IgnoreParenImpCasts();
  const clang::StringLiteral *Literal = nullptr;
  if (stringValueDecl(Lhs) == Str)
    Literal = literalStringArgument(Rhs);
  else if (stringValueDecl(Rhs) == Str)
    Literal = literalStringArgument(Lhs);
  if (Literal)
    return Literal->getString().str();
  return std::nullopt;
}

std::optional<std::string> inequalityLeafLiteral(const clang::Expr *Cond,
                                                 const clang::ValueDecl *Str) {
  std::optional<BinaryComparison> Cmp = readBinaryComparison(Cond);
  if (!Cmp || Cmp->Op != clang::BO_NE)
    return std::nullopt;
  const clang::Expr *Lhs = Cmp->Lhs->IgnoreParenImpCasts();
  const clang::Expr *Rhs = Cmp->Rhs->IgnoreParenImpCasts();
  const clang::StringLiteral *Literal = nullptr;
  if (stringValueDecl(Lhs) == Str)
    Literal = literalStringArgument(Rhs);
  else if (stringValueDecl(Rhs) == Str)
    Literal = literalStringArgument(Lhs);
  if (Literal)
    return Literal->getString().str();
  return std::nullopt;
}

std::optional<std::vector<std::string>>
equalityDisjunctionLiterals(const clang::Expr *Cond,
                            const clang::ValueDecl *Str) {
  Cond = Cond->IgnoreParenImpCasts();
  if (std::optional<BinaryComparison> Cmp = readBinaryComparison(Cond);
      Cmp && Cmp->Op == clang::BO_LOr) {
    std::optional<std::vector<std::string>> Left =
        equalityDisjunctionLiterals(Cmp->Lhs, Str);
    std::optional<std::vector<std::string>> Right =
        equalityDisjunctionLiterals(Cmp->Rhs, Str);
    if (!Left || !Right)
      return std::nullopt;
    Left->insert(Left->end(), Right->begin(), Right->end());
    return Left;
  }
  if (std::optional<std::string> One = equalityLeafLiteral(Cond, Str))
    return std::vector<std::string>{*One};
  return std::nullopt;
}

/// Every string literal in the braced element list a sequence container
/// argument was built from — `std::array<std::string, 2>{"AA", "BB"}`
/// written inline, or the local that was initialized from one. Returns
/// nothing unless every element is a string literal, so a list holding
/// one unread element never narrows anything.
std::optional<std::vector<std::string>>
literalMembersOfSequence(const clang::Expr *Sequence) {
  const clang::Expr *Peeled = peelConvertingConstruction(Sequence);
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
      if (Var->hasInit())
        return literalMembersOfSequence(Var->getInit());
    return std::nullopt;
  }
  const auto *ArrayCtor = clang::dyn_cast<clang::CXXConstructExpr>(Peeled);
  const auto *ArrayInit =
      ArrayCtor && ArrayCtor->getNumArgs() == 1
          ? clang::dyn_cast<clang::InitListExpr>(
                ArrayCtor->getArg(0)->IgnoreParenImpCasts())
          : clang::dyn_cast<clang::InitListExpr>(Peeled);
  if (!ArrayInit)
    return std::nullopt;
  std::vector<std::string> Members;
  for (const clang::Expr *Element : ArrayInit->inits()) {
    const clang::StringLiteral *Literal =
        literalStringArgument(Element->IgnoreParenImpCasts());
    if (!Literal)
      return std::nullopt;
    Members.push_back(Literal->getString().str());
  }
  return Members.empty() ? std::nullopt
                         : std::optional<std::vector<std::string>>(Members);
}

std::optional<std::vector<std::string>>
containsGuardLiterals(const clang::Expr *Cond, const clang::ValueDecl *Str) {
  const auto *Call =
      clang::dyn_cast<clang::CallExpr>(Cond->IgnoreParenImpCasts());
  if (!Call || Call->getNumArgs() != 2)
    return std::nullopt;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee ||
      Callee->getQualifiedNameAsString().find("contains") == std::string::npos)
    return std::nullopt;
  if (stringValueDecl(Call->getArg(1)->IgnoreParenImpCasts()) != Str)
    return std::nullopt;
  return literalMembersOfSequence(Call->getArg(0));
}

/// The membership idiom the standard library spells without a
/// `contains`: `std::ranges::find(allowed, s) != allowed.end()` is true
/// exactly when s equals one of allowed's elements ([alg.find] — find
/// returns the first iterator whose element compares equal to the value,
/// and the end iterator when none does). Reads the same literal member
/// list `contains` would, so the true arm narrows s to that set.
std::optional<std::vector<std::string>>
findNotEndGuardLiterals(const clang::Expr *Cond, const clang::ValueDecl *Str) {
  std::optional<BinaryComparison> Cmp = readBinaryComparison(Cond);
  if (!Cmp || Cmp->Op != clang::BO_NE)
    return std::nullopt;
  // The find call sits on either side of the !=; the other side is the
  // end() call this reader does not need to inspect beyond its name.
  for (int Side = 0; Side < 2; ++Side) {
    const clang::Expr *FindSide = Side == 0 ? Cmp->Lhs : Cmp->Rhs;
    const clang::Expr *EndSide = Side == 0 ? Cmp->Rhs : Cmp->Lhs;
    const auto *FindCall =
        clang::dyn_cast<clang::CallExpr>(FindSide->IgnoreParenImpCasts());
    if (!FindCall)
      continue;
    // `std::ranges::find` is a callable OBJECT ([algorithms.requirements]
    // — the ranges algorithms are niebloids), so the call arrives as an
    // operator() call on that object with the object itself as arg 0,
    // and getDirectCallee() names operator(), not "find". Read the name
    // off the callee's own type in that case, and skip its arg 0.
    unsigned RangeArg = 0;
    unsigned ValueArg = 1;
    const clang::FunctionDecl *Callee = FindCall->getDirectCallee();
    llvm::StringRef CalleeName = Callee ? simpleName(Callee) : "";
    if (const auto *OpCall =
            clang::dyn_cast<clang::CXXOperatorCallExpr>(FindCall)) {
      if (OpCall->getOperator() != clang::OO_Call)
        continue;
      const clang::Expr *Object = OpCall->getArg(0)->IgnoreParenImpCasts();
      const clang::CXXRecordDecl *Record =
          Object->getType().getNonReferenceType()->getAsCXXRecordDecl();
      if (!Record)
        continue;
      CalleeName = Record->getName();
      // The niebloid object's own type is spelled `__find` in libc++'s
      // implementation namespace; the algorithm's name is its tail.
      CalleeName.consume_front("__");
      RangeArg = 1;
      ValueArg = 2;
    }
    if (CalleeName != "find" || FindCall->getNumArgs() <= ValueArg)
      continue;
    if (stringValueDecl(FindCall->getArg(ValueArg)->IgnoreParenImpCasts()) !=
        Str)
      continue;
    const auto *EndCall =
        clang::dyn_cast<clang::CXXMemberCallExpr>(EndSide->IgnoreParenImpCasts());
    const clang::CXXMethodDecl *EndMethod =
        EndCall ? EndCall->getMethodDecl() : nullptr;
    if (!EndMethod || simpleName(EndMethod) != "end")
      continue;
    return literalMembersOfSequence(FindCall->getArg(RangeArg));
  }
  return std::nullopt;
}

} // namespace

void narrowLengthByConditions(const clang::ValueDecl *Str,
                              const std::vector<GuardFact> &Conditions,
                              int64_t &Lo, std::optional<int64_t> &Hi) {
  std::function<void(const clang::Expr *, bool)> Walk =
      [&](const clang::Expr *Cond, bool Truth) {
        std::optional<BinaryComparison> Cmp = readBinaryComparison(Cond);
        if (Truth && Cmp && Cmp->Op == clang::BO_LAnd) {
          Walk(Cmp->Lhs, true);
          Walk(Cmp->Rhs, true);
          return;
        }
        if (Truth)
          applySizeComparisonBound(Cond, Str, Lo, Hi);
      };
  for (const GuardFact &Fact : Conditions)
    Walk(Fact.Cond, Fact.Truth);
}

const clang::ValueDecl *stringValueDecl(const clang::Expr *E) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  const auto *Decl = Ref->getDecl();
  if (clang::isa<clang::ParmVarDecl>(Decl) || clang::isa<clang::VarDecl>(Decl))
    return Decl;
  return nullptr;
}

std::optional<std::string>
stringEqualityLeafLiteral(const clang::Expr *Cond,
                          const clang::ValueDecl *Str) {
  return equalityLeafLiteral(Cond, Str);
}

std::optional<std::string>
regexMatchGuardGrammar(const clang::ValueDecl *Str,
                       const std::vector<GuardFact> &Conditions) {
  for (const GuardFact &Fact : Conditions) {
    if (!Fact.Truth)
      continue;
    // A `std::regex_match(s, std::regex("..."))` condition builds a
    // temporary regex, so clang wraps the whole call in an
    // ExprWithCleanups. Measured (`pnpm cpp:ast:dump ... A3.sink.dead.cpp`,
    // dead_branch_inside): the IfStmt's condition is
    // ExprWithCleanups > CallExpr, and IgnoreParenImpCasts does NOT peel
    // ExprWithCleanups — so matching on it alone read nothing for the
    // one spelling this guard actually takes.
    // peelConvertingConstruction peels the cleanups wrapper (along with
    // the parens and implicit casts this read already crossed).
    const auto *Call = clang::dyn_cast<clang::CallExpr>(
        peelConvertingConstruction(Fact.Cond));
    if (!Call || Call->getNumArgs() < 2)
      continue;
    const clang::FunctionDecl *Callee =
        clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
    if (!Callee || simpleName(Callee) != "regex_match" ||
        !Callee->isInStdNamespace())
      continue;
    const clang::ValueDecl *Receiver =
        stringValueDecl(Call->getArg(0)->IgnoreParenImpCasts());
    if (Receiver != Str)
      continue;
    const clang::Expr *PatternArg = Call->getArg(1);
    const clang::Expr *Peeled = peelConvertingConstruction(PatternArg);
    const clang::StringLiteral *PatternLiteral = nullptr;
    if (const auto *Construct =
            clang::dyn_cast<clang::CXXConstructExpr>(Peeled)) {
      if (Construct->getNumArgs() >= 1)
        PatternLiteral = literalStringArgument(Construct->getArg(0));
    }
    if (!PatternLiteral)
      PatternLiteral = literalStringArgument(PatternArg);
    if (PatternLiteral)
      return PatternLiteral->getString().str();
  }
  return std::nullopt;
}

std::optional<std::string>
startsWithGuardGrammar(const clang::ValueDecl *Str,
                       const std::vector<GuardFact> &Conditions) {
  for (const GuardFact &Fact : Conditions) {
    if (!Fact.Truth)
      continue;
    const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
        Fact.Cond->IgnoreParenImpCasts());
    if (!Call || Call->getNumArgs() != 1)
      continue;
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    if (!Method || simpleName(Method) != "starts_with")
      continue;
    if (stringValueDecl(
            Call->getImplicitObjectArgument()->IgnoreParenImpCasts()) != Str)
      continue;
    const clang::StringLiteral *Prefix =
        literalStringArgument(Call->getArg(0));
    if (!Prefix)
      continue;
    std::string Text;
    for (unsigned I = 0; I < Prefix->getLength(); ++I) {
      unsigned char Byte = Prefix->getCodeUnit(I);
      if (llvm::StringRef("\\^$.|?*+()[]{}").contains(static_cast<char>(Byte)))
        Text += '\\';
      Text += static_cast<char>(Byte);
    }
    return Text + ".*";
  }
  return std::nullopt;
}

std::optional<std::vector<std::string>>
equalityGuardLiterals(const clang::ValueDecl *Str,
                      const std::vector<GuardFact> &Conditions) {
  std::optional<std::vector<std::string>> Admitted;
  std::vector<std::string> Excluded;
  std::function<void(const clang::Expr *)> WalkTrue =
      [&](const clang::Expr *Cond) {
        Cond = Cond->IgnoreParenImpCasts();
        if (std::optional<BinaryComparison> Cmp = readBinaryComparison(Cond);
            Cmp && Cmp->Op == clang::BO_LAnd) {
          WalkTrue(Cmp->Lhs);
          WalkTrue(Cmp->Rhs);
          return;
        }
        if (std::optional<std::vector<std::string>> Union =
                equalityDisjunctionLiterals(Cond, Str)) {
          if (!Admitted)
            Admitted = Union;
          return;
        }
        if (std::optional<std::vector<std::string>> Contains =
                containsGuardLiterals(Cond, Str)) {
          if (!Admitted)
            Admitted = Contains;
          return;
        }
        // Read before inequalityLeafLiteral: both conditions are a !=,
        // and the find-against-end form names a member set rather than
        // one excluded literal.
        if (std::optional<std::vector<std::string>> Found =
                findNotEndGuardLiterals(Cond, Str)) {
          if (!Admitted)
            Admitted = Found;
          return;
        }
        if (std::optional<std::string> NotEqual =
                inequalityLeafLiteral(Cond, Str))
          Excluded.push_back(*NotEqual);
      };
  for (const GuardFact &Fact : Conditions)
    if (Fact.Truth)
      WalkTrue(Fact.Cond);
  if (!Admitted)
    return std::nullopt;
  std::vector<std::string> Result;
  for (const std::string &Member : *Admitted) {
    bool IsExcluded = false;
    for (const std::string &Gone : Excluded)
      if (Gone == Member)
        IsExcluded = true;
    if (!IsExcluded)
      Result.push_back(Member);
  }
  if (Result.empty())
    return std::nullopt;
  return Result;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
