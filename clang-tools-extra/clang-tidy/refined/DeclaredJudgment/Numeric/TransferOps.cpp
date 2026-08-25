#include "DeclaredJudgment/Numeric/TransferArms.h"
#include "DeclaredJudgment/Numeric/Boolean.h"
#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "DeclaredJudgment/FlowFacts/OptionalDeref.h"
#include "DeclaredJudgment/Pattern/Derive.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "RelationalFacts.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include "llvm/Support/MathExtras.h"
#include <algorithm>
#include <cmath>
#include <limits>
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

std::optional<SignedWindow>
transferTernary(clang::ASTContext &Context, const ConstructionSite &Site,
                const clang::ConditionalOperator *Ternary,
                const OperandWindowFn &operandWindow) {
  auto armWindow = [&](const clang::Expr *Arm,
                       bool ConditionHoldsTrue) -> std::optional<SignedWindow> {
    const clang::Expr *Stripped = Arm->IgnoreParenImpCasts();
    if (signedParam(Stripped)) {
      std::vector<GuardFact> ArmConditions = Site.EnclosingConditions;
      ArmConditions.push_back(GuardFact{Ternary->getCond(), ConditionHoldsTrue});
      return flowingWindow(Context, Stripped, ArmConditions,
                           Site.EnclosingCaseArms, Site.Body);
    }
    return operandWindow(Arm);
  };
  // [expr.cond]/2: the condition is contextually converted to bool, and
  // exactly ONE of the second and third operands is evaluated — the
  // second when the condition is true, the third when it is false. So a
  // condition whose own set is a single truth value selects one arm
  // EXACTLY, and the other arm contributes nothing. Joining both arms
  // regardless would report values the program cannot produce.
  std::optional<SignedWindow> ConditionSet =
      booleanWindow(Context, Site, Ternary->getCond(), operandWindow);
  if (ConditionSet && ConditionSet->Lo == ConditionSet->Hi) {
    bool Selected = ConditionSet->Lo != 0;
    return armWindow(Selected ? Ternary->getTrueExpr()
                              : Ternary->getFalseExpr(),
                     /*ConditionHoldsTrue=*/Selected);
  }

  std::optional<SignedWindow> Then =
      armWindow(Ternary->getTrueExpr(), /*ConditionHoldsTrue=*/true);
  std::optional<SignedWindow> Else =
      armWindow(Ternary->getFalseExpr(), /*ConditionHoldsTrue=*/false);
  if (!Then || !Else)
    return std::nullopt;
  SignedWindow Joined{std::min(Then->Lo, Else->Lo),
                      std::max(Then->Hi, Else->Hi)};
  if (Then->Exact && Else->Exact) {
    std::vector<int64_t> Union(*Then->Exact);
    Union.insert(Union.end(), Else->Exact->begin(), Else->Exact->end());
    std::sort(Union.begin(), Union.end());
    Union.erase(std::unique(Union.begin(), Union.end()), Union.end());
    Joined.Exact = std::move(Union);
  }
  return Joined;
}

std::optional<SignedWindow>
transferValueOr(clang::ASTContext &Context, const ConstructionSite &Site,
                const clang::CXXMemberCallExpr *Member) {
  const clang::CXXMethodDecl *Method = Member->getMethodDecl();
  if (!Method || Method->getNameAsString() != "value_or" ||
      Member->getNumArgs() != 1)
    return std::nullopt;
  std::optional<int64_t> Default =
      integerLiteralValue(Member->getArg(0)->IgnoreParenImpCasts());
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Member->getImplicitObjectArgument()->IgnoreParenImpCasts());
  std::optional<SignedWindow> Base =
      signedIntegerWindow(Context, Method->getReturnType());
  if (!Default || !Ref || !Base)
    return std::nullopt;
  for (const GuardFact &Fact : Site.EnclosingConditions) {
    if (!Fact.Truth)
      continue;
    if (std::optional<SignedWindow> Content =
            optionalContentWindowOf(Fact.Cond, Ref->getDecl(), *Base)) {
      return SignedWindow{std::min(Content->Lo, *Default),
                          std::max(Content->Hi, *Default)};
    }
  }
  return std::nullopt;
}

std::optional<SignedWindow>
transferUnaryMinus(const clang::UnaryOperator *Neg,
                   const OperandWindowFn &operandWindow) {
  if (Neg->getOpcode() != clang::UO_Minus || integerLiteralValue(Neg))
    return std::nullopt;
  if (std::optional<SignedWindow> Operand = operandWindow(Neg->getSubExpr()))
    return SignedWindow{-Operand->Hi, -Operand->Lo};
  return std::nullopt;
}

std::optional<SignedWindow>
transferBinary(clang::ASTContext &Context, const ConstructionSite &Site,
               const clang::BinaryOperator *Bin,
               const OperandWindowFn &operandWindow) {
  (void)Context;
  if (Bin->getOpcode() == clang::BO_Add || Bin->getOpcode() == clang::BO_Sub) {
    std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
    std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
    if (!Left || !Right)
      return std::nullopt;
    int64_t Lo = 0;
    int64_t Hi = 0;
    bool LoOverflowed;
    bool Overflowed =
        Bin->getOpcode() == clang::BO_Add
            ? ((LoOverflowed = llvm::AddOverflow(Left->Lo, Right->Lo, Lo)) ||
               llvm::AddOverflow(Left->Hi, Right->Hi, Hi))
            : ((LoOverflowed = llvm::SubOverflow(Left->Lo, Right->Hi, Lo)) ||
               llvm::SubOverflow(Left->Hi, Right->Lo, Hi));
    std::optional<SignedWindow> Transferred;
    if (!Overflowed)
      Transferred = SignedWindow{Lo, Hi};
    if (Bin->getOpcode() == clang::BO_Add && !LoOverflowed) {
      std::vector<const clang::Expr *> TrueConditions;
      for (const GuardFact &Fact : Site.EnclosingConditions)
        if (Fact.Truth)
          TrueConditions.push_back(Fact.Cond);
      std::vector<RelationalFact> Facts =
          collectRelationalFacts(TrueConditions);
      if (std::optional<int64_t> RelationalHi =
              offsetRelationUpperBound(Bin, TrueConditions, Facts)) {
        if (!Transferred || *RelationalHi < Transferred->Hi)
          Transferred = SignedWindow{Lo, *RelationalHi};
      }
    }
    return Transferred;
  }
  if (Bin->getOpcode() == clang::BO_Mul) {
    std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
    std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
    if (!Left || !Right)
      return std::nullopt;
    int64_t Corners[4] = {0, 0, 0, 0};
    bool Overflowed = llvm::MulOverflow(Left->Lo, Right->Lo, Corners[0]) ||
                      llvm::MulOverflow(Left->Lo, Right->Hi, Corners[1]) ||
                      llvm::MulOverflow(Left->Hi, Right->Lo, Corners[2]) ||
                      llvm::MulOverflow(Left->Hi, Right->Hi, Corners[3]);
    if (Overflowed)
      return std::nullopt;
    return SignedWindow{*std::min_element(Corners, Corners + 4),
                        *std::max_element(Corners, Corners + 4)};
  }
  if (Bin->getOpcode() == clang::BO_And || Bin->getOpcode() == clang::BO_Or) {
    const clang::Expr *Lhs = Bin->getLHS()->IgnoreParenImpCasts();
    const clang::Expr *Rhs = Bin->getRHS()->IgnoreParenImpCasts();
    std::optional<int64_t> Mask = integerLiteralValue(Rhs);
    const clang::Expr *Variable = Lhs;
    if (!Mask) {
      Mask = integerLiteralValue(Lhs);
      Variable = Rhs;
    }
    if (!Mask || *Mask < 0)
      return std::nullopt;
    if (std::optional<SignedWindow> Operand = operandWindow(Variable)) {
      if (Operand->Lo >= 0) {
        if (Bin->getOpcode() == clang::BO_And)
          return SignedWindow{0, std::min(*Mask, Operand->Hi)};
        int64_t Hi = 0;
        if (!llvm::AddOverflow(Operand->Hi, *Mask, Hi))
          return SignedWindow{std::max(Operand->Lo, *Mask), Hi};
      }
    }
    return std::nullopt;
  }
  if (Bin->getOpcode() == clang::BO_Xor) {
    const auto *L = clang::dyn_cast<clang::DeclRefExpr>(
        Bin->getLHS()->IgnoreParenImpCasts());
    const auto *R = clang::dyn_cast<clang::DeclRefExpr>(
        Bin->getRHS()->IgnoreParenImpCasts());
    if (L && R && L->getDecl() == R->getDecl())
      return SignedWindow{0, 0, std::vector<int64_t>{0}};
    // Both operands fully known: every pair they can jointly take
    // contributes its own result, so the exclusive-or of two exact sets
    // is itself exact. [expr.xor] applies the usual arithmetic
    // conversions first, which for bool operands is the integral
    // promotion [conv.prom]/6 to {0, 1} — so `a ^ b` over two bools is
    // exactly {0, 1}, the set this enumeration produces.
    std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
    std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
    if (Left && Right && Left->Exact && Right->Exact &&
        Left->Exact->size() * Right->Exact->size() <= 256) {
      std::vector<int64_t> Values;
      for (int64_t A : *Left->Exact)
        for (int64_t B : *Right->Exact)
          Values.push_back(A ^ B);
      std::sort(Values.begin(), Values.end());
      Values.erase(std::unique(Values.begin(), Values.end()), Values.end());
      return SignedWindow{Values.front(), Values.back(), Values};
    }
    return std::nullopt;
  }
  if (Bin->getOpcode() == clang::BO_Div || Bin->getOpcode() == clang::BO_Rem) {
    std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
    std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
    if (!Left || !Right || !(Right->Lo > 0 || Right->Hi < 0) ||
        Left->Lo == std::numeric_limits<int64_t>::min())
      return std::nullopt;
    if (Bin->getOpcode() == clang::BO_Div) {
      int64_t Corners[4] = {Left->Lo / Right->Lo, Left->Lo / Right->Hi,
                            Left->Hi / Right->Lo, Left->Hi / Right->Hi};
      return SignedWindow{*std::min_element(Corners, Corners + 4),
                          *std::max_element(Corners, Corners + 4)};
    }
    int64_t MaxAbsDivisor =
        std::max(std::llabs(Right->Lo), std::llabs(Right->Hi));
    int64_t Lo =
        Left->Lo < 0 ? std::max(Left->Lo, -(MaxAbsDivisor - 1)) : 0;
    int64_t Hi =
        Left->Hi > 0 ? std::min(Left->Hi, MaxAbsDivisor - 1) : 0;
    return SignedWindow{Lo, Hi};
  }
  if (Bin->getOpcode() == clang::BO_Shr) {
    std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
    std::optional<int64_t> Shift =
        integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    if (Left && Left->Lo >= 0 && Shift && *Shift >= 0 && *Shift <= 31)
      return SignedWindow{Left->Lo >> *Shift, Left->Hi >> *Shift};
    return std::nullopt;
  }
  if (Bin->getOpcode() == clang::BO_Shl) {
    std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
    std::optional<int64_t> Shift =
        integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    if (Left && Left->Lo >= 0 && Shift && *Shift >= 0 && *Shift <= 31 &&
        Left->Hi <= (std::numeric_limits<int32_t>::max() >> *Shift))
      return SignedWindow{Left->Lo << *Shift, Left->Hi << *Shift};
  }
  return std::nullopt;
}

std::optional<SignedWindow>
transferSubscript(const clang::Expr *Root,
                  const OperandWindowFn &operandWindow) {
  const clang::Expr *Bare = Root->IgnoreParenImpCasts();
  const clang::Expr *SeqBase = nullptr;
  const clang::Expr *SeqIndex = nullptr;
  if (const auto *Sub = clang::dyn_cast<clang::ArraySubscriptExpr>(Bare)) {
    SeqBase = Sub->getBase();
    SeqIndex = Sub->getIdx();
  } else if (const auto *Op =
                 clang::dyn_cast<clang::CXXOperatorCallExpr>(Bare)) {
    if (Op->getOperator() == clang::OO_Subscript && Op->getNumArgs() == 2) {
      SeqBase = Op->getArg(0);
      SeqIndex = Op->getArg(1);
    }
  }
  if (!SeqBase || !SeqIndex)
    return std::nullopt;
  if (std::optional<std::vector<int64_t>> Members =
          localArrayLiteralMembers(SeqBase)) {
    if (std::optional<SignedWindow> IdxWindow =
            operandWindow(SeqIndex->IgnoreParenCasts())) {
      if (IdxWindow->Lo >= 0 &&
          IdxWindow->Hi < static_cast<int64_t>(Members->size())) {
        std::vector<int64_t> Sorted(*Members);
        std::sort(Sorted.begin(), Sorted.end());
        Sorted.erase(std::unique(Sorted.begin(), Sorted.end()), Sorted.end());
        return SignedWindow{Sorted.front(), Sorted.back(), Sorted};
      }
    }
  }
  return std::nullopt;
}

std::optional<SignedWindow>
transferStringByte(clang::ASTContext &Context, const ConstructionSite &Site,
                   const clang::Expr *Root,
                   const OperandWindowFn &operandWindow) {
  // A character read reaches this arm through the conversion that gives
  // it an integer value — `static_cast<unsigned char>(s[0])` is an
  // explicit cast, which IgnoreParenImpCasts leaves in place, so the
  // explicit casts come off here as well.
  const clang::Expr *Bare = Root->IgnoreParenCasts();
  const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(Bare);
  if (!Op || Op->getOperator() != clang::OO_Subscript || Op->getNumArgs() != 2)
    return std::nullopt;
  const clang::Expr *SeqBase = Op->getArg(0);
  if (!SeqBase->getType()->isRecordType())
    return std::nullopt;

  // The receiver's own image has to be one exact string; only then does
  // a position of it name one byte ([string.access]: operator[](pos)
  // returns the character at pos, and for pos < size() that is the
  // string's own pos-th character).
  std::optional<StringImage> Sequence =
      deriveStringImage(Context, SeqBase, Site);
  if (!Sequence || !Sequence->ExactValue)
    return std::nullopt;

  std::optional<SignedWindow> Index =
      operandWindow(Op->getArg(1)->IgnoreParenCasts());
  if (!Index || Index->Lo < 0 ||
      Index->Hi >= static_cast<int64_t>(Sequence->ExactValue->size()))
    return std::nullopt;

  // Which integer a character carries depends on the conversion written
  // around it: through `unsigned char` a byte is [0, 255], and through a
  // signed char type the high bytes are negative ([conv.integral]). The
  // conversion the source names decides; when the read is left as the
  // plain character type, the platform's own char signedness decides.
  bool ReadAsUnsigned = Root->getType()->isUnsignedIntegerType();
  if (const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(
          Root->IgnoreParenImpCasts()))
    ReadAsUnsigned = Cast->getTypeAsWritten()->isUnsignedIntegerType();
  else if (SeqBase->getType()->isRecordType())
    ReadAsUnsigned = !Context.getLangOpts().CharIsSigned;

  // Every position the index can take contributes its own byte.
  std::vector<int64_t> Bytes;
  for (int64_t I = Index->Lo; I <= Index->Hi; ++I) {
    char Byte = (*Sequence->ExactValue)[static_cast<size_t>(I)];
    Bytes.push_back(ReadAsUnsigned
                        ? static_cast<int64_t>(static_cast<unsigned char>(Byte))
                        : static_cast<int64_t>(static_cast<signed char>(Byte)));
  }
  std::sort(Bytes.begin(), Bytes.end());
  Bytes.erase(std::unique(Bytes.begin(), Bytes.end()), Bytes.end());
  return SignedWindow{Bytes.front(), Bytes.back(), Bytes};
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
