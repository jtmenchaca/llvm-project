#include "DeclaredJudgment/Numeric/TransferArms.h"
#include "DeclaredJudgment/Numeric/Boolean.h"
#include "DeclaredJudgment/Numeric/SequenceWrites.h"
#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "DeclaredJudgment/FlowFacts/OptionalDeref.h"
#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclaredJudgment/Pattern/Derive.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "DeclaredRefinement.h"
#include "RelationalFacts.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/Support/Casting.h"
#include "llvm/Support/MathExtras.h"
#include <algorithm>
#include <cmath>
#include <functional>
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
  // A receiver whose own declaration proves it EMPTY answers the
  // default and nothing else: [optional.observe]'s value_or is
  // `has_value() ? **this : static_cast<T>(...)`, and with has_value()
  // provably false the result is exactly the default's own value — a
  // fully-known construction, owed its exact set rather than a hull.
  if (isProvablyEmptyOptionalLocal(Ref->getDecl()))
    return SignedWindow{*Default, *Default, std::vector<int64_t>{*Default}};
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
    // Both operands fully known: every pair they can jointly take
    // contributes its own result, so the bitwise and/or of two exact sets
    // is itself exact — the same enumeration the exclusive-or arm below
    // already performs, for the same reason. Read FIRST: the
    // literal-mask arm underneath needs one side to be a literal, which
    // a byte-assembly chain (`(b[0] << 24) | (b[1] << 16) | ...`) never
    // has, so a fully-determined assembly answered nothing at all.
    {
      std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
      std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
      if (Left && Right && Left->Exact && Right->Exact &&
          Left->Exact->size() * Right->Exact->size() <= 256) {
        std::vector<int64_t> Values;
        for (int64_t A : *Left->Exact)
          for (int64_t B : *Right->Exact)
            Values.push_back(Bin->getOpcode() == clang::BO_And ? (A & B)
                                                               : (A | B));
        std::sort(Values.begin(), Values.end());
        Values.erase(std::unique(Values.begin(), Values.end()), Values.end());
        return SignedWindow{Values.front(), Values.back(), Values};
      }
    }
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
    if (Left && Left->Lo >= 0 && Shift && *Shift >= 0 && *Shift <= 31) {
      SignedWindow Out{Left->Lo >> *Shift, Left->Hi >> *Shift};
      // A shift is monotone on non-negative operands, so an exact
      // operand set stays exact — shifting each member is the whole
      // result set. Without this a fully-known byte assembly arrives as
      // its hull and states a set wider than the program computes.
      if (Left->Exact) {
        std::vector<int64_t> Values;
        for (int64_t Member : *Left->Exact)
          Values.push_back(Member >> *Shift);
        std::sort(Values.begin(), Values.end());
        Values.erase(std::unique(Values.begin(), Values.end()), Values.end());
        Out.Exact = Values;
      }
      return Out;
    }
    return std::nullopt;
  }
  if (Bin->getOpcode() == clang::BO_Shl) {
    std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
    std::optional<int64_t> Shift =
        integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    if (Left && Left->Lo >= 0 && Shift && *Shift >= 0 && *Shift <= 31 &&
        Left->Hi <= (std::numeric_limits<int32_t>::max() >> *Shift)) {
      SignedWindow Out{Left->Lo << *Shift, Left->Hi << *Shift};
      if (Left->Exact) {
        std::vector<int64_t> Values;
        for (int64_t Member : *Left->Exact)
          Values.push_back(Member << *Shift);
        std::sort(Values.begin(), Values.end());
        Values.erase(std::unique(Values.begin(), Values.end()), Values.end());
        Out.Exact = Values;
      }
      return Out;
    }
  }
  return std::nullopt;
}

// sequenceBracedElements is declared in TransferArms.h rather than kept
// file-local: the FLOAT axis reads the same construction, since what a
// `std::vector<double>`'s own braced list states about a position is the
// same statement a `std::vector<int32_t>`'s does, and the integer axis's
// element reader carries a SignedWindow that cannot answer a double.

/// The braced element list a sequence container was built from, reached
/// through the construction wrapping [dcl.init.list] puts around it.
/// `std::vector<int32_t> v{a, b, c}` and `std::array<int32_t, 3>{1, 2, 3}`
/// both arrive here; the peel is the same chain
/// localArrayLiteralMembers (WindowNarrowing/Membership.cpp) already
/// walks — ExprWithCleanups, a one-argument CXXConstructExpr, the
/// CXXStdInitializerListExpr, the materialized temporary — and the
/// single-list nesting std::array's aggregate initialization adds.
///
/// Only the list is returned; what each element MEANS is the caller's
/// question, which is the whole reason this is separate from
/// localArrayLiteralMembers: that reader answers only when every element
/// is a plain integer LITERAL, so a vector built from guarded parameters
/// (`std::vector<int32_t> v{a, b, c}`) read back nothing at all.
const clang::InitListExpr *sequenceBracedElements(const clang::Expr *E) {
  const clang::Expr *Init = E->IgnoreParenImpCasts();
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Init)) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->hasInit())
      return nullptr;
    Init = Var->getInit();
  }
  for (;;) {
    Init = Init->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Init)) {
      Init = Cleanups->getSubExpr();
    } else if (const auto *Construct =
                   clang::dyn_cast<clang::CXXConstructExpr>(Init);
               Construct && Construct->getNumArgs() == 1) {
      Init = Construct->getArg(0);
    } else if (const auto *StdList =
                   clang::dyn_cast<clang::CXXStdInitializerListExpr>(Init)) {
      Init = StdList->getSubExpr();
    } else if (const auto *Materialize =
                   clang::dyn_cast<clang::MaterializeTemporaryExpr>(Init)) {
      Init = Materialize->getSubExpr();
    } else if (const auto *Bound =
                   clang::dyn_cast<clang::CXXBindTemporaryExpr>(Init)) {
      Init = Bound->getSubExpr();
    } else if (const auto *Functional =
                   clang::dyn_cast<clang::CXXFunctionalCastExpr>(Init)) {
      // `std::array<int32_t, 3>{1, 2, 3}` written as a TYPE NAME plus
      // braces. std::array is an aggregate with no constructors, so the
      // braced form is not a constructor call at all — it is a functional
      // cast wrapping the aggregate's own InitListExpr, a node neither
      // the CXXConstructExpr nor the CXXBindTemporaryExpr branch above
      // reaches. Without this peel a structured binding over that array
      // (`auto [a, b, c] = std::array<int32_t, 3>{1, 2, 3}`) found no
      // element list, so each name carried nothing even though every
      // element is a literal.
      // The same written form for a type that DOES have a constructor
      // taking the braced list arrives as a CXXTemporaryObjectExpr, which
      // IS-A CXXConstructExpr and so is already peeled by the branch
      // above.
      Init = Functional->getSubExpr();
    } else {
      break;
    }
  }
  const auto *List = clang::dyn_cast<clang::InitListExpr>(Init);
  while (List && List->getNumInits() == 1 &&
         clang::isa<clang::InitListExpr>(
             List->getInit(0)->IgnoreParenImpCasts()))
    List = clang::cast<clang::InitListExpr>(
        List->getInit(0)->IgnoreParenImpCasts());
  if (!List || List->getNumInits() == 0)
    return nullptr;
  return List;
}

namespace {

/// Walks Body looking for anything before UseLoc that can change what
/// Container holds. The walk itself is sequenceWrittenBefore
/// (FlowFacts/ReadGuards.h): the FlowFacts element reader asks exactly
/// the same question — a container the walk answers true for has
/// contents no construction and no declared type states — so the one
/// walk serves both rather than each keeping its own copy.
bool sequenceMutatedBefore(const clang::Stmt &Body, const clang::VarDecl &Container,
                           clang::SourceLocation UseLoc,
                           const clang::SourceManager &SM) {
  return sequenceWrittenBefore(Body, Container, UseLoc, SM);
}

/// One integer value an expression names at COMPILE TIME — a literal,
/// or a `constexpr`/`const` integer local read through its own
/// initializer. [expr.const] makes such a name a constant expression, so
/// `constexpr int32_t n = 9; std::vector<int32_t> v(n)` states a length
/// of exactly 9 the same way the literal spelling does.
///
/// Kept separate from integerLiteralValue deliberately: that reader is
/// also the test for "this operand is a literal rather than a name",
/// which several guard-shape recognizers depend on, and folding names
/// into it would change what those recognize.
std::optional<int64_t> constantIntegerValue(const clang::Expr *E) {
  if (std::optional<int64_t> Literal = integerLiteralValue(E))
    return Literal;
  const clang::Expr *Bare = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Bare);
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->hasInit())
    return std::nullopt;
  if (!Var->isConstexpr() && !Var->getType().isConstQualified())
    return std::nullopt;
  if (!Var->getType()->isIntegerType())
    return std::nullopt;
  return integerLiteralValue(Var->getInit()->IgnoreParenImpCasts());
}

/// True when every write to Container before UseLoc leaves its LENGTH
/// alone. The whole-range algorithms write THROUGH a range — [alg.fill],
/// [numeric.iota] ("assigns ... to every iterator"), [alg.transform] and
/// the permutations all operate on `[first, last)` and none of them
/// inserts or erases — and a `v[K] = x` assigns to a position that
/// already exists. So the construction's own count still states the
/// length after any of them, even though it no longer states the
/// contents.
///
/// False the moment a write is not one of those, since resize, insert,
/// erase, push_back and clear all change the count.
bool sequenceLengthPreservedBefore(const clang::Stmt &Body,
                                   const clang::VarDecl &Container,
                                   clang::SourceLocation UseLoc,
                                   const clang::SourceManager &SM) {
  bool Preserved = true;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || !Preserved)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    auto names = [&](const clang::Expr *E) {
      const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
      return Ref && Ref->getDecl() == &Container;
    };
    // A subscript assignment writes a position that already exists.
    if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
        Assign && Assign->isAssignmentOp()) {
      const clang::Expr *LHS = Assign->getLHS()->IgnoreParenImpCasts();
      if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(LHS);
          Sub && Sub->getOperator() == clang::OO_Subscript &&
          Sub->getNumArgs() == 2 && names(Sub->getArg(0))) {
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
    }
    // A member call that is not a const reader can resize.
    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      if (Method && names(MemberCall->getImplicitObjectArgument()) &&
          (!Method->getIdentifier() ||
           !isConstSequenceReader(Method->getName())))
        Preserved = false;
    }
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      // The algorithm's name for both spellings — a ranges niebloid's
      // callee decl is an unnamed `operator()`, so asking it directly read
      // every `std::ranges::` algorithm as an unrecognized call and
      // declared the length changed.
      const llvm::StringRef Algorithm = algorithmCalleeName(Call);
      // Leaves the COUNT alone: an algorithm that only reads the range,
      // one that only reorders it, and one that assigns through
      // `[first, last)` without inserting or erasing. Everything else —
      // resize, insert, erase, push_back, clear — changes how many
      // elements there are.
      const bool LengthUntouched =
          !Algorithm.empty() &&
          (isReadOnlyAlgorithm(Algorithm) || isPermutingAlgorithm(Algorithm) ||
           Algorithm == "fill" || Algorithm == "fill_n" ||
           Algorithm == "iota" || Algorithm == "transform" ||
           Algorithm == "copy" || Algorithm == "replace" ||
           Algorithm == "generate" || Algorithm == "swap_ranges");
      if (!LengthUntouched) {
        for (const clang::Expr *Arg : Call->arguments()) {
          const clang::Expr *Bare = Arg->IgnoreParenImpCasts();
          if (names(Bare))
            Preserved = false;
          if (const auto *Iter = clang::dyn_cast<clang::CXXMemberCallExpr>(Bare))
            if (names(Iter->getImplicitObjectArgument()))
              Preserved = false;
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  return Preserved;
}

/// The number of elements a sequence container's construction states,
/// for the shapes whose length is written in the source: a braced list
/// (its own element count) and the count-and-value constructor
/// `std::vector<int32_t> v(3, 0)` ([sequence.reqmts]: the constructor
/// taking (n, t) leaves the container holding n copies of t). Reads
/// through a named local's initializer, and answers nothing once
/// anything before UseLoc can have RESIZED the container.
///
/// A write that only changes the CONTENTS — a fill, an iota, a
/// transform, a sort, a `v[K] = x` — leaves the count exactly as the
/// construction set it, so the length still reads through it. That is a
/// weaker condition than the contents question asks, and the right one
/// here: this reader answers how MANY, not which values.
std::optional<int64_t> sequenceConstructedLength(const clang::Expr *Sequence,
                                                 const clang::CompoundStmt *Body,
                                                 clang::SourceLocation UseLoc) {
  const clang::Expr *E = Sequence->IgnoreParenImpCasts();
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->hasInit() || !Body)
      return std::nullopt;
    if (!sequenceLengthPreservedBefore(
            *Body, *Var, UseLoc, Var->getASTContext().getSourceManager()))
      return std::nullopt;
    E = Var->getInit()->IgnoreParenImpCasts();
  }
  if (const clang::InitListExpr *List = sequenceBracedElements(E))
    return static_cast<int64_t>(List->getNumInits());
  // `std::vector<int32_t> v(3, 0)` — a CXXConstructExpr with a count
  // argument, not a braced list.
  const clang::Expr *Cursor = E;
  for (int Steps = 0; Steps < 4; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Cursor)) {
      Cursor = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  // Both `v(n, t)` and the count-only `v(n)` state the length: the
  // second leaves n value-initialized elements ([sequence.reqmts]).
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor);
      Construct && Construct->getNumArgs() >= 1 &&
      !clang::isa<clang::CXXStdInitializerListExpr>(
          Construct->getArg(0)->IgnoreParenImpCasts())) {
    if (std::optional<int64_t> Count =
            constantIntegerValue(Construct->getArg(0)->IgnoreParenImpCasts()))
      if (*Count >= 0)
        return Count;
  }
  return std::nullopt;
}

/// The length of a std::span view, read from how the view was written:
/// `std::span{v}` covers the whole of v ([span.cons]: the range
/// constructor's size is the range's size), and `.subspan(Offset)` /
/// `.subspan(Offset, Count)` narrow it the way [span.sub] states — the
/// first to `size() - Offset`, the second to exactly `Count`.
std::optional<int64_t> spanViewLength(const clang::Expr *View,
                                      const OperandWindowFn &operandWindow,
                                      const clang::CompoundStmt *Body,
                                      clang::SourceLocation UseLoc) {
  (void)operandWindow;
  const clang::Expr *E = View->IgnoreParenImpCasts();
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->hasInit())
      return std::nullopt;
    E = Var->getInit()->IgnoreParenImpCasts();
  }
  for (int Steps = 0; Steps < 6; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E)) {
      E = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Bound = clang::dyn_cast<clang::CXXBindTemporaryExpr>(E)) {
      E = Bound->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  // `.subspan(...)` on a view whose own length this reader knows.
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(E)) {
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (Method && Method->getIdentifier() && Method->getName() == "subspan" &&
        MemberCall->getNumArgs() >= 1) {
      std::optional<int64_t> Base = spanViewLength(
          MemberCall->getImplicitObjectArgument(), operandWindow, Body, UseLoc);
      std::optional<int64_t> Offset =
          integerLiteralValue(MemberCall->getArg(0)->IgnoreParenImpCasts());
      if (!Offset || *Offset < 0)
        return std::nullopt;
      if (MemberCall->getNumArgs() >= 2) {
        // The two-argument form's length is Count itself, but only when
        // the call is in range: [span.sub] makes Count > size() - Offset
        // undefined, and a length read off an undefined call states
        // nothing.
        std::optional<int64_t> Count =
            integerLiteralValue(MemberCall->getArg(1)->IgnoreParenImpCasts());
        if (!Count || *Count < 0 || !Base || *Offset + *Count > *Base)
          return std::nullopt;
        return Count;
      }
      if (!Base || *Offset > *Base)
        return std::nullopt;
      return *Base - *Offset;
    }
  }
  // `std::span{v}` — the construction over a container whose own length
  // the construction states.
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E);
      Construct && Construct->getNumArgs() >= 1)
    return sequenceConstructedLength(Construct->getArg(0), Body, UseLoc);
  if (const auto *Temporary = clang::dyn_cast<clang::CXXTemporaryObjectExpr>(E);
      Temporary && Temporary->getNumArgs() >= 1)
    return sequenceConstructedLength(Temporary->getArg(0), Body, UseLoc);
  return std::nullopt;
}

/// True when the two arguments are `c.begin()` and `c.end()` on
/// Container — the WHOLE range, which is what makes a fill state every
/// element. A partial range (`v.begin() + 1`) covers a sub-list this
/// does not read.
bool isWholeRangeOf(const clang::Expr *FirstArg, const clang::Expr *LastArg,
                    const clang::VarDecl &Container) {
  if (!FirstArg || !LastArg)
    return false;
  auto endpoint = [&](const clang::Expr *Arg, llvm::StringRef Wanted) {
    const auto *MemberCall =
        clang::dyn_cast<clang::CXXMemberCallExpr>(Arg->IgnoreParenImpCasts());
    if (!MemberCall || MemberCall->getNumArgs() != 0)
      return false;
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (!Method || !Method->getIdentifier() || Method->getName() != Wanted)
      return false;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        MemberCall->getImplicitObjectArgument()->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == &Container;
  };
  return endpoint(FirstArg, "begin") && endpoint(LastArg, "end");
}

/// True when Arg is a bare name designating Container — how the RANGES
/// spelling of an algorithm names the whole range ([alg.fill]'s own
/// `ranges::fill(R&& r, const T& value)` takes the range itself, which
/// [range.access] makes the whole of it). The iterator-pair spelling's
/// own whole-range test is isWholeRangeOf just above; this is the same
/// question for the other spelling.
bool namesContainerExpr(const clang::Expr *Arg,
                        const clang::VarDecl &Container) {
  if (!Arg)
    return false;
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Arg->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == &Container;
}

/// True when some statement strictly between AfterLoc and UseLoc can
/// change what Container holds, ignoring Exempt (the statement AfterLoc
/// belongs to) and ignoring permuting algorithms — a reorder of a range
/// whose elements are all one value leaves that same value everywhere.
bool writtenBetween(const clang::Stmt &Body, const clang::VarDecl &Container,
                    const clang::Stmt *Exempt, clang::SourceLocation AfterLoc,
                    clang::SourceLocation UseLoc,
                    const clang::SourceManager &SM) {
  bool Written = false;
  std::function<void(const clang::Stmt *)> scan = [&](const clang::Stmt *S) {
    if (!S || Written)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    const bool AfterTheFill =
        S != Exempt && S->getBeginLoc().isValid() && AfterLoc.isValid() &&
        SM.isBeforeInTranslationUnit(AfterLoc, S->getBeginLoc());
    if (AfterTheFill) {
      auto names = [&](const clang::Expr *E) {
        const auto *Ref =
            clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
        return Ref && Ref->getDecl() == &Container;
      };
      if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
        const clang::FunctionDecl *Callee = Call->getDirectCallee();
        // A subscript READ is not a write of its receiver: `v[0]` used as
        // a value only reads the element, even though the non-const
        // overload returns a mutable reference. The write spelling —
        // `v[i] = x` — is an assignment whose LHS is that subscript, and
        // the assignment arms below count THAT. Counting the bare read
        // here disqualified a fill by the very read being derived.
        const auto *AsOperator = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
        const bool SubscriptRead =
            AsOperator && AsOperator->getOperator() == clang::OO_Subscript;
        // A permutation of a range whose every element is one value
        // leaves that value everywhere; an algorithm that only reads the
        // range leaves it untouched outright. Neither disturbs the fill.
        const bool Harmless =
            Callee && Callee->getIdentifier() &&
            (isPermutingAlgorithm(Callee->getName()) ||
             isReadOnlyAlgorithm(Callee->getName()));
        if (!SubscriptRead && !Harmless) {
          for (const clang::Expr *Arg : Call->arguments()) {
            const clang::Expr *Bare = Arg->IgnoreParenImpCasts();
            if (names(Bare))
              Written = true;
            if (const auto *Iter =
                    clang::dyn_cast<clang::CXXMemberCallExpr>(Bare))
              if (names(Iter->getImplicitObjectArgument()))
                Written = true;
          }
        }
        // A class-typed element's `v[i] = x` is an `operator=` CALL whose
        // first argument is the subscript — the BinaryOperator arm below
        // never sees it, so it is counted here.
        if (AsOperator && AsOperator->getOperator() == clang::OO_Equal &&
            AsOperator->getNumArgs() == 2) {
          if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(
                  AsOperator->getArg(0)->IgnoreParenImpCasts());
              Sub && Sub->getOperator() == clang::OO_Subscript &&
              Sub->getNumArgs() == 2 && names(Sub->getArg(0)))
            Written = true;
        }
      }
      if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
          Assign && Assign->isAssignmentOp()) {
        const clang::Expr *LHS = Assign->getLHS()->IgnoreParenImpCasts();
        if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(LHS);
            Sub && Sub->getOperator() == clang::OO_Subscript &&
            Sub->getNumArgs() == 2 && names(Sub->getArg(0)))
          Written = true;
      }
    }
    for (const clang::Stmt *Child : S->children())
      scan(Child);
  };
  scan(&Body);
  return Written;
}

/// The element count a container's own INITIALIZER states — the braced
/// list's length, or the count-and-value constructor's own n. The same
/// answer sequenceConstructedLength gives, reached from the initializer
/// directly rather than from a name, since the caller here already holds
/// the VarDecl and has settled the write question its own way.
std::optional<int64_t>
sequenceConstructedLengthOfInit(const clang::Expr *Init) {
  const clang::Expr *E = Init->IgnoreParenImpCasts();
  if (const clang::InitListExpr *List = sequenceBracedElements(E))
    return static_cast<int64_t>(List->getNumInits());
  const clang::Expr *Cursor = E;
  for (int Steps = 0; Steps < 4; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Cursor)) {
      Cursor = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  // Both `v(n, t)` and the count-only `v(n)` state the length: the
  // second leaves n value-initialized elements ([sequence.reqmts]).
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor);
      Construct && Construct->getNumArgs() >= 1 &&
      !clang::isa<clang::CXXStdInitializerListExpr>(
          Construct->getArg(0)->IgnoreParenImpCasts())) {
    if (std::optional<int64_t> Count =
            constantIntegerValue(Construct->getArg(0)->IgnoreParenImpCasts()))
      if (*Count >= 0)
        return Count;
  }
  return std::nullopt;
}

/// The container a std::span local views, when the view was built
/// directly over a named one — `std::span<int32_t> view{owner}`.
/// [span.cons]'s range constructor makes the view refer to that range's
/// elements, so every question about what the view holds is a question
/// about the owner's storage. nullptr when Var is not a span, or when
/// the view was not written over a plain name.
const clang::VarDecl *spanViewOwner(const clang::VarDecl &Var) {
  const clang::CXXRecordDecl *Record =
      Var.getType().getNonReferenceType().getCanonicalType()
          ->getAsCXXRecordDecl();
  if (!Record || Record->getQualifiedNameAsString() != "std::span")
    return nullptr;
  if (!Var.hasInit())
    return nullptr;
  const clang::Expr *Init = Var.getInit()->IgnoreParenImpCasts();
  for (int Steps = 0; Steps < 6; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Init)) {
      Init = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Bound = clang::dyn_cast<clang::CXXBindTemporaryExpr>(Init)) {
      Init = Bound->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
        Construct && Construct->getNumArgs() >= 1) {
      Init = Construct->getArg(0)->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Init);
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
}

/// The right-hand side of the LAST `Container[Index] = ...` before
/// UseLoc, or nullptr when no such write exists. What that expression
/// evaluates to is what the position holds at the read: [expr.ass]
/// stores the right operand's value in the left operand's object, and no
/// statement between the write and the read touched it (the walk refuses
/// otherwise).
///
/// Only a literal index counts on either side: two subscripts name the
/// same position only when both are compile-time constants. Answers
/// nullptr the moment anything OTHER than a same-position write can have
/// changed the container in between — a whole-range algorithm, a resize,
/// a pass by non-const reference — since any of those may have moved or
/// replaced the value the write put there.
const clang::Expr *lastWriteToSlot(const clang::Stmt &Body,
                                   const clang::VarDecl &Container,
                                   int64_t Index, clang::SourceLocation UseLoc,
                                   const clang::SourceManager &SM) {
  const clang::Expr *Value = nullptr;
  clang::SourceLocation ValueLoc;
  bool Disturbed = false;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    auto names = [&](const clang::Expr *E) {
      const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
      return Ref && Ref->getDecl() == &Container;
    };
    // `v[K] = expr` — the one shape that states a position's value.
    if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
        Assign && Assign->getOpcode() == clang::BO_Assign) {
      const clang::Expr *LHS = Assign->getLHS()->IgnoreParenImpCasts();
      const clang::Expr *Base = nullptr;
      const clang::Expr *Slot = nullptr;
      if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(LHS);
          Sub && Sub->getOperator() == clang::OO_Subscript &&
          Sub->getNumArgs() == 2) {
        Base = Sub->getArg(0);
        Slot = Sub->getArg(1);
      } else if (const auto *Sub =
                     clang::dyn_cast<clang::ArraySubscriptExpr>(LHS)) {
        Base = Sub->getBase();
        Slot = Sub->getIdx();
      }
      if (Base && Slot && names(Base)) {
        std::optional<int64_t> At = integerLiteralValue(Slot->IgnoreParenCasts());
        if (!At) {
          // A variable index may be this position, so the write is not
          // readable and the container is no longer stated here.
          Disturbed = true;
        } else if (*At == Index) {
          if (!ValueLoc.isValid() ||
              SM.isBeforeInTranslationUnit(ValueLoc, S->getBeginLoc())) {
            Value = Assign->getRHS();
            ValueLoc = S->getBeginLoc();
          }
        }
        // A write to a DIFFERENT literal position says nothing about
        // this one and leaves it alone.
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
    }
    // Anything else that can reach the container's contents disqualifies
    // the read: it may have moved or replaced what the write stored. An
    // algorithm that only READS the range is not one of those — it
    // computes a value from the elements and leaves them where they are.
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      // A bare `v[i]` READ leaves the container exactly as it was —
      // [sequence.reqmts] gives `operator[](n)` a reference to the n-th
      // element, and obtaining a reference stores nothing. The read is
      // spelled as a CXXOperatorCallExpr, which IS-A CallExpr, so without
      // this test the read being derived named the container in the
      // argument loop below and disturbed its own write: `v[2] = x;
      // int32_t readBack = v[2];` lost the write [expr.ass] states.
      // The WRITE spelling is an assignment over that subscript, which
      // the arm above already reads, and the class-typed element's
      // `operator=` spelling is counted just below.
      const auto *AsOperator = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
      const bool SubscriptRead =
          AsOperator && AsOperator->getOperator() == clang::OO_Subscript &&
          AsOperator->getNumArgs() == 2;
      const bool ReadOnly = Callee && Callee->getIdentifier() &&
                            isReadOnlyAlgorithm(Callee->getName());
      if (!SubscriptRead && !ReadOnly) {
        for (const clang::Expr *Arg : Call->arguments()) {
          const clang::Expr *Bare = Arg->IgnoreParenImpCasts();
          if (names(Bare))
            Disturbed = true;
          if (const auto *Iter = clang::dyn_cast<clang::CXXMemberCallExpr>(Bare))
            if (names(Iter->getImplicitObjectArgument()))
              Disturbed = true;
        }
      }
      // A class-typed element's `v[K] = x` is an `operator=` CALL whose
      // first argument is the subscript. It is a same-position WRITE when
      // the index matches, and a disturbance when it does not — the same
      // two answers the BinaryOperator arm above gives its own spelling.
      if (AsOperator && AsOperator->getOperator() == clang::OO_Equal &&
          AsOperator->getNumArgs() == 2) {
        if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(
                AsOperator->getArg(0)->IgnoreParenImpCasts());
            Sub && Sub->getOperator() == clang::OO_Subscript &&
            Sub->getNumArgs() == 2 && names(Sub->getArg(0))) {
          std::optional<int64_t> At =
              integerLiteralValue(Sub->getArg(1)->IgnoreParenCasts());
          if (!At) {
            Disturbed = true;
          } else if (*At == Index) {
            if (!ValueLoc.isValid() ||
                SM.isBeforeInTranslationUnit(ValueLoc, S->getBeginLoc())) {
              Value = AsOperator->getArg(1);
              ValueLoc = S->getBeginLoc();
            }
          }
        }
      }
    }
    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      if (Method && names(MemberCall->getImplicitObjectArgument()) &&
          (!Method->getIdentifier() ||
           !isConstSequenceReader(Method->getName())))
        Disturbed = true;
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (Disturbed)
    return nullptr;
  return Value;
}

/// What a whole-range `std::fill` before UseLoc leaves the container
/// holding. [alg.fill] states the effect as assigning the value "to
/// every iterator in the range [first, last)", so after it EVERY element
/// is that one value — the element set is a singleton and the length is
/// whatever it already was.
///
/// Answers only when the fill is the LAST write before the read: an
/// earlier fill followed by anything else no longer states the contents.
/// Also only when the filled value's own window is derivable, and only
/// for a whole-range fill over this container.
std::optional<SequenceElements>
filledElementWindow(const clang::Stmt &Body, const clang::VarDecl &Container,
                    const OperandWindowFn &operandWindow,
                    clang::SourceLocation UseLoc,
                    const clang::SourceManager &SM) {
  const clang::CallExpr *LastFill = nullptr;
  clang::SourceLocation LastFillLoc;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      // Both spellings [alg.fill] declares. `std::fill(v.begin(), v.end(),
      // x)` names the range by its iterator pair; `std::ranges::fill(v, x)`
      // names the container itself and is a niebloid, so its callee decl
      // carries no identifier and this walk found no fill at all for it.
      const unsigned FillArgs = algorithmArgCount(Call);
      const bool WholeRange =
          (FillArgs == 3 && isWholeRangeOf(algorithmArg(Call, 0),
                                           algorithmArg(Call, 1), Container)) ||
          (FillArgs == 2 && namesContainerExpr(algorithmArg(Call, 0), Container));
      if (algorithmCalleeName(Call) == "fill" && WholeRange) {
        // The latest such call wins — a later fill overwrites an earlier.
        if (!LastFillLoc.isValid() ||
            SM.isBeforeInTranslationUnit(LastFillLoc, Call->getBeginLoc())) {
          LastFill = Call;
          LastFillLoc = Call->getBeginLoc();
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (!LastFill)
    return std::nullopt;

  // Writes BEFORE the fill do not matter — the fill overwrote whatever
  // they left. What disqualifies the fill is a write strictly AFTER it
  // and before the read. A permutation is allowed among those: reordering
  // a range whose every element is one value leaves that same value
  // everywhere.
  if (writtenBetween(Body, Container, LastFill, LastFillLoc, UseLoc, SM))
    return std::nullopt;

  // The filled VALUE is the last argument in both spellings — argument 2
  // of `fill(first, last, value)` and argument 1 of `ranges::fill(r,
  // value)` — counted through algorithmArgCount so the niebloid's own
  // object argument is not one of them.
  const clang::Expr *ValueArg =
      algorithmArg(LastFill, algorithmArgCount(LastFill) - 1);
  if (!ValueArg)
    return std::nullopt;
  std::optional<SignedWindow> Value =
      operandWindow(ValueArg->IgnoreParenImpCasts());
  if (!Value || Value->Lo > Value->Hi)
    return std::nullopt;

  // The length the construction stated, which the fill leaves alone
  // ([alg.fill] writes through the range, it does not resize).
  std::optional<int64_t> Length = std::nullopt;
  if (Container.hasInit())
    Length = sequenceConstructedLengthOfInit(Container.getInit());

  SequenceElements Out;
  Out.Element = *Value;
  if (Length) {
    Out.Length = *Length;
    Out.Each.assign(static_cast<size_t>(*Length), *Value);
    return Out;
  }
  // A length the construction does not state — `std::vector<int32_t>
  // filled(ages.size())`, sized from a runtime count — does not stop the
  // fill from stating the CONTENTS. [alg.fill] assigns the value to every
  // iterator in the range, so every element is that one value however many
  // there are; only the per-position list and the count are unstated, which
  // is exactly what FromWrite records. Declining outright here left every
  // sizing-constructor container unread even though the fill states its
  // element set exactly.
  Out.Length = 0;
  Out.FromWrite = true;
  return Out;
}

/// What a whole-range `std::iota` before UseLoc leaves the container
/// holding. [numeric.iota] states the effect as "assigns value to
/// *first, then increments value and repeats" over `[first, last)`, so
/// after it position K holds Start + K exactly, and the element set is
/// the run Start .. Start + Length − 1.
///
/// Only for a literal starting value and a construction whose length is
/// known — the run's endpoints are not stated otherwise. The same
/// last-write rule the fill reader applies: anything writing the
/// container after the iota takes the contents away again.
std::optional<SequenceElements>
iotaElementWindow(const clang::Stmt &Body, const clang::VarDecl &Container,
                  clang::SourceLocation UseLoc,
                  const clang::SourceManager &SM) {
  const clang::CallExpr *LastIota = nullptr;
  clang::SourceLocation LastIotaLoc;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      // Both spellings [numeric.iota] declares — the iterator pair, and
      // `std::ranges::iota(r, value)`, whose niebloid callee decl carries
      // no identifier.
      const unsigned IotaArgs = algorithmArgCount(Call);
      const bool WholeRange =
          (IotaArgs == 3 && isWholeRangeOf(algorithmArg(Call, 0),
                                           algorithmArg(Call, 1), Container)) ||
          (IotaArgs == 2 && namesContainerExpr(algorithmArg(Call, 0), Container));
      if (algorithmCalleeName(Call) == "iota" && WholeRange) {
        if (!LastIotaLoc.isValid() ||
            SM.isBeforeInTranslationUnit(LastIotaLoc, Call->getBeginLoc())) {
          LastIota = Call;
          LastIotaLoc = Call->getBeginLoc();
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (!LastIota)
    return std::nullopt;
  if (writtenBetween(Body, Container, LastIota, LastIotaLoc, UseLoc, SM))
    return std::nullopt;

  // The starting VALUE is the last argument in both spellings.
  const clang::Expr *StartArg =
      algorithmArg(LastIota, algorithmArgCount(LastIota) - 1);
  if (!StartArg)
    return std::nullopt;
  std::optional<int64_t> Start =
      constantIntegerValue(StartArg->IgnoreParenImpCasts());
  if (!Start)
    return std::nullopt;
  std::optional<int64_t> Length = std::nullopt;
  if (Container.hasInit())
    Length = sequenceConstructedLengthOfInit(Container.getInit());
  if (!Length || *Length <= 0)
    return std::nullopt;

  SequenceElements Out;
  Out.Length = *Length;
  std::vector<int64_t> Members;
  for (int64_t I = 0; I < *Length; ++I) {
    const int64_t At = *Start + I;
    Out.Each.push_back(SignedWindow{At, At, std::vector<int64_t>{At}});
    Members.push_back(At);
  }
  Out.Element = SignedWindow{*Start, *Start + *Length - 1, Members};
  return Out;
}

} // namespace

std::optional<SequenceElements>
sequenceElementWindow(const clang::Expr *Sequence,
                      const OperandWindowFn &operandWindow,
                      const clang::CompoundStmt *Body,
                      clang::SourceLocation UseLoc,
                      const std::vector<GuardFact> &EnclosingConditions) {
  // A named container's contents are the construction's only while
  // nothing has written it since. A temporary (`std::array<int32_t,
  // 3>{1, 2, 3}` used in place) has no statements between construction
  // and use at all, so it needs no such check.
  //
  // A PERMUTATION is the one write this still reads through: [alg.sort]
  // and its neighbours reorder the range without changing which values
  // it holds, so the construction still states the element set and the
  // length exactly. Only the per-position order is lost, which Permuted
  // records for the caller.
  bool Permuted = false;
  if (const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(Sequence->IgnoreParenImpCasts())) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var)
      return std::nullopt;
    if (!Body)
      return std::nullopt;
    const clang::SourceManager &SM = Var->getASTContext().getSourceManager();
    if (sequenceMutatedBefore(*Body, *Var, UseLoc, SM)) {
      // A whole-range FILL states the contents outright, whatever they
      // were: [alg.fill] assigns its value "to every iterator in the
      // range", so after it every element is that one value and the
      // length is unchanged. Read before the permutation fallback, since
      // a fill answers a tighter set than anything the construction says.
      if (std::optional<SequenceElements> Filled =
              filledElementWindow(*Body, *Var, operandWindow, UseLoc, SM))
        return Filled;
      // A whole-range `std::iota` states the contents just as outright:
      // [numeric.iota] assigns the starting value to *first and then
      // each successive increment, so position K holds start + K and the
      // set is start .. start + n − 1.
      if (std::optional<SequenceElements> Counted =
              iotaElementWindow(*Body, *Var, UseLoc, SM))
        return Counted;
      // A `std::ranges::transform` writing through this container's own
      // begin() states the contents as the IMAGE of its callable over the
      // source's elements ([alg.transform]: it assigns E(i) through every
      // iterator of the output range).
      if (std::optional<SequenceElements> Mapped = transformedElementWindow(
              *Body, *Var, operandWindow, EnclosingConditions, Body, UseLoc,
              SM))
        return Mapped;
      // An accumulation loop appending what a range yielded states them
      // just as outright — and a `views::filter` on that range narrows
      // the survivors to the elements its predicate admits
      // ([range.filter.view]).
      if (std::optional<SequenceElements> Accumulated =
              accumulatedElementWindow(*Body, *Var, operandWindow,
                                       EnclosingConditions, Body, UseLoc, SM))
        return Accumulated;
      // A range `insert` at this container's own end() is a CONCATENATION:
      // [vector.modifiers] adds copies of the source range and removes
      // nothing, so afterwards the container holds its own elements and
      // the source's — the join of the two sets, and the sum of the two
      // lengths.
      if (std::optional<SequenceElements> Concatenated =
              concatenatedElementWindow(*Body, *Var, operandWindow, Body,
                                        UseLoc, SM))
        return Concatenated;
      // A set operation writing into this container states its members
      // outright over two ranges whose own members are named — the
      // union, the common members, or the members of the first not in
      // the second ([set.union], [set.intersection], [set.difference]).
      if (std::optional<SequenceElements> SetAlgebra = setAlgebraElementWindow(
              *Body, *Var, operandWindow, EnclosingConditions, Body, UseLoc,
              SM))
        return SetAlgebra;
      if (!sequenceOnlyPermutedBefore(*Body, *Var, UseLoc, SM))
        return std::nullopt;
      Permuted = true;
    }
  }
  const clang::InitListExpr *List = sequenceBracedElements(Sequence);
  if (!List)
    return std::nullopt;
  // Every element contributes its own window, and the sequence's element
  // set is their JOIN — reading any position answers a value from one of
  // them, and which one is not known from the construction alone. An
  // element whose own window is not derivable makes the whole join
  // underivable: a partial join would state a set the construction does
  // not prove, which is the wide-answer defect this reader exists to
  // stop.
  SequenceElements Out;
  Out.Permuted = Permuted;
  Out.Length = static_cast<int64_t>(List->getNumInits());
  bool AllExact = true;
  std::vector<int64_t> Members;
  bool First = true;
  for (const clang::Expr *Element : List->inits()) {
    std::optional<SignedWindow> Window =
        operandWindow(Element->IgnoreParenImpCasts());
    if (!Window || Window->Lo > Window->Hi)
      return std::nullopt;
    if (Window->Exact)
      Members.insert(Members.end(), Window->Exact->begin(),
                     Window->Exact->end());
    else
      AllExact = false;
    if (First) {
      Out.Element = *Window;
      First = false;
    } else {
      Out.Element.Lo = std::min(Out.Element.Lo, Window->Lo);
      Out.Element.Hi = std::max(Out.Element.Hi, Window->Hi);
    }
    Out.Each.push_back(*Window);
  }
  // A construction whose every element names an exact set owes the exact
  // union, not its hull — `{1, 2, 3}` is {1, 2, 3}, and a judgment
  // against it says so.
  if (AllExact && !Members.empty()) {
    std::sort(Members.begin(), Members.end());
    Members.erase(std::unique(Members.begin(), Members.end()), Members.end());
    Out.Element.Exact = Members;
  } else {
    Out.Element.Exact = std::nullopt;
  }
  return Out;
}

std::optional<SignedWindow>
transferSubscript(const clang::Expr *Root,
                  const OperandWindowFn &operandWindow,
                  const clang::CompoundStmt *Body,
                  const std::vector<GuardFact> &EnclosingConditions) {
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
        // Only the positions the index can actually reach contribute.
        // An index pinned to ONE position names that position's own
        // value; the whole member list is the answer only for an index
        // that ranges over all of them. Reading the whole list for a
        // pinned index states a set wider than the program computes —
        // `bytes[0]` of {0, 0, 1, 0} is {0}, not {0, 1}.
        std::vector<int64_t> Sorted;
        for (int64_t I = IdxWindow->Lo; I <= IdxWindow->Hi; ++I)
          Sorted.push_back((*Members)[static_cast<size_t>(I)]);
        std::sort(Sorted.begin(), Sorted.end());
        Sorted.erase(std::unique(Sorted.begin(), Sorted.end()), Sorted.end());
        return SignedWindow{Sorted.front(), Sorted.back(), Sorted};
      }
    }
  }
  // A position this body WROTE before the read holds what was written —
  // `v[2] = x; ... v[2]` answers x's own window. The write is the later
  // and therefore tighter fact, so it is read ahead of the construction:
  // whatever the braced list put at position 2, the assignment replaced
  // it. Only for a literal index on both sides, since two positions are
  // the same one only when both are named by a constant.
  if (Body) {
    if (std::optional<int64_t> Index =
            integerLiteralValue(SeqIndex->IgnoreParenCasts())) {
      if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
              SeqBase->IgnoreParenImpCasts())) {
        if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
          // A std::span names the OWNER's storage, not its own: [span.cons]
          // constructs the view over the range it is given and
          // [span.overview] states it "refers to" those elements, so a
          // write through the owner IS the value the view reads back.
          // Reading the view's own name would find no writes at all.
          const clang::VarDecl *Storage = spanViewOwner(*Var);
          const clang::VarDecl &Target = Storage ? *Storage : *Var;
          if (const clang::Expr *Written = lastWriteToSlot(
                  *Body, Target, *Index, Root->getBeginLoc(),
                  Target.getASTContext().getSourceManager()))
            return operandWindow(Written->IgnoreParenImpCasts());
        }
      }
    }
  }

  // The same read for a sequence whose elements are not literals —
  // `std::vector<int32_t> v{a, b, c}` over guarded parameters. An index
  // this reader can pin to ONE position answers that position's own
  // window; an index that ranges answers the join of the positions it can
  // reach. Both are what the construction proves and nothing wider.
  if (std::optional<SequenceElements> Elements =
          sequenceElementWindow(SeqBase, operandWindow, Body,
                                Root->getBeginLoc(), EnclosingConditions)) {
    // A set stated by a WRITE rather than by the construction has no
    // per-position list at all — a transform's image is what every
    // position holds, and a filter's survivors sit wherever the dropped
    // elements left them. Element is the answer for any index.
    if (Elements->FromWrite)
      return elementSetOf(*Elements);
    std::optional<SignedWindow> IdxWindow =
        operandWindow(SeqIndex->IgnoreParenCasts());
    if (!IdxWindow)
      return elementSetOf(*Elements);
    if (IdxWindow->Lo < 0 || IdxWindow->Hi >= Elements->Length)
      return std::nullopt;
    // A permutation moved which value sits where, so the per-position
    // list no longer names this index — the element SET the construction
    // states is what any position can hold, and that is the answer.
    if (Elements->Permuted)
      return elementSetOf(*Elements);
    SignedWindow Joined = Elements->Each[static_cast<size_t>(IdxWindow->Lo)];
    std::vector<int64_t> Members;
    bool AllExact = Joined.Exact.has_value();
    if (Joined.Exact)
      Members = *Joined.Exact;
    for (int64_t I = IdxWindow->Lo + 1; I <= IdxWindow->Hi; ++I) {
      const SignedWindow &At = Elements->Each[static_cast<size_t>(I)];
      Joined.Lo = std::min(Joined.Lo, At.Lo);
      Joined.Hi = std::max(Joined.Hi, At.Hi);
      if (At.Exact)
        Members.insert(Members.end(), At.Exact->begin(), At.Exact->end());
      else
        AllExact = false;
    }
    if (AllExact && !Members.empty()) {
      std::sort(Members.begin(), Members.end());
      Members.erase(std::unique(Members.begin(), Members.end()), Members.end());
      Joined.Exact = Members;
    } else {
      Joined.Exact = std::nullopt;
    }
    return Joined;
  }
  return std::nullopt;
}

namespace {

/// The container a whole-range argument pair names — `c.begin()` and
/// `c.end()` (or rbegin/rend) on the SAME declaration — or nullptr. A
/// partial range (`v.begin() + 1`) names no container here: the elements
/// it covers are a sub-list this reader does not bound.
const clang::Expr *wholeRangeContainer(const clang::Expr *FirstArg,
                                       const clang::Expr *LastArg) {
  auto endpointOf = [](const clang::Expr *Arg,
                       llvm::StringRef A,
                       llvm::StringRef B) -> const clang::Expr * {
    // Null-safe: algorithmArg answers nullptr past a call's own arguments.
    if (!Arg)
      return nullptr;
    const auto *MemberCall =
        clang::dyn_cast<clang::CXXMemberCallExpr>(Arg->IgnoreParenImpCasts());
    if (!MemberCall || MemberCall->getNumArgs() != 0)
      return nullptr;
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (!Method || !Method->getIdentifier())
      return nullptr;
    llvm::StringRef Name = Method->getName();
    if (Name != A && Name != B)
      return nullptr;
    return MemberCall->getImplicitObjectArgument();
  };
  const clang::Expr *First = endpointOf(FirstArg, "begin", "rbegin");
  const clang::Expr *Last = endpointOf(LastArg, "end", "rend");
  if (!First || !Last)
    return nullptr;
  const auto *FirstRef =
      clang::dyn_cast<clang::DeclRefExpr>(First->IgnoreParenImpCasts());
  const auto *LastRef =
      clang::dyn_cast<clang::DeclRefExpr>(Last->IgnoreParenImpCasts());
  if (!FirstRef || !LastRef || FirstRef->getDecl() != LastRef->getDecl())
    return nullptr;
  return First;
}

} // namespace

std::optional<SignedWindow>
transferSequenceOperation(const clang::Expr *Root,
                          const OperandWindowFn &operandWindow,
                          const std::vector<GuardFact> &EnclosingConditions,
                          const clang::CompoundStmt *Body) {
  const clang::SourceLocation UseLoc = Root->getBeginLoc();
  // A written cast comes off here the way transferStringByte takes it:
  // an element read reaching an int32_t-declared position through
  // `static_cast<int32_t>(...)` is a CXXStaticCastExpr IgnoreParenImpCasts
  // leaves in place.
  const clang::Expr *Bare = Root->IgnoreParenCasts();

  // `v.back()` / `v.front()` / `v.at(i)`. [vector.data] and the sequence
  // container requirements [sequence.reqmts] give front() the first
  // element and back() the last; at(i) is the i-th. Each names ONE
  // position of the construction, so each answers that position's own
  // window rather than the join.
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(Bare)) {
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (Method && Method->getIdentifier()) {
      llvm::StringRef Name = Method->getName();
      const clang::Expr *Receiver = MemberCall->getImplicitObjectArgument();
      if ((Name == "front" || Name == "back") &&
          MemberCall->getNumArgs() == 0) {
        if (std::optional<SequenceElements> Elements = sequenceElementWindow(
                Receiver, operandWindow, Body, UseLoc, EnclosingConditions)) {
          // A permutation moved which value sits at either end, and a
          // write states no per-position list at all, so in both cases
          // the element SET is what front() and back() can answer.
          std::optional<SignedWindow> Read;
          if (Elements->Permuted || Elements->FromWrite ||
              Elements->Each.empty())
            Read = elementSetOf(*Elements);
          else
            Read = Name == "front" ? Elements->Each.front()
                                   : Elements->Each.back();
          // A guard naming THIS read bounds it, the same way an enclosing
          // `v[0] >= 0 && v[0] <= 150` already bounds a subscript read
          // (SequenceRead.cpp's own foldGuards over isSameElementRead).
          // `v.front()` names no VarDecl, so the ordinary
          // narrowWindowByCondition table never saw it and the guard was
          // dropped — F4.reading's own `if (v.front() >= 0 && v.front() <=
          // 150) { Person p{.age = v.front()}; }` therefore carried the
          // element type's whole int32 range into a sink whose guard
          // proves [0, 150].
          //
          // Matched on the SPELLING of the read: same method name, over
          // the same container decl. front() and back() name different
          // positions, so a guard on one says nothing about the other,
          // and the name is compared alongside the container.
          if (Read) {
            if (const clang::ValueDecl *Container = namedValue(Receiver)) {
              foldGuards(
                  EnclosingConditions,
                  [&](const clang::Expr *E) {
                    const auto *Other =
                        clang::dyn_cast<clang::CXXMemberCallExpr>(
                            peelReadWrappersAndCasts(E));
                    if (!Other || Other->getNumArgs() != 0)
                      return false;
                    const clang::CXXMethodDecl *OtherMethod =
                        Other->getMethodDecl();
                    if (!OtherMethod || !OtherMethod->getIdentifier() ||
                        OtherMethod->getName() != Name)
                      return false;
                    return namedValue(Other->getImplicitObjectArgument()) ==
                           Container;
                  },
                  *Read);
              if (Read->Lo > Read->Hi)
                return std::nullopt;
            }
          }
          return Read;
        }
      }
      // `v.size()` on a container whose construction states its element
      // count. [vector.capacity] gives size() the number of elements;
      // over a construction nothing has RESIZED since, that number is
      // exactly the construction's own length — one value, not
      // size_type's whole non-negative range.
      //
      // Asked of sequenceConstructedLength rather than of the element
      // reader: how many elements a container holds survives every write
      // that only changes WHICH values they are — a fill, an iota, a
      // transform, a sort — and those are exactly the writes that stop
      // the element reader from answering. Routing the length through
      // the contents question made `std::iota(v.begin(), v.end(), 0);
      // v.size()` unreadable although the count never moved.
      if (Name == "size" && MemberCall->getNumArgs() == 0) {
        if (std::optional<int64_t> Length =
                sequenceConstructedLength(Receiver, Body, UseLoc))
          return SignedWindow{*Length, *Length, std::vector<int64_t>{*Length}};
        // A std::span's size is its own view's length, which
        // spanViewLength reads from the construction and any subspan
        // written on it ([span.sub]).
        if (std::optional<int64_t> Length =
                spanViewLength(Receiver, operandWindow, Body, UseLoc))
          return SignedWindow{*Length, *Length, std::vector<int64_t>{*Length}};
        // A container an accumulation loop FILLED holds one element per
        // value the loop's range yielded, so its count is that range's.
        // A `views::filter` on the range drops elements and never adds
        // them ([range.filter.view]), which puts the count at [0, n] —
        // narrower than size_type's own range, and not narrowed to n.
        if (Body)
          if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                  Receiver->IgnoreParenImpCasts()))
            if (const auto *Var =
                    clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
              if (std::optional<SignedWindow> Accumulated =
                      accumulatedLengthWindow(
                          *Body, *Var, operandWindow, EnclosingConditions,
                          Body, UseLoc,
                          Var->getASTContext().getSourceManager()))
                return Accumulated;
              // A CONCATENATION states the count exactly: [vector.modifiers]
              // adds one element per element of the inserted range and
              // removes none, so the length is the sum of the two
              // constructions'. sequenceConstructedLength above correctly
              // declines here — insert resizes — leaving the sum owed, and
              // this reader owes it.
              if (std::optional<SequenceElements> Concatenated =
                      concatenatedElementWindow(
                          *Body, *Var, operandWindow, Body, UseLoc,
                          Var->getASTContext().getSourceManager()))
                if (Concatenated->Length > 0)
                  return SignedWindow{
                      Concatenated->Length, Concatenated->Length,
                      std::vector<int64_t>{Concatenated->Length}};
              // A `std::set_union` / `set_intersection` / `set_difference`
              // writing into this container states its MEMBERS outright
              // over two ranges whose own members are named
              // ([set.union]/[set.intersection]/[set.difference] each
              // define the resulting set), and the count is how many
              // members that list holds. A union whose second range is
              // empty states the count alone, from the first range's own.
              if (std::optional<SequenceElements> SetAlgebra =
                      setAlgebraElementWindow(
                          *Body, *Var, operandWindow, EnclosingConditions,
                          Body, UseLoc,
                          Var->getASTContext().getSourceManager()))
                return SignedWindow{SetAlgebra->Length, SetAlgebra->Length,
                                    std::vector<int64_t>{SetAlgebra->Length}};
            }
      }
      if (Name == "at" && MemberCall->getNumArgs() == 1) {
        if (std::optional<SequenceElements> Elements = sequenceElementWindow(
                Receiver, operandWindow, Body, UseLoc, EnclosingConditions)) {
          std::optional<int64_t> Index =
              integerLiteralValue(MemberCall->getArg(0)->IgnoreParenImpCasts());
          // A permutation moved which value sits at the named position,
          // and a write states no per-position list, so in both cases
          // only the element set still answers for it.
          if (Index && *Index >= 0 && *Index < Elements->Length &&
              !Elements->Permuted && !Elements->FromWrite)
            return Elements->Each[static_cast<size_t>(*Index)];
          return elementSetOf(*Elements);
        }
      }
    }
  }

  const auto *Call = clang::dyn_cast<clang::CallExpr>(Bare);
  if (!Call)
    return std::nullopt;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  // The algorithm's name for either spelling. A ranges niebloid's callee
  // decl is an unnamed `operator()`, which the identifier test below
  // rejects, so this reader saw no ranges algorithm at all; and getName()
  // asserts on a DeclarationName that is not a simple identifier, which is
  // why the name is never read off the decl directly.
  llvm::StringRef Name = algorithmCalleeName(Call);
  if (Name.empty())
    return std::nullopt;
  // A niebloid's own `operator()` is declared inside std::ranges, so its
  // callee decl answers isInStdNamespace the same way a plain algorithm's
  // does. A callable object of the program's own is not in std and is
  // correctly not read as a standard algorithm.
  bool InStd = Callee && Callee->isInStdNamespace();

  // `std::accumulate(first, last, init)` — [accumulate]
  // (specifications/cpp/source/algorithms.tex) states the effect exactly:
  // the accumulator starts at init and is modified with
  // `acc = std::move(acc) + *i` for every iterator in the range in order.
  // Over a range whose elements each carry a window, the sum's own window
  // is the init plus the sum of the element windows, endpoint by
  // endpoint — addition is monotone in each operand, so the extremes of
  // the sum are the sums of the extremes.
  //
  // The FOUR-argument overload takes a binary_op whose body this reader
  // does not model, so it is not read: the fold it performs is not
  // addition and its image is unknown.
  if (InStd && Name == "accumulate" && algorithmArgCount(Call) == 3) {
    const clang::Expr *Container =
        wholeRangeContainer(algorithmArg(Call, 0), algorithmArg(Call, 1));
    if (Container) {
      if (std::optional<SequenceElements> Elements = sequenceElementWindow(
              Container, operandWindow, Body, UseLoc)) {
        // The fold adds one term per element, so it needs the
        // per-position list AND the count. A set stated by a write
        // carries neither — a transform's output length is the source's
        // own, and a filter's is bounded but not known — so summing what
        // Each holds would fold the wrong number of terms.
        if (Elements->FromWrite || Elements->Each.empty())
          return std::nullopt;
        const clang::Expr *InitArg = algorithmArg(Call, 2);
        if (!InitArg)
          return std::nullopt;
        std::optional<SignedWindow> Init =
            operandWindow(InitArg->IgnoreParenImpCasts());
        if (Init) {
          int64_t Lo = Init->Lo;
          int64_t Hi = Init->Hi;
          for (const SignedWindow &At : Elements->Each) {
            if (llvm::AddOverflow(Lo, At.Lo, Lo) ||
                llvm::AddOverflow(Hi, At.Hi, Hi))
              return std::nullopt;
          }
          return SignedWindow{Lo, Hi};
        }
      }
    }
    return std::nullopt;
  }

  // `std::max({a, b, c})` / `std::min({...})` — [alg.min.max]: the
  // initializer_list overload "returns the smallest value in the input
  // range" (and the largest for max). Over element windows, the maximum
  // is at least each element's own low end and at most the greatest high
  // end; the minimum mirrors it.
  if (InStd && (Name == "max" || Name == "min") &&
      algorithmArgCount(Call) == 1 && algorithmArg(Call, 0)) {
    if (std::optional<SequenceElements> Elements = sequenceElementWindow(
            algorithmArg(Call, 0), operandWindow, Body, UseLoc)) {
      // Without a per-position list there is nothing to take the extreme
      // OF beyond the element set itself, which is already the answer:
      // the largest value the range can hold is the set's own high end.
      if (Elements->FromWrite || Elements->Each.empty())
        return elementSetOf(*Elements);
      int64_t Lo = Elements->Each.front().Lo;
      int64_t Hi = Elements->Each.front().Hi;
      for (const SignedWindow &At : Elements->Each) {
        if (Name == "max") {
          Lo = std::max(Lo, At.Lo);
          Hi = std::max(Hi, At.Hi);
        } else {
          Lo = std::min(Lo, At.Lo);
          Hi = std::min(Hi, At.Hi);
        }
      }
      return SignedWindow{Lo, Hi};
    }
  }
  return std::nullopt;
}

std::optional<SignedWindow>
bindingElementWindow(const clang::Expr *Root,
                     const OperandWindowFn &operandWindow,
                     const clang::CompoundStmt *Body) {
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Root->IgnoreParenCasts());
  if (!Ref)
    return std::nullopt;
  const auto *Binding = clang::dyn_cast<clang::BindingDecl>(Ref->getDecl());
  if (!Binding)
    return std::nullopt;
  const auto *Decomposition = clang::dyn_cast_or_null<clang::DecompositionDecl>(
      Binding->getDecomposedDecl());
  if (!Decomposition || !Decomposition->hasInit())
    return std::nullopt;
  // Which position this name binds — its index in the identifier list.
  llvm::ArrayRef<clang::BindingDecl *> Bindings = Decomposition->bindings();
  int64_t Position = -1;
  for (size_t I = 0; I < Bindings.size(); ++I)
    if (Bindings[I] == Binding)
      Position = static_cast<int64_t>(I);
  if (Position < 0)
    return std::nullopt;

  // A binding over an ASSOCIATIVE container's value_type — the
  // `for (const auto& [k, v] : m)` spelling. [associative.reqmts] makes a
  // map's value_type `pair<const key_type, mapped_type>`, so the SECOND
  // name binds a mapped value and the MAPPED TYPE's own set is what it
  // can hold — Age's [0, 150] for a `std::map<std::string, Age>`, not the
  // bare integer sort the sequence arms below fall back to.
  //
  // The decomposition's own type is that value_type, which is where the
  // pair's members are read from: a range-for's initializer is the
  // compiler's opaque `__range` binding, so the init expression states
  // nothing and only the type does. Position 0 is the KEY, whose set this
  // integer reader does not state; position 1 is the mapped value.
  if (Bindings.size() == 2 && Position == 1) {
    clang::QualType Decomposed =
        Decomposition->getType().getNonReferenceType().getUnqualifiedType();
    if (const auto *Pair = clang::dyn_cast_or_null<
            clang::ClassTemplateSpecializationDecl>(
            Decomposed.getCanonicalType()->getAsCXXRecordDecl());
        Pair && Pair->getName() == "pair" &&
        Pair->getTemplateArgs().size() == 2 &&
        Pair->getTemplateArgs()[1].getKind() == clang::TemplateArgument::Type) {
      clang::QualType Mapped = Pair->getTemplateArgs()[1]
                                   .getAsType()
                                   .getNonReferenceType()
                                   .getUnqualifiedType();
      clang::ASTContext &Context = Decomposition->getASTContext();
      // A refined mapped type states its own declared window; a plain
      // integer states its type range. Both are what the DECLARATION
      // proves about every value the container can hold.
      if (std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
              Context, Mapped, Decomposition->getSourceRange())) {
        if (!Declared->UnderlyingType.isNull() &&
            Declared->UnderlyingType->isIntegerType())
          if (std::optional<SignedWindow> Window = declaredNumericWindow(
                  Context, Declared->UnderlyingType, Declared->Constraints))
            return Window;
      }
      if (std::optional<SignedWindow> Window =
              signedIntegerWindow(Context, Mapped))
        return Window;
    }
  }

  std::optional<SequenceElements> Elements =
      sequenceElementWindow(Decomposition->getInit(), operandWindow, Body,
                            Root->getBeginLoc());
  if (!Elements) {
    // A binding over a PARAMETER — `auto [a, b, c] = arr` where arr is a
    // `std::array<int, 3>` argument. No construction in this body states
    // its contents, so what each name binds is bounded by the ELEMENT
    // TYPE's own range ([dcl.struct.bind] binds the i-th name to the i-th
    // element, whose type is the array's). That is the honest window, and
    // the same one a parameter's own declared type states everywhere
    // else.
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        Decomposition->getInit()->IgnoreParenImpCasts());
    const auto *Source =
        Ref ? clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl()) : nullptr;
    if (!Source)
      return std::nullopt;
    clang::ASTContext &Context = Source->getASTContext();
    clang::QualType Declared = Source->getType().getNonReferenceType();
    clang::QualType ElementType;
    if (const auto *Array =
            Declared.getCanonicalType()->getAsArrayTypeUnsafe()) {
      ElementType = Array->getElementType();
    } else if (const auto *Specialization =
                   clang::dyn_cast_or_null<
                       clang::ClassTemplateSpecializationDecl>(
                       Declared.getCanonicalType()->getAsCXXRecordDecl());
               Specialization &&
               Specialization->getTemplateArgs().size() > 0 &&
               Specialization->getTemplateArgs()[0].getKind() ==
                   clang::TemplateArgument::Type) {
      ElementType = Specialization->getTemplateArgs()[0].getAsType();
    }
    if (ElementType.isNull())
      return std::nullopt;
    return signedIntegerWindow(
        Context, ElementType.getNonReferenceType().getUnqualifiedType());
  }
  // A permutation moved which value each name binds, and a write states
  // no per-position list, so in both cases the element set is what any of
  // them can hold.
  if (Elements->Permuted || Elements->FromWrite)
    return elementSetOf(*Elements);
  if (Position >= Elements->Length)
    return std::nullopt;
  return Elements->Each[static_cast<size_t>(Position)];
}

const clang::VarDecl *elementReadContainer(const clang::Expr *Root) {
  const clang::Expr *Bare = Root->IgnoreParenCasts();
  const clang::Expr *Receiver = nullptr;
  if (const auto *Sub = clang::dyn_cast<clang::ArraySubscriptExpr>(Bare)) {
    Receiver = Sub->getBase();
  } else if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(Bare);
             Op && Op->getOperator() == clang::OO_Subscript &&
             Op->getNumArgs() == 2) {
    Receiver = Op->getArg(0);
  } else if (const auto *MemberCall =
                 clang::dyn_cast<clang::CXXMemberCallExpr>(Bare)) {
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (Method && Method->getIdentifier()) {
      llvm::StringRef Name = Method->getName();
      if (Name == "front" || Name == "back" || Name == "at")
        Receiver = MemberCall->getImplicitObjectArgument();
    }
  }
  if (!Receiver)
    return nullptr;
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Receiver->IgnoreParenImpCasts());
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
}

std::optional<SignedWindow>
allOfElementWindow(const clang::VarDecl *Container,
                   const std::vector<GuardFact> &EnclosingConditions) {
  if (!Container)
    return std::nullopt;
  for (const GuardFact &Fact : EnclosingConditions) {
    // Only the TRUE side says anything: `all_of` reading false proves
    // that SOME element fails the predicate, not which, so no element's
    // window narrows.
    if (!Fact.Truth || !Fact.Cond)
      continue;
    const auto *Call =
        clang::dyn_cast<clang::CallExpr>(peelReadWrappers(Fact.Cond));
    if (!Call)
      continue;
    // The algorithm's name, for both spellings the standard declares.
    // `std::ranges::all_of` is a niebloid ([algorithms.requirements]/2),
    // so its callee decl is an unnamed `operator()` — asking that decl for
    // an identifier answered nothing and this whole reader skipped every
    // ranges-spelled guard.
    if (algorithmCalleeName(Call) != "all_of")
      continue;
    const unsigned ArgCount = algorithmArgCount(Call);
    if (ArgCount < 2)
      continue;
    // The range argument has to name THIS container, either as the
    // container itself (the ranges form) or as its own begin/end pair.
    bool NamesContainer = false;
    const clang::Expr *RangeArg = algorithmArg(Call, 0);
    if (!RangeArg)
      continue;
    const clang::Expr *First = peelReadWrappers(RangeArg);
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(First))
      NamesContainer = Ref->getDecl() == Container;
    if (!NamesContainer && ArgCount >= 3) {
      if (const clang::Expr *Range = wholeRangeContainer(
              algorithmArg(Call, 0), algorithmArg(Call, 1)))
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                Range->IgnoreParenImpCasts()))
          NamesContainer = Ref->getDecl() == Container;
    }
    if (!NamesContainer)
      continue;
    // The predicate's own window: a lambda whose body is a single
    // `return <comparisons on the parameter>`. The comparisons are read
    // by the same narrowWindowByCondition table a guard on a plain
    // parameter goes through, so `x >= 0 && x <= 150` gives [0, 150].
    //
    // Found by SHAPE among the algorithm's own arguments rather than at
    // the last position: the ranges overloads carry a defaulted
    // projection after the predicate ([alg.all.of]'s own `Proj proj =
    // {}`), so the last argument is not the callable. A second readable
    // callable is a written projection, and which of the two is the
    // predicate is not decidable by shape, so that declines.
    const clang::LambdaExpr *Lambda = nullptr;
    bool TwoCallables = false;
    for (unsigned I = 0; I < ArgCount; ++I) {
      const clang::Expr *Arg = algorithmArg(Call, I);
      if (!Arg)
        continue;
      if (const auto *Found =
              clang::dyn_cast<clang::LambdaExpr>(peelCallableWrappers(Arg))) {
        if (Lambda)
          TwoCallables = true;
        Lambda = Found;
      }
    }
    if (!Lambda || TwoCallables)
      continue;
    const clang::CXXMethodDecl *Operator = Lambda->getCallOperator();
    if (!Operator || Operator->getNumParams() != 1)
      continue;
    const clang::ParmVarDecl *Param = Operator->getParamDecl(0);
    const auto *LambdaBody =
        clang::dyn_cast_or_null<clang::CompoundStmt>(Operator->getBody());
    if (!LambdaBody || LambdaBody->size() != 1)
      continue;
    const auto *Return = clang::dyn_cast<clang::ReturnStmt>(*LambdaBody->body_begin());
    if (!Return || !Return->getRetValue())
      continue;
    std::optional<SignedWindow> Window =
        signedIntegerWindow(Param->getASTContext(), Param->getType());
    if (!Window)
      continue;
    if (!narrowWindowByCondition(Return->getRetValue(), Param, *Window))
      continue;
    if (Window->Lo > Window->Hi)
      continue;
    return Window;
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
