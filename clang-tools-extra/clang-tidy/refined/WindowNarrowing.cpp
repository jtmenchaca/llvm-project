//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "WindowNarrowing.h"
#include "ChronoDurationWindow.h"
#include "DeclNames.h"
#include "FloatPremise.h"
#include "StringMethodWindows.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include <algorithm>
#include <cmath>

namespace clang::tidy::refined {

std::optional<SignedWindow> signedIntegerWindow(clang::ASTContext &Context,
                                                 clang::QualType T) {
  T = T.getCanonicalType();
  if (!T->isIntegerType() || T->isBooleanType())
    return std::nullopt;

  unsigned Width = Context.getIntWidth(T);
  if (Width == 0)
    return std::nullopt;

  // An UNSIGNED fixed-width type's range is [0, 2^width − 1] — a
  // window this int64 representation holds up to width 63 (uint64's
  // ceiling does not fit and declines). [basic.fundamental]'s own
  // range law, the same claim the signed arm below states.
  if (T->isUnsignedIntegerType()) {
    if (Width > 63)
      return std::nullopt;
    return SignedWindow{0, (int64_t(1) << Width) - 1};
  }

  if (Width > 64)
    return std::nullopt;
  int64_t Hi = Width == 64 ? INT64_MAX : (int64_t(1) << (Width - 1)) - 1;
  int64_t Lo = Width == 64 ? INT64_MIN : -(int64_t(1) << (Width - 1));
  return SignedWindow{Lo, Hi};
}

const clang::ParmVarDecl *signedParam(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
}

std::optional<int64_t> integerLiteralValue(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  // A unary-minus/plus-wrapped literal is the literal's own value —
  // `-1` parses as UnaryOperator(Minus, IntegerLiteral 1).
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(E)) {
    if (UO->getOpcode() == clang::UO_Minus) {
      if (std::optional<int64_t> Inner = integerLiteralValue(UO->getSubExpr()))
        return -*Inner;
      return std::nullopt;
    }
    if (UO->getOpcode() == clang::UO_Plus)
      return integerLiteralValue(UO->getSubExpr());
  }
  const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E);
  if (!IL)
    return std::nullopt;
  return IL->getValue().getSExtValue();
}

/// The operator that holds exactly when Op does not, over the total
/// integer order ([expr.rel]/[expr.eq]) — the complement a false-side
/// reading narrows by.
clang::BinaryOperatorKind complementedComparison(clang::BinaryOperatorKind Op) {
  switch (Op) {
  case clang::BO_LT: return clang::BO_GE;
  case clang::BO_LE: return clang::BO_GT;
  case clang::BO_GT: return clang::BO_LE;
  case clang::BO_GE: return clang::BO_LT;
  case clang::BO_EQ: return clang::BO_NE;
  case clang::BO_NE: return clang::BO_EQ;
  default: return Op;
  }
}

bool applyComparisonBound(const clang::Expr *Cond,
                          const clang::ParmVarDecl *Param,
                          SignedWindow &Window, bool Truth) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;

  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();

  // Normalize to `param <op> literal` — the mirrored spelling states
  // the same bound with the comparison reversed (equality is its own
  // mirror).
  std::optional<int64_t> Bound;
  if (signedParam(LHS) == Param) {
    Bound = integerLiteralValue(RHS);
  } else if (signedParam(RHS) == Param) {
    Bound = integerLiteralValue(LHS);
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  if (!Bound)
    return false;

  if (!Truth)
    Op = complementedComparison(Op);

  switch (Op) {
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Bound + 1);
    return true;
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Bound);
    return true;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Bound - 1);
    return true;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Bound);
    return true;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Bound);
    Window.Hi = std::min(Window.Hi, *Bound);
    return true;
  case clang::BO_NE:
    // An excluded value narrows only at the window's own edges — an
    // interior exclusion is a hole one window cannot state.
    if (Window.Lo == *Bound) {
      Window.Lo++;
      return true;
    }
    if (Window.Hi == *Bound) {
      Window.Hi--;
      return true;
    }
    return false;
  default:
    return false;
  }
}

/// The integer members of a local const array's own brace initializer —
/// `const std::array allowed{1, 2, 3}` reads back {1, 2, 3}. std::array
/// aggregate-initializes through a nested InitListExpr (the outer list
/// wraps the raw-array member's own list), so single-list nesting peels.
/// std::nullopt the moment any element is not a plain integer literal —
/// all-or-nothing, never a partial member list.
std::optional<std::vector<int64_t>>
localArrayLiteralMembers(const clang::Expr *E) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->hasInit())
    return std::nullopt;
  const clang::Expr *Init = Var->getInit()->IgnoreParenImpCasts();
  // `std::vector<int32_t> v{1, 2, 3}` reaches its InitListExpr through
  // the construction wrapping ([dcl.init.list]): ExprWithCleanups →
  // the initializer_list constructor call → CXXStdInitializerListExpr
  // → the materialized temporary — peeled here so a vector's literal
  // members read the same way an array's do.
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
    } else {
      break;
    }
  }
  const auto *List = clang::dyn_cast<clang::InitListExpr>(Init);
  while (List && List->getNumInits() == 1 &&
         clang::isa<clang::InitListExpr>(List->getInit(0)->IgnoreParenImpCasts()))
    List = clang::cast<clang::InitListExpr>(List->getInit(0)->IgnoreParenImpCasts());
  if (!List || List->getNumInits() == 0)
    return std::nullopt;
  std::vector<int64_t> Members;
  for (const clang::Expr *Element : List->inits()) {
    std::optional<int64_t> Value = integerLiteralValue(Element);
    if (!Value)
      return std::nullopt;
    Members.push_back(*Value);
  }
  return Members;
}

/// A MEMBERSHIP guard's "is a member" reading: `find(collection, param)
/// != collection.end()` (or the `== end()` spelling on the false side)
/// over a local const array of integer literals proves param is one of
/// the members, so the window meets the members' HULL [min, max] —
/// a window cannot state the scatter set exactly (the kernel's oneOf
/// vocabulary is the exact answer, not this unit's), and the hull is
/// the over-approximating sound side, tight at both edges. Recognized
/// on: a `!=` whose one side is a call whose callee's qualified name
/// contains "find" (std::find, and std::ranges::find's own CPO
/// operator() alike) carrying the array and the parameter among its
/// arguments, and whose other side is `.end()` on the SAME array.
/// Anything else narrows nothing.
bool applyMembershipGuard(const clang::Expr *Cond,
                          const clang::ParmVarDecl *Param,
                          SignedWindow &Window) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  const clang::Expr *LHS = nullptr;
  const clang::Expr *RHS = nullptr;
  if (Bin && Bin->getOpcode() == clang::BO_NE) {
    LHS = Bin->getLHS()->IgnoreParenImpCasts();
    RHS = Bin->getRHS()->IgnoreParenImpCasts();
  } else if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(
                 Cond->IgnoreParenImpCasts())) {
    if (Op->getOperator() != clang::OO_ExclaimEqual || Op->getNumArgs() != 2)
      return false;
    LHS = Op->getArg(0)->IgnoreParenImpCasts();
    RHS = Op->getArg(1)->IgnoreParenImpCasts();
  } else {
    return false;
  }

  const auto *Find = clang::dyn_cast<clang::CallExpr>(LHS);
  const clang::Expr *End = RHS;
  if (!Find || clang::isa<clang::CXXMemberCallExpr>(Find)) {
    Find = clang::dyn_cast<clang::CallExpr>(RHS);
    End = LHS;
    if (!Find || clang::isa<clang::CXXMemberCallExpr>(Find))
      return false;
  }
  const clang::FunctionDecl *Callee = Find->getDirectCallee();
  if (!Callee || Callee->getQualifiedNameAsString().find("find") == std::string::npos)
    return false;

  const clang::VarDecl *Collection = nullptr;
  bool ParamPresent = false;
  std::optional<std::vector<int64_t>> Members;
  for (const clang::Expr *Arg : Find->arguments()) {
    const clang::Expr *Stripped = Arg->IgnoreParenImpCasts();
    if (signedParam(Stripped) == Param) {
      ParamPresent = true;
      continue;
    }
    if (std::optional<std::vector<int64_t>> Read = localArrayLiteralMembers(Stripped)) {
      Members = std::move(Read);
      Collection = clang::cast<clang::VarDecl>(
          clang::cast<clang::DeclRefExpr>(Stripped)->getDecl());
    }
  }
  if (!ParamPresent || !Members || Members->empty() || !Collection)
    return false;

  const auto *EndCall = clang::dyn_cast<clang::CXXMemberCallExpr>(End);
  if (!EndCall)
    return false;
  const clang::FunctionDecl *EndCallee = EndCall->getDirectCallee();
  if (!EndCallee || EndCallee->getNameAsString() != "end")
    return false;
  const auto *EndRef = clang::dyn_cast<clang::DeclRefExpr>(
      EndCall->getImplicitObjectArgument()->IgnoreParenImpCasts());
  if (!EndRef || EndRef->getDecl() != Collection)
    return false;

  int64_t Lo = (*Members)[0];
  int64_t Hi = (*Members)[0];
  for (int64_t Member : *Members) {
    Lo = std::min(Lo, Member);
    Hi = std::max(Hi, Member);
  }
  Window.Lo = std::max(Window.Lo, Lo);
  Window.Hi = std::min(Window.Hi, Hi);
  return true;
}

bool narrowWindowByCondition(const clang::Expr *Cond,
                             const clang::ParmVarDecl *Param,
                             SignedWindow &Window) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  if (applyMembershipGuard(Cond, Param, Window))
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    bool Left = narrowWindowByCondition(Bin->getLHS(), Param, Window);
    bool Right = narrowWindowByCondition(Bin->getRHS(), Param, Window);
    return Left || Right;
  }
  const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
  if (Not && Not->getOpcode() == clang::UO_LNot)
    return narrowWindowByConditionFalse(Not->getSubExpr(), Param, Window);
  // The bare parameter as its own condition ([conv.bool]: a nonzero
  // value converts to true) — truthiness on the integer domain is
  // exactly "!= 0": a 0 edge trims; an interior 0 is a hole one
  // window cannot state and trims nothing.
  if (signedParam(Stripped) == Param) {
    if (Window.Lo == 0) {
      Window.Lo = 1;
      return true;
    }
    if (Window.Hi == 0) {
      Window.Hi = -1;
      return true;
    }
    return false;
  }
  return applyComparisonBound(Cond, Param, Window, /*Truth=*/true);
}

bool narrowWindowByConditionFalse(const clang::Expr *Cond,
                                  const clang::ParmVarDecl *Param,
                                  SignedWindow &Window) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
  if (Bin && Bin->getOpcode() == clang::BO_LOr) {
    // ¬(a || b) proves ¬a AND ¬b — De Morgan, [expr.log.or].
    bool Left = narrowWindowByConditionFalse(Bin->getLHS(), Param, Window);
    bool Right = narrowWindowByConditionFalse(Bin->getRHS(), Param, Window);
    return Left || Right;
  }
  const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
  if (Not && Not->getOpcode() == clang::UO_LNot)
    return narrowWindowByCondition(Not->getSubExpr(), Param, Window);
  // The bare parameter as its own condition, FALSE: [conv.bool]'s
  // zero-converts-to-false is exact — the value IS 0.
  if (signedParam(Stripped) == Param) {
    Window.Lo = std::max(Window.Lo, static_cast<int64_t>(0));
    Window.Hi = std::min(Window.Hi, static_cast<int64_t>(0));
    return true;
  }
  // `&&` under falsity proves no single window (either conjunct alone
  // could have failed) — applyComparisonBound refuses the shape below.
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return false;
  return applyComparisonBound(Cond, Param, Window, /*Truth=*/false);
}

namespace {

/// True when Var's address is ever taken anywhere under Root — a
/// UnaryOperator(UO_AddrOf) whose operand peels to a DeclRefExpr
/// naming Var. localVarWindowAtUse declines outright when this is
/// true anywhere in Body, since an aliased local's value may change
/// between any two statements through the alias, and this walk reads
/// statements as a sequential list.
class AddressTakenVisitor
    : public clang::RecursiveASTVisitor<AddressTakenVisitor> {
public:
  explicit AddressTakenVisitor(const clang::VarDecl &Var) : Var(Var) {}

  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() != clang::UO_AddrOf)
      return true;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        UO->getSubExpr()->IgnoreParenImpCasts());
    if (Ref && Ref->getDecl() == &Var)
      AddressTaken = true;
    return true;
  }

  bool AddressTaken = false;

private:
  const clang::VarDecl &Var;
};

bool isAddressTakenAnywhere(const clang::CompoundStmt &Body,
                             const clang::VarDecl &Var) {
  AddressTakenVisitor Visitor(Var);
  Visitor.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return Visitor.AddressTaken;
}

/// The element count a local sequence's own brace initializer states —
/// `std::vector<int> v{1, 2, 3}` counts 3 through whatever construct/
/// initializer-list wrapping the AST records, and `std::array a{...}`'s
/// aggregate nesting peels one level the same way. std::nullopt when no
/// initializer list is found on the peel path.
std::optional<int64_t> literalInitElementCount(const clang::VarDecl &Var) {
  const clang::Expr *Cursor = Var.getAnyInitializer();
  if (!Cursor)
    return std::nullopt;
  for (int Steps = 0; Cursor && Steps < 8; ++Steps) {
    Cursor = Cursor->IgnoreImplicit();
    if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Cursor)) {
      const clang::Expr *Only =
          List->getNumInits() == 1 ? List->getInit(0)->IgnoreImplicit() : nullptr;
      if (Only && clang::isa<clang::InitListExpr>(Only))
        return clang::cast<clang::InitListExpr>(Only)->getNumInits();
      return List->getNumInits();
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor)) {
      if (Construct->getNumArgs() != 1)
        return std::nullopt;
      Cursor = Construct->getArg(0);
      continue;
    }
    if (const auto *Std =
            clang::dyn_cast<clang::CXXStdInitializerListExpr>(Cursor)) {
      Cursor = Std->getSubExpr();
      continue;
    }
    return std::nullopt;
  }
  return std::nullopt;
}

/// How many times Var is read by name anywhere under Body — the
/// single-use gate the size() reader asks before trusting the
/// initializer's element count.
class DeclRefCounter : public clang::RecursiveASTVisitor<DeclRefCounter> {
public:
  explicit DeclRefCounter(const clang::VarDecl &Var) : Var(Var) {}
  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == &Var)
      ++Count;
    return true;
  }
  int Count = 0;

private:
  const clang::VarDecl &Var;
};

int countDeclRefs(const clang::CompoundStmt &Body, const clang::VarDecl &Var) {
  DeclRefCounter Counter(Var);
  Counter.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return Counter.Count;
}

/// The window one plain-assignment RHS (or a declaration's own
/// initializer) contributes: the expression's own integer literal; a
/// conversion call's image (`std::stoi` — the full int window); a
/// float-to-integer cast's truncated image over a derivable float
/// operand window ([conv.fpint], via floatOperandWindow when the
/// caller hands a Body); or — when RHS instead reads a fixed-width
/// signed integer ParmVarDecl — that parameter's declared-type window
/// narrowed by Conditions (the single-level if-guards enclosing the
/// assignment, read the same way GuardedDivide.cpp narrows a divisor).
/// Anything else is not a shape this reads, so it returns
/// std::nullopt — the caller declines the whole derivation rather than
/// guess at an unread shape.
std::optional<SignedWindow>
assignedValueWindow(clang::ASTContext &Context, const clang::Expr *RHS,
                     const std::vector<const clang::Expr *> &Conditions,
                     const clang::CompoundStmt *Body) {
  if (std::optional<int64_t> Literal = integerLiteralValue(RHS))
    return SignedWindow{*Literal, *Literal};

  // Any integer COMPILE-TIME CONSTANT folds to its one value —
  // `std::numeric_limits<int32_t>::max()`, a constexpr arithmetic
  // chain, a named constant ([expr.const]'s own evaluation, asked of
  // clang directly rather than re-derived).
  {
    clang::Expr::EvalResult Folded;
    if (!RHS->isValueDependent() && RHS->getType()->isIntegerType() &&
        RHS->EvaluateAsInt(Folded, Context)) {
      const llvm::APSInt &Value = Folded.Val.getInt();
      if (Value.isSigned() ? Value.isSignedIntN(64) : Value.isIntN(63))
        return SignedWindow{Value.getExtValue(), Value.getExtValue()};
    }
  }

  // `<literal-initialized single-use local sequence>.size()` is the
  // initializer's own element count ([sequence.reqmts]: size() is the
  // number of elements) — read only when the sequence local has no
  // OTHER use before this read (a second use could have grown or
  // shrunk it, and this straight-line reader tracks no mutation).
  if (const auto *SizeCall =
          clang::dyn_cast<clang::CXXMemberCallExpr>(RHS->IgnoreParenImpCasts())) {
    if (const clang::FunctionDecl *SizeCallee = SizeCall->getDirectCallee()) {
      if (SizeCallee->getNameAsString() == "size" && Body) {
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                SizeCall->getImplicitObjectArgument()->IgnoreParenImpCasts())) {
          if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
            std::optional<int64_t> Count = literalInitElementCount(*Var);
            if (Count && countDeclRefs(*Body, *Var) == 1)
              return SignedWindow{*Count, *Count};
          }
        }
      }
    }
  }

  // `c ? a : b` contributes the union of its arm windows — the
  // condition HOLDS on the then-arm (pushed as one more enclosing
  // fact) and fails on the else-arm (read under the outer facts
  // alone; the falsity is not folded, a sound over-approximation).
  // The window carrier answers the union as its hull ([expr.cond]).
  if (const auto *Ternary = clang::dyn_cast<clang::ConditionalOperator>(
          RHS->IgnoreParenImpCasts())) {
    std::vector<const clang::Expr *> ThenConditions = Conditions;
    ThenConditions.push_back(Ternary->getCond());
    std::optional<SignedWindow> Then = assignedValueWindow(
        Context, Ternary->getTrueExpr()->IgnoreParenImpCasts(),
        ThenConditions, Body);
    std::optional<SignedWindow> Else = assignedValueWindow(
        Context, Ternary->getFalseExpr()->IgnoreParenImpCasts(), Conditions,
        Body);
    if (Then && Else)
      return SignedWindow{std::min(Then->Lo, Else->Lo),
                          std::max(Then->Hi, Else->Hi)};
    return std::nullopt;
  }

  // `d.count()` on a std::chrono::duration receiver
  // ([time.duration.observer]): the receiver's own SOURCE window, at
  // the receiver's own Period, read exactly (no rounding, no clamping)
  // — ChronoDurationWindow.h's own chronoDurationCountWindow, the
  // temporal lane's sourceWindowOf derivation exported for exactly this
  // gap (this branch previously declined every callee but std::stoi
  // unconditionally, so a `.count()` RHS never reached any
  // duration-aware reading — A13's own `int32_t count =
  // static_cast<int32_t>(d.count());` rows). Checked BEFORE the
  // CXXMemberCallExpr is narrowed to a plain CallExpr below, since
  // CXXMemberCallExpr IS-A CallExpr and `.count()`'s own
  // getDirectCallee() would otherwise fall through to the std::stoi
  // check and decline. A non-duration member call, or a duration
  // receiver whose own source is not one of ChronoDurationWindow.h's
  // recognized shapes, falls through to the plain-call check below
  // unchanged (chronoDurationCountWindow's own decline is silent by
  // design — see that header's own doc comment).
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          RHS->IgnoreParenImpCasts())) {
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (Method && simpleName(Method) == "count") {
      if (std::optional<SignedWindow> Counted = chronoDurationCountWindow(
              Context, MemberCall->getImplicitObjectArgument(), Body))
        return Counted;
    }
  }

  // `.size()`/find-family calls on a std::string receiver
  // ([string.capacity]/[string.find]): StringMethodWindows.h's own
  // stringMethodResultWindow, the string-method twin of
  // chronoDurationCountWindow's own gap just above (this branch
  // previously had a `.size()` arm reading ONLY literalInitElementCount,
  // which never terminates on a bare StringLiteral initializer, and no
  // arm at all for find/rfind/find_first_of/find_last_of/
  // find_first_not_of/find_last_not_of — so `std::string s = "AA";
  // s.size()` and every find-family result fell through undetermined,
  // A3.xfer.length's/A3.xfer.search's own rows). Checked BEFORE the
  // CXXMemberCallExpr is narrowed to a plain CallExpr below, the SAME
  // ordering the `.count()` branch above already takes ahead of it,
  // since CXXMemberCallExpr IS-A CallExpr. A non-string member call, or
  // a call shape stringMethodResultWindow does not recognize, falls
  // through to the plain-call check below unchanged (that function's own
  // decline is silent by design — see its own header doc comment).
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          RHS->IgnoreParenImpCasts())) {
    if (std::optional<SignedWindow> Result =
            stringMethodResultWindow(MemberCall))
      return Result;
  }

  // A conversion call's own IMAGE: `std::stoi(<text>)` returns an int
  // wherever it returns at all ([string.conversions] — the converted
  // value, throwing when the text holds none), so the contributed
  // window is the full int window; the failure arm is the language's
  // own throw, the effect rows' business rather than this window's.
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(RHS->IgnoreParenImpCasts())) {
    if (const clang::FunctionDecl *Callee = Call->getDirectCallee()) {
      if (Callee->getQualifiedNameAsString() == "std::stoi")
        return SignedWindow{-2147483648LL, 2147483647LL};
    }
    return std::nullopt;
  }

  if (const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(RHS->IgnoreParens())) {
    if (Cast->getType()->isIntegerType()) {
      // Integer-to-integer: the operand's own derived window passes
      // through when it fits the target type's range — [conv.integral]
      // would otherwise wrap, and a wrapping cast's window is not this
      // reader's claim.
      if (std::optional<SignedWindow> Operand = assignedValueWindow(
              Context, Cast->getSubExpr()->IgnoreParenImpCasts(), Conditions,
              Body)) {
        std::optional<SignedWindow> TargetRange =
            signedIntegerWindow(Context, Cast->getType());
        if (TargetRange && Operand->Lo >= TargetRange->Lo &&
            Operand->Hi <= TargetRange->Hi)
          return Operand;
        return std::nullopt;
      }
      // A float-to-integer cast's own IMAGE ([conv.fpint]: the
      // fractional part is discarded — truncation toward zero) over a
      // float operand whose window floatOperandWindow derives: the
      // truncated endpoints. Outside int's own range, or underivable,
      // declines.
      if (Body) {
        std::optional<FloatWindow> Operand =
            floatOperandWindow(Context, *Body, Cast->getSubExpr(), Conditions);
        if (Operand && std::isfinite(Operand->Lo) &&
            std::isfinite(Operand->Hi) && Operand->Lo >= -2147483648.0 &&
            Operand->Hi <= 2147483647.0)
          return SignedWindow{static_cast<int64_t>(std::trunc(Operand->Lo)),
                              static_cast<int64_t>(std::trunc(Operand->Hi))};
      }
      return std::nullopt;
    }
  }

  const clang::ParmVarDecl *Param = signedParam(RHS);
  if (!Param)
    return std::nullopt;
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, Param->getType());
  if (!Window)
    return std::nullopt;
  SignedWindow Narrowed = *Window;
  for (const clang::Expr *Cond : Conditions)
    narrowWindowByCondition(Cond, Param, Narrowed);
  return Narrowed;
}

/// The hull of two windows — [min(Lo,Lo'), max(Hi,Hi')] — the value an
/// if-guarded assignment contributes when joined with the value that
/// held before the guard: the branch may or may not run, so the use
/// site admits either.
SignedWindow joinWindows(const SignedWindow &A, const SignedWindow &B) {
  return SignedWindow{std::min(A.Lo, B.Lo), std::max(A.Hi, B.Hi)};
}

/// True when Branch contains a nested if, a loop (for/while/do), or a
/// nested function/lambda anywhere inside it — the forms
/// localVarWindowAtUse declines rather than reads, since this walk
/// only attempts straight-line code plus a single level of
/// if-branching (narrow_sum's own shape), never a general
/// control-flow join.
class NestedFormVisitor : public clang::RecursiveASTVisitor<NestedFormVisitor> {
public:
  bool VisitIfStmt(clang::IfStmt *) {
    Found = true;
    return false;
  }
  bool VisitForStmt(clang::ForStmt *) {
    Found = true;
    return false;
  }
  bool VisitWhileStmt(clang::WhileStmt *) {
    Found = true;
    return false;
  }
  bool VisitDoStmt(clang::DoStmt *) {
    Found = true;
    return false;
  }
  bool VisitFunctionDecl(clang::FunctionDecl *) {
    Found = true;
    return false;
  }
  bool VisitLambdaExpr(clang::LambdaExpr *) {
    Found = true;
    return false;
  }
  bool Found = false;
};

/// True when Branch is nullptr (an absent else — trivially readable)
/// or contains none of NestedFormVisitor's declined forms.
bool branchReadable(const clang::Stmt *Branch) {
  if (!Branch)
    return true;
  NestedFormVisitor Visitor;
  Visitor.TraverseStmt(const_cast<clang::Stmt *>(Branch));
  return !Visitor.Found;
}

/// Reads every top-level `Var = RHS;` assignment inside Branch — a
/// single assignment statement, or every top-level assignment
/// statement inside a CompoundStmt (`{ ... }`) — and folds them left
/// to right into Seed (sequential reassignment inside the same
/// branch replaces, exactly as the outer statement-list walk does).
/// Conditions is the enclosing if-guard, passed through so a
/// parameter-sourced RHS can be narrowed by it. Returns std::nullopt
/// when an assignment's RHS is not one of the two shapes
/// assignedValueWindow reads.
std::optional<SignedWindow>
foldBranchAssignments(clang::ASTContext &Context, const clang::Stmt *Branch,
                       const clang::VarDecl &Var,
                       const std::vector<const clang::Expr *> &Conditions,
                       const SignedWindow &Seed,
                       const clang::CompoundStmt *Body) {
  std::optional<SignedWindow> Value = Seed;
  auto applyIfAssignsVar = [&](const clang::Stmt *S) {
    const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S);
    if (!BO || BO->getOpcode() != clang::BO_Assign)
      return true;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    if (!Ref || Ref->getDecl() != &Var)
      return true;
    Value = assignedValueWindow(Context, BO->getRHS(), Conditions, Body);
    return Value.has_value();
  };

  if (!Branch)
    return Value;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Branch)) {
    for (const clang::Stmt *S : Compound->body()) {
      if (!applyIfAssignsVar(S))
        return std::nullopt;
    }
    return Value;
  }
  if (!applyIfAssignsVar(Branch))
    return std::nullopt;
  return Value;
}

} // namespace

std::optional<SignedWindow>
localVarWindowAtUse(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                     const clang::VarDecl &Var, clang::SourceLocation UseLoc) {
  if (!Var.hasInit())
    return std::nullopt;
  if (isAddressTakenAnywhere(Body, Var))
    return std::nullopt;

  clang::SourceManager &SM = Context.getSourceManager();
  auto precedesUse = [&SM, UseLoc](clang::SourceLocation Loc) {
    return SM.isBeforeInTranslationUnit(Loc, UseLoc);
  };

  std::optional<SignedWindow> Current =
      assignedValueWindow(Context, Var.getInit()->IgnoreParenImpCasts(), {},
                          &Body);
  if (!Current)
    return std::nullopt;

  for (const clang::Stmt *S : Body.body()) {
    if (!precedesUse(S->getBeginLoc()))
      break;

    // A DeclStmt only matters here when it is Var's OWN declaration,
    // already read above as the seed value — skip it (and every other
    // declaration) rather than re-reading it as an assignment.
    if (clang::isa<clang::DeclStmt>(S))
      continue;

    // A plain top-level assignment `Var = RHS;` replaces Current.
    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
      if (BO->getOpcode() == clang::BO_Assign) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            BO->getLHS()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Var) {
          std::optional<SignedWindow> Assigned =
              assignedValueWindow(Context, BO->getRHS(), {}, &Body);
          if (!Assigned)
            return std::nullopt;
          Current = Assigned;
        }
        continue;
      }
      // Any other BinaryOperator opcode at top level does not touch
      // Var directly enough to read here; a compound assignment
      // (`Var += 1`) is a CompoundAssignOperator, a distinct AST node
      // handled by the branch below (it is never read either).
      continue;
    }
    if (clang::isa<clang::CompoundAssignOperator>(S) ||
        clang::isa<clang::UnaryOperator>(S)) {
      // `Var += 1`, `Var++`/`Var--` — not one of the two shapes this
      // reads. Only decline the derivation if the mutated operand is
      // actually Var; anything else is irrelevant and skipped.
      const clang::Expr *Operand = nullptr;
      if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S))
        Operand = CAO->getLHS();
      else if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(S))
        Operand = UO->getSubExpr();
      const auto *Ref = Operand ? clang::dyn_cast<clang::DeclRefExpr>(
                                       Operand->IgnoreParenImpCasts())
                                 : nullptr;
      if (Ref && Ref->getDecl() == &Var)
        return std::nullopt;
      continue;
    }

    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If)
      continue;

    // Decline anything but a single level of if-branching: a nested
    // if, a loop, or a nested function/lambda inside either branch
    // means this straight-line-plus-one-level walk does not attempt
    // the shape.
    if (!branchReadable(If->getThen()) || !branchReadable(If->getElse()))
      return std::nullopt;

    std::vector<const clang::Expr *> Conditions{If->getCond()};
    SignedWindow BeforeIf = *Current;

    // The THEN-branch's own condition narrows a parameter-sourced
    // assignment inside it; the fall-through-if-no-else path carries
    // BeforeIf unchanged, so seeding ThenValue's fold with BeforeIf
    // and reading no assignment leaves it BeforeIf exactly.
    std::optional<SignedWindow> ThenValue = foldBranchAssignments(
        Context, If->getThen(), Var, Conditions, BeforeIf, &Body);
    if (!ThenValue)
      return std::nullopt;

    // An absent `else` means that path carries BeforeIf unchanged too
    // (the condition is false there, so Var keeps its pre-if value);
    // a present `else` reads its own assignments the same way, with
    // no condition narrowing (the condition is FALSE on this path).
    std::optional<SignedWindow> ElseValue =
        foldBranchAssignments(Context, If->getElse(), Var, {}, BeforeIf, &Body);
    if (!ElseValue)
      return std::nullopt;

    // Both branches may or may not run relative to each other from
    // the use site's point of view (the use is after the whole if),
    // so the value there is the hull of whichever the THEN-branch
    // leaves Var at and whichever the ELSE-branch (or the unchanged
    // fall-through) leaves it at.
    Current = joinWindows(*ThenValue, *ElseValue);
  }

  return Current;
}

namespace {

/// True when Then unconditionally leaves the function — the SAME
/// early-return shape GuardedDivide.cpp's/Remainder.cpp's/LoopWalk.cpp's
/// own thenAlwaysReturns each read, duplicated here rather than shared
/// (the shape is three lines, and every other unit already restates it
/// locally instead of exposing a symbol for it).
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return Compound->size() == 1 &&
           clang::isa<clang::ReturnStmt>(*Compound->body_begin());
  }
  return false;
}

/// The negated opcode for the four ordering comparisons — `<` negates
/// to `>=`, `<=` to `>`, `>` to `<=`, `>=` to `<`. `==`/`!=` have no
/// entry here: an early-return `if (Param == literal) { return ...;
/// }`'s fall-through proves Param != literal, a POINT exclusion rather
/// than a bound applyComparisonBound's table can state (that shape is
/// GuardedDivide.cpp's/Remainder.cpp's own isEqualsZeroGuard territory,
/// read separately by the callers that already own a zero-exclusion
/// question — this reader stays scoped to the ordering bounds
/// applyComparisonBound already knows).
std::optional<clang::BinaryOperatorKind>
negatedOrderingOpcode(clang::BinaryOperatorKind Op) {
  switch (Op) {
  case clang::BO_LT: return clang::BO_GE;
  case clang::BO_LE: return clang::BO_GT;
  case clang::BO_GT: return clang::BO_LE;
  case clang::BO_GE: return clang::BO_LT;
  default: return std::nullopt;
  }
}

/// One early-return guard `if (Param <op> literal) { return ...; }`'s
/// own contribution to Param's fall-through window: the bound its
/// NEGATED condition proves true, read through the SAME
/// applyComparisonBound table StatementWalk.cpp's own loop-exit reading
/// already uses for this exact negation (a guard's condition reading
/// FALSE on the continuation is the same fact as its negation reading
/// TRUE). Declines (returns false, leaving Window untouched) for `==`/
/// `!=` and for a condition not shaped as `Param <op> literal` at all
/// — applyComparisonBound's own normalize-then-switch handles the
/// mirrored-spelling case (`literal <op> Param`) once handed the
/// negated opcode, so this only needs to negate the opcode before
/// delegating, not re-read the operand positions itself.
bool applyEarlyReturnFallThroughBound(const clang::Expr *Cond,
                                      const clang::ParmVarDecl *Param,
                                      SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<clang::BinaryOperatorKind> Negated =
      negatedOrderingOpcode(Bin->getOpcode());
  if (!Negated)
    return false;

  // Build the negated comparison's own LHS/RHS reading by delegating to
  // applyComparisonBound with a temporary BinaryOperator is not
  // possible without constructing a new AST node, so the same
  // normalize-then-switch applyComparisonBound performs is inlined
  // here directly against the negated opcode — the identical shape,
  // just without a real Expr for the negated comparison to hand off.
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();
  clang::BinaryOperatorKind Op = *Negated;
  std::optional<int64_t> Bound;
  if (signedParam(LHS) == Param) {
    Bound = integerLiteralValue(RHS);
  } else if (signedParam(RHS) == Param) {
    Bound = integerLiteralValue(LHS);
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  if (!Bound)
    return false;

  switch (Op) {
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Bound + 1);
    return true;
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Bound);
    return true;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Bound - 1);
    return true;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Bound);
    return true;
  default:
    return false;
  }
}

/// True when Use sits textually inside Cond's own source range — the
/// SAME-CONDITION case guardedParamWindowAtUse's THEN-branch/early-return
/// enclosures do not cover: a use inside the `if`'s own condition
/// expression, rather than inside either branch (B1.keep.offset's own
/// `n + k <= 150` conjunct, itself part of the very `if` whose earlier
/// conjuncts establish n's and k's own bounds).
bool conditionContainsUse(const clang::Expr *Cond, clang::SourceRange UseRange) {
  return Cond->getSourceRange().fullyContains(UseRange);
}

/// Narrows Window by every `&&`-conjunct of Cond that Use's own
/// short-circuit evaluation ALREADY DEPENDS ON — every leaf strictly to
/// Use's LEFT within the same top-level `&&` chain, plus (when Use sits
/// inside one leaf rather than being a leaf boundary itself) that
/// leaf's own left siblings. `&&`'s evaluation order is left-to-right
/// with the right operand evaluated only when the left is true
/// ([expr.log.and]), so every earlier conjunct of a `&&` chain
/// genuinely holds by the time a later conjunct (or a subexpression
/// inside one) runs — the same guarantee THEN-branch enclosure states
/// for a condition that has already finished evaluating TRUE, extended
/// here to a still-evaluating condition's own later conjuncts. A
/// leaf Use sits OUTSIDE entirely (Use is not textually inside Cond at
/// all) narrows nothing, the caller's own guard against that already
/// having been checked by conditionContainsUse. An `||` (or any other
/// non-`&&` compound) stops the recursion at that node: no conjunct
/// past it is unconditionally dominated, mirroring
/// narrowOperandByCondition's own decline shape for a non-`&&` node.
void narrowByLeftConjunctsOfUse(const clang::Expr *Cond,
                                const clang::ParmVarDecl *Param,
                                clang::SourceRange UseRange,
                                SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_LAnd)
    return;
  const clang::Expr *Left = Bin->getLHS();
  const clang::Expr *Right = Bin->getRHS();
  if (conditionContainsUse(Right, UseRange)) {
    // Use sits inside the RIGHT conjunct: the LEFT conjunct as a whole
    // already dominates (it ran and held TRUE before the right side
    // ever started), and any further left-conjunct structure nested
    // inside the right conjunct is read by recursing into it.
    narrowWindowByCondition(Left, Param, Window);
    narrowByLeftConjunctsOfUse(Right, Param, UseRange, Window);
    return;
  }
  if (conditionContainsUse(Left, UseRange)) {
    // Use sits inside the LEFT conjunct itself — recurse further left;
    // the right conjunct has not run yet and states nothing here.
    narrowByLeftConjunctsOfUse(Left, Param, UseRange, Window);
  }
}

} // namespace

std::optional<SignedWindow>
guardedParamWindowAtUse(const clang::ParmVarDecl &Param,
                         const clang::CompoundStmt &Body,
                         clang::SourceLocation Use) {
  clang::ASTContext &Context = Param.getASTContext();
  std::optional<SignedWindow> Declared =
      signedIntegerWindow(Context, Param.getType());
  if (!Declared)
    return std::nullopt;
  SignedWindow Window = *Declared;

  clang::SourceManager &SM = Context.getSourceManager();
  clang::SourceRange UseRange(Use, Use);
  auto dominatesUse = [&](const clang::Stmt *S) {
    return S->getSourceRange().fullyContains(UseRange);
  };
  auto precedesUse = [&](const clang::Stmt *S) {
    return SM.isBeforeInTranslationUnit(S->getEndLoc(), Use);
  };

  for (const clang::Stmt *S : Body.body()) {
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || !If->getCond())
      continue;

    // THEN-branch enclosure: Use sits textually inside this if's own
    // THEN-branch, so the condition holds wherever Use runs — the same
    // shape GuardedDivide.cpp's DivisionCollector::TraverseIfStmt
    // collects while walking down toward a division, read here
    // directly off Use's own location instead of a traversal stack
    // since this reader is called per-use rather than while walking.
    if (If->getThen() && dominatesUse(If->getThen())) {
      narrowWindowByCondition(If->getCond(), &Param, Window);
      continue;
    }

    // SAME-CONDITION enclosure: Use sits inside this if's own condition
    // expression rather than either branch — an addition inside a LATER
    // `&&`-conjunct of the same guard that establishes the fact
    // (B1.keep.offset's own `n + k <= 150`, the last conjunct of a
    // chain that bounds n and k earlier in the SAME condition). Every
    // conjunct Use's own short-circuit evaluation already depends on
    // narrows Window here, even though the condition as a whole has not
    // finished evaluating true yet.
    if (conditionContainsUse(If->getCond(), UseRange)) {
      narrowByLeftConjunctsOfUse(If->getCond(), &Param, UseRange, Window);
      continue;
    }

    // EARLY-RETURN guard: a top-level `if (...) { return ...; }` with
    // no `else`, sitting entirely before Use — LoopWalk.cpp's own
    // dominatingLowerBoundGuard scope, generalized here to the full
    // two-sided bound applyEarlyReturnFallThroughBound reads.
    if (!If->getElse() && thenAlwaysReturns(If->getThen()) &&
        precedesUse(If)) {
      applyEarlyReturnFallThroughBound(If->getCond(), &Param, Window);
    }
  }

  return Window;
}

std::string windowWire(int64_t Lo, int64_t Hi) {
  std::string Wire;
  Wire += R"({"forms":[)";
  Wire += R"({"form":"atLeast","a":{"num":)" + std::to_string(Lo) + R"(,"exp":0}},)";
  Wire += R"({"form":"atMost","a":{"num":)" + std::to_string(Hi) + R"(,"exp":0}},)";
  Wire += R"({"form":"integer"}]})";
  return Wire;
}

std::string oneOfWire(int64_t Value) {
  return oneOfWire(std::vector<int64_t>{Value});
}

std::string oneOfWire(const std::vector<int64_t> &Values) {
  std::string Wire;
  Wire += R"({"forms":[{"form":"oneOf","w":[)";
  for (std::size_t I = 0; I < Values.size(); ++I) {
    if (I != 0)
      Wire += ",";
    Wire += R"({"num":)" + std::to_string(Values[I]) + R"(,"exp":0})";
  }
  Wire += "]}]}";
  return Wire;
}

std::string windowMinusOneOfWire(int64_t Lo, int64_t Hi,
                                  const std::vector<int64_t> &Values) {
  std::string Wire;
  Wire += R"({"forms":[{"form":"difference","A":)";
  Wire += windowWire(Lo, Hi);
  Wire += R"(,"B":)";
  Wire += oneOfWire(Values);
  Wire += "}]}";
  return Wire;
}

} // namespace clang::tidy::refined
