#include "WindowNarrowing/Internal.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include <algorithm>
#include <iterator>

namespace clang::tidy::refined {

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

bool applyMembershipGuard(const clang::Expr *Cond,
                          const clang::VarDecl *Param,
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
    if (namedVar(Stripped) == Param) {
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

  // The EXACT scatter this guard proves: the array's own members,
  // sorted and deduplicated, intersected with whatever window stood
  // BEFORE this guard ran — a guard nested inside an already-narrowed
  // window (an outer `x >= 100` ahead of this membership test, say)
  // never claims a member that window had already excluded. Kept
  // alongside the hull [Lo, Hi] the code below still narrows Window
  // to, never in place of it: every other reader of Window.Lo/Hi
  // stays correct, and Window.Exact is the extra, tighter claim this
  // guard's construction is fully known enough to state.
  std::vector<int64_t> Sorted(*Members);
  std::sort(Sorted.begin(), Sorted.end());
  Sorted.erase(std::unique(Sorted.begin(), Sorted.end()), Sorted.end());
  std::vector<int64_t> Scatter;
  for (int64_t Member : Sorted) {
    if (Member >= Window.Lo && Member <= Window.Hi)
      Scatter.push_back(Member);
  }
  if (Window.Exact) {
    // A SECOND membership guard over the same parameter: the value
    // must be a member of BOTH arrays — the two scatter lists meet.
    std::vector<int64_t> Met;
    std::set_intersection(Window.Exact->begin(), Window.Exact->end(),
                          Scatter.begin(), Scatter.end(),
                          std::back_inserter(Met));
    Window.Exact = std::move(Met);
  } else {
    Window.Exact = std::move(Scatter);
  }

  Window.Lo = std::max(Window.Lo, Lo);
  Window.Hi = std::min(Window.Hi, Hi);
  return true;
}

} // namespace clang::tidy::refined
