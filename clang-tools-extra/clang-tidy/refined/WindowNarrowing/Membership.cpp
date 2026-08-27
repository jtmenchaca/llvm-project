#include "WindowNarrowing/Internal.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include <algorithm>
#include <iterator>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

/// The integer members of a local const array's own brace initializer —
/// `const std::array allowed{1, 2, 3}` reads back {1, 2, 3}. std::array
/// aggregate-initializes through a nested InitListExpr (the outer list
/// wraps the raw-array member's own list), so single-list nesting peels.
/// std::nullopt the moment any element is not a plain integer literal —
/// all-or-nothing, never a partial member list.
std::optional<std::vector<int64_t>>
localArrayLiteralMembers(const clang::Expr *E) {
  // A NAMED local reads through its own initializer; a braced TEMPORARY
  // written in place (`v == std::vector<int32_t>{1, 2}`) IS the
  // construction already, so the same peel runs on it directly. Both
  // spell the same fully-known member list.
  const clang::Expr *Init = E->IgnoreParenImpCasts();
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Init)) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->hasInit())
      return std::nullopt;
    Init = Var->getInit()->IgnoreParenImpCasts();
  }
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
               Construct && Construct->getNumArgs() >= 1) {
      // The initializer-list argument, which is not always the ONLY
      // argument. `std::vector<int32_t> v{1, 2}` calls a constructor of
      // one list argument, but `std::set<int32_t> s{1, 2}` calls
      // `set(initializer_list<value_type>, const Compare& = Compare(),
      // const Allocator& = Allocator())` ([set.overview]) — three
      // arguments, two of them defaulted. Requiring exactly one argument
      // therefore stopped the peel dead on every set/map literal, so
      // `members.contains(x)` over `const std::set<int32_t> members{1,
      // 2}` read NO member list and the membership guard proved nothing:
      // A8.guard.member's own `x` kept int32_t's whole range through a
      // guard that states {1, 2} exactly.
      //
      // The list argument is found by shape rather than by position: a
      // defaulted comparator/allocator argument is a CXXDefaultArgExpr
      // or its own construction, never the list.
      const clang::Expr *ListArg = nullptr;
      for (const clang::Expr *Arg : Construct->arguments()) {
        if (clang::isa<clang::CXXDefaultArgExpr>(Arg))
          continue;
        if (ListArg) {
          // A second written argument makes which one is the list
          // undecidable by shape, so nothing is peeled.
          ListArg = nullptr;
          break;
        }
        ListArg = Arg;
      }
      if (!ListArg)
        break;
      Init = ListArg;
    } else if (const auto *StdList =
                   clang::dyn_cast<clang::CXXStdInitializerListExpr>(Init)) {
      Init = StdList->getSubExpr();
    } else if (const auto *Materialize =
                   clang::dyn_cast<clang::MaterializeTemporaryExpr>(Init)) {
      Init = Materialize->getSubExpr();
    } else if (const auto *Bound =
                   clang::dyn_cast<clang::CXXBindTemporaryExpr>(Init)) {
      // A braced TEMPORARY's own destructor wrapping — the node a
      // `std::vector<int32_t>{1, 2}` written in place arrives under, and
      // one a named local's initializer never shows.
      Init = Bound->getSubExpr();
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

/// True when E names Param's own VALUE — the bare name, or the stored
/// field a declared refinement carries it in. A `Wide x` parameter
/// reaches a membership test as `x.value_`, since the refinement is a
/// class wrapping the integer, and matching only the bare name read past
/// every guard written over a refined parameter.
static bool namesParamValue(const clang::Expr *E, const clang::VarDecl *Param) {
  const clang::Expr *Bare = E->IgnoreParenImpCasts();
  if (namedVar(Bare) == Param)
    return true;
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Bare))
    if (!Member->isArrow())
      return namedVar(Member->getBase()->IgnoreParenImpCasts()) == Param;
  return false;
}

/// The members an ASSOCIATIVE container's own membership test proves,
/// when the container is a local whose braced initializer is fully
/// known: `const std::set<int32_t> members{1, 2}` plus
/// `members.contains(x)` proves x is one of {1, 2} exactly.
///
/// [associative.reqmts] specifies `b.contains(k)` as "Equivalent to:
/// return b.find(k) != b.end();" and `b.count(k)` as "The number of
/// elements with key equivalent to k" — so a true `contains(x)` (or
/// `count(x) > 0`, or a bare `count(x)` read as a condition) proves x
/// equals one of the container's elements. The
/// elements themselves come from the same reader an array's literal
/// members already use, which reads any local's braced integer
/// initializer regardless of the container type spelled.
///
/// std::nullopt when the condition is not that shape, when the
/// receiver is not such a local, or when the argument is not Param.
static std::optional<std::vector<int64_t>>
associativeMemberList(const clang::Expr *Cond, const clang::VarDecl *Param) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();

  // `s.count(x) > 0` / `s.count(x) != 0` — the pre-C++20 spelling of
  // the same question. Peel the comparison against zero and test the
  // call underneath.
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
    const clang::BinaryOperatorKind Op = Bin->getOpcode();
    if (Op == clang::BO_GT || Op == clang::BO_NE) {
      const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
      std::optional<int64_t> RHS = integerLiteralValue(Bin->getRHS());
      if (RHS && *RHS == 0)
        Stripped = LHS;
    }
  }

  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Stripped);
  if (!Call || Call->getNumArgs() != 1)
    return std::nullopt;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method)
    return std::nullopt;
  const std::string Name = Method->getNameAsString();
  if (Name != "contains" && Name != "count")
    return std::nullopt;
  if (!namesParamValue(Call->getArg(0)->IgnoreParenImpCasts(), Param))
    return std::nullopt;
  return localArrayLiteralMembers(
      Call->getImplicitObjectArgument()->IgnoreParenImpCasts());
}

/// Narrows Window to Members exactly — the sorted, deduplicated list
/// meeting whatever window stood before this guard ran, with Lo/Hi
/// still narrowed to the members' own hull. Shared by both membership
/// spellings so each proves the same thing.
static void narrowToMembers(const std::vector<int64_t> &Members,
                            SignedWindow &Window) {
  int64_t Lo = Members[0];
  int64_t Hi = Members[0];
  for (int64_t Member : Members) {
    Lo = std::min(Lo, Member);
    Hi = std::max(Hi, Member);
  }
  std::vector<int64_t> Sorted(Members);
  std::sort(Sorted.begin(), Sorted.end());
  Sorted.erase(std::unique(Sorted.begin(), Sorted.end()), Sorted.end());
  std::vector<int64_t> Scatter;
  for (int64_t Member : Sorted) {
    if (Member >= Window.Lo && Member <= Window.Hi)
      Scatter.push_back(Member);
  }
  if (Window.Exact) {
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
}

bool applyMembershipGuard(const clang::Expr *Cond,
                          const clang::VarDecl *Param,
                          SignedWindow &Window) {
  // The associative spelling — `s.contains(x)`, `s.count(x) > 0` — is
  // the same membership question the find/end shape below asks, and
  // proves the same exact member list.
  if (std::optional<std::vector<int64_t>> Members =
          associativeMemberList(Cond, Param);
      Members && !Members->empty()) {
    narrowToMembers(*Members, Window);
    return true;
  }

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
    if (namesParamValue(Stripped, Param)) {
      ParamPresent = true;
      continue;
    }
    // Only a NAMED collection here: the end-iterator check below compares
    // against `Collection.end()`, which needs the declaration to compare
    // to. localArrayLiteralMembers also reads a braced temporary now, and
    // that has no declaration — so the cast is guarded rather than
    // assumed.
    const auto *CollectionRef = clang::dyn_cast<clang::DeclRefExpr>(Stripped);
    if (!CollectionRef)
      continue;
    if (std::optional<std::vector<int64_t>> Read = localArrayLiteralMembers(Stripped)) {
      Members = std::move(Read);
      Collection = clang::dyn_cast<clang::VarDecl>(CollectionRef->getDecl());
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

  // The EXACT scatter this guard proves: the array's own members,
  // sorted and deduplicated, intersected with whatever window stood
  // BEFORE this guard ran — a guard nested inside an already-narrowed
  // window (an outer `x >= 100` ahead of this membership test, say)
  // never claims a member that window had already excluded. Kept
  // alongside the hull [Lo, Hi] narrowToMembers still narrows Window
  // to, never in place of it: every other reader of Window.Lo/Hi
  // stays correct, and Window.Exact is the extra, tighter claim this
  // guard's construction is fully known enough to state.
  narrowToMembers(*Members, Window);
  return true;
}

} // namespace clang::tidy::refined
