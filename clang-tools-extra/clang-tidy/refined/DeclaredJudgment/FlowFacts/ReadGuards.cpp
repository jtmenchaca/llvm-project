#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclNames.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <functional>
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

const clang::Expr *peelReadWrappers(const clang::Expr *E) {
  // Null-safe: algorithmArg answers nullptr past the end of a call's own
  // arguments, and several readers hand its result straight here.
  if (!E)
    return nullptr;
  for (;;) {
    const clang::Expr *Start = E;
    E = E->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E))
      E = Cleanups->getSubExpr();
    else if (const auto *Materialize =
                 clang::dyn_cast<clang::MaterializeTemporaryExpr>(E))
      E = Materialize->getSubExpr();
    else if (const auto *Bound =
                 clang::dyn_cast<clang::CXXBindTemporaryExpr>(E))
      E = Bound->getSubExpr();
    else if (const auto *Construct =
                 clang::dyn_cast<clang::CXXConstructExpr>(E);
             Construct && Construct->getNumArgs() == 1 &&
             Construct->getConstructor() &&
             Construct->getConstructor()->isCopyOrMoveConstructor() &&
             Construct->getArg(0)->getType()
                     .getNonReferenceType()
                     .getUnqualifiedType()
                     .getCanonicalType() ==
                 Construct->getType()
                     .getUnqualifiedType()
                     .getCanonicalType())
      // A COPY of the very same type is not a step in the derivation:
      // `return std::get<0>(t);` where the declared return is the slot's
      // own type builds an `Age` from an `Age`, and the value is the one
      // underneath. Every reader keying on the read's own syntax
      // (`std::get<0>(t)`, `v[0]`) saw the constructor node instead and
      // matched nothing. Restricted to a same-type single-argument copy
      // so a genuine CONVERSION — `Age{first}`, where the argument's own
      // set is the question — is left standing, since peeling that one
      // would hand callers the argument as though it were the
      // construction.
      E = Construct->getArg(0);
    if (E == Start)
      return E;
  }
}

const clang::Expr *peelReadWrappersAndCasts(const clang::Expr *E) {
  if (!E)
    return nullptr;
  for (;;) {
    const clang::Expr *Start = peelReadWrappers(E);
    if (!Start)
      return nullptr;
    E = Start->IgnoreParenCasts();
    if (E == Start)
      return E;
  }
}

const clang::ValueDecl *namedValue(const clang::Expr *E) {
  const auto *Ref =
      clang::dyn_cast_or_null<clang::DeclRefExpr>(peelReadWrappers(E));
  return Ref ? clang::dyn_cast<clang::ValueDecl>(Ref->getDecl()) : nullptr;
}

bool applyReadComparisonBound(
    const clang::Expr *Cond,
    const std::function<bool(const clang::Expr *)> &Matches,
    SignedWindow &Window) {
  // A comparison whose operands are class types (an `Age` element
  // against a literal) resolves to an overloaded operator and arrives
  // as a CXXOperatorCallExpr; one between built-in operands is a
  // BinaryOperator. Both name the same condition.
  clang::BinaryOperatorKind Op;
  const clang::Expr *Lhs = nullptr;
  const clang::Expr *Rhs = nullptr;
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
    Op = Bin->getOpcode();
    Lhs = Bin->getLHS();
    Rhs = Bin->getRHS();
  } else if (const auto *Call =
                 clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped)) {
    if (Call->getNumArgs() != 2)
      return false;
    switch (Call->getOperator()) {
    case clang::OO_EqualEqual: Op = clang::BO_EQ; break;
    case clang::OO_ExclaimEqual: Op = clang::BO_NE; break;
    case clang::OO_Less: Op = clang::BO_LT; break;
    case clang::OO_Greater: Op = clang::BO_GT; break;
    case clang::OO_LessEqual: Op = clang::BO_LE; break;
    case clang::OO_GreaterEqual: Op = clang::BO_GE; break;
    default: return false;
    }
    Lhs = Call->getArg(0);
    Rhs = Call->getArg(1);
  } else if (const auto *Rewritten =
                 clang::dyn_cast<clang::CXXRewrittenBinaryOperator>(
                     Stripped)) {
    // A C++20 rewritten comparison ([over.match.oper]) — neither of the
    // two node kinds above. The operands and operator AS WRITTEN are
    // what the guard states.
    Op = Rewritten->getOperator();
    Lhs = Rewritten->getLHS();
    Rhs = Rewritten->getRHS();
  } else {
    return false;
  }

  std::optional<int64_t> Literal;
  bool ReadOnLeft = false;
  if (Matches(Lhs)) {
    Literal = integerLiteralValue(Rhs->IgnoreParenImpCasts());
    ReadOnLeft = true;
  } else if (Matches(Rhs)) {
    Literal = integerLiteralValue(Lhs->IgnoreParenImpCasts());
  }
  if (!Literal)
    return false;
  if (!ReadOnLeft) {
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  switch (Op) {
  case clang::BO_GE: Window.Lo = std::max(Window.Lo, *Literal); return true;
  case clang::BO_GT: Window.Lo = std::max(Window.Lo, *Literal + 1); return true;
  case clang::BO_LE: Window.Hi = std::min(Window.Hi, *Literal); return true;
  case clang::BO_LT: Window.Hi = std::min(Window.Hi, *Literal - 1); return true;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Literal);
    Window.Hi = std::min(Window.Hi, *Literal);
    if (Window.Lo == Window.Hi)
      Window.Exact = std::vector<int64_t>{Window.Lo};
    return true;
  default:
    return false;
  }
}

void foldGuards(const std::vector<GuardFact> &EnclosingConditions,
                const std::function<bool(const clang::Expr *)> &Matches,
                SignedWindow &Window) {
  std::function<void(const clang::Expr *)> Fold =
      [&](const clang::Expr *E) {
        const clang::Expr *Stripped = E->IgnoreParenImpCasts();
        if (const auto *Bin =
                clang::dyn_cast<clang::BinaryOperator>(Stripped);
            Bin && Bin->getOpcode() == clang::BO_LAnd) {
          Fold(Bin->getLHS());
          Fold(Bin->getRHS());
          return;
        }
        if (const auto *Call =
                clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped);
            Call && Call->getOperator() == clang::OO_AmpAmp &&
            Call->getNumArgs() == 2) {
          Fold(Call->getArg(0));
          Fold(Call->getArg(1));
          return;
        }
        applyReadComparisonBound(E, Matches, Window);
      };
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth)
      Fold(Fact.Cond);
}

const clang::Expr *peelCallableWrappers(const clang::Expr *E) {
  if (!E)
    return nullptr;
  const clang::Expr *Cursor = peelReadWrappers(E);
  // A lambda handed to an algorithm by value picks up the temporary
  // binding and the one-argument copy construction that materializing it
  // introduces; peelReadWrappers passes neither. Bounded, since each step
  // strictly descends.
  for (int Steps = 0; Steps < 6; ++Steps) {
    if (const auto *Bound =
            clang::dyn_cast<clang::CXXBindTemporaryExpr>(Cursor)) {
      Cursor = peelReadWrappers(Bound->getSubExpr());
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor);
        Construct && Construct->getNumArgs() == 1) {
      Cursor = peelReadWrappers(Construct->getArg(0));
      continue;
    }
    break;
  }
  return Cursor;
}

llvm::StringRef algorithmCalleeName(const clang::CallExpr *Call) {
  if (!Call)
    return llvm::StringRef();

  // The ordinary spelling: `std::all_of(first, last, pred)` resolves to a
  // FunctionDecl whose own identifier is the algorithm's name.
  if (const clang::FunctionDecl *Callee = Call->getDirectCallee()) {
    llvm::StringRef Direct = simpleName(Callee);
    if (!Direct.empty())
      return Direct;
  }

  // The NIEBLOID spelling. [algorithms.requirements]/2 declares the
  // std::ranges algorithms as function objects, so `std::ranges::all_of(v,
  // pred)` calls `operator()` on the object — a CXXOperatorCallExpr whose
  // FIRST argument is the object being called, or (for a call written
  // through an explicit `.operator()`) a CXXMemberCallExpr on it. Either
  // way the object is named by a DeclRefExpr at the call site, and that
  // name is the algorithm's.
  // Only a call OF a function object counts — `operator()`. Any other
  // unnamed callee (a subscript, a comparison, a conversion) is not an
  // algorithm invocation at all, and reading the receiver's name for one
  // would answer a container's own name as though it were an algorithm's.
  const clang::Expr *Object = nullptr;
  if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call)) {
    if (Op->getOperator() == clang::OO_Call && Op->getNumArgs() >= 1)
      Object = Op->getArg(0);
  } else if (const auto *Member =
                 clang::dyn_cast<clang::CXXMemberCallExpr>(Call)) {
    const clang::CXXMethodDecl *Method = Member->getMethodDecl();
    if (Method && Method->getOverloadedOperator() == clang::OO_Call)
      Object = Member->getImplicitObjectArgument();
  }
  if (!Object)
    return llvm::StringRef();
  // The object's own TYPE names the algorithm. Measured in libc++ (the
  // reading LengthGuards.cpp already records for `std::ranges::find`): the
  // niebloid's type is a class `__fn` nested in an implementation
  // namespace spelled `__<algorithm>`, and the type's own name is that
  // `__<algorithm>` for the shapes seen so far. Both spellings are read —
  // the record's name, and, when that record is the nested `__fn`, its
  // enclosing namespace — so a library that nests one level differently
  // still answers.
  clang::QualType ObjectType = Object->getType().getNonReferenceType();
  if (const clang::CXXRecordDecl *Record = ObjectType->getAsCXXRecordDecl()) {
    llvm::StringRef TypeName = simpleName(Record);
    if (TypeName == "__fn") {
      // The algorithm's own implementation namespace encloses `__fn`.
      if (const auto *Enclosing =
              clang::dyn_cast_or_null<clang::NamespaceDecl>(
                  Record->getDeclContext()))
        TypeName = simpleName(Enclosing);
    }
    if (TypeName.consume_front("__") && !TypeName.empty())
      return TypeName;
  }
  // Failing the type, the object is named at the call site
  // (`std::ranges::all_of`), and that name is the algorithm's.
  if (const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(peelReadWrappers(Object)))
    return simpleName(Ref->getDecl());
  return llvm::StringRef();
}

/// How many arguments a call passes to the ALGORITHM — the niebloid's
/// own object argument is the callee, not a range or a predicate, so it
/// is not one of them.
unsigned algorithmArgCount(const clang::CallExpr *Call) {
  if (!Call)
    return 0;
  if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call))
    if (Op->getOperator() == clang::OO_Call && Op->getNumArgs() >= 1)
      return Op->getNumArgs() - 1;
  return Call->getNumArgs();
}

const clang::Expr *algorithmArg(const clang::CallExpr *Call, unsigned Index) {
  if (!Call)
    return nullptr;
  // A caller asking for "the last argument" of a call with none underflows
  // to a very large index; answering nullptr for it is the same as
  // answering nullptr past the end.
  if (Index > Call->getNumArgs())
    return nullptr;
  if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call))
    if (Op->getOperator() == clang::OO_Call && Op->getNumArgs() >= 1)
      return Index + 1 < Op->getNumArgs() ? Op->getArg(Index + 1) : nullptr;
  return Index < Call->getNumArgs() ? Call->getArg(Index) : nullptr;
}

bool isPermutingAlgorithm(llvm::StringRef Name) {
  return Name == "sort" || Name == "stable_sort" || Name == "partial_sort" ||
         Name == "reverse" || Name == "rotate" || Name == "shuffle" ||
         Name == "random_shuffle" || Name == "next_permutation" ||
         Name == "prev_permutation" || Name == "nth_element" ||
         Name == "make_heap" || Name == "sort_heap";
}

bool isReadOnlyAlgorithm(llvm::StringRef Name) {
  // The non-modifying sequence operations [alg.nonmodifying] this reader
  // meets, plus [accumulate]'s own fold. Every one of them computes a
  // value FROM the range; none assigns through it.
  return Name == "accumulate" || Name == "reduce" ||
         Name == "all_of" || Name == "any_of" || Name == "none_of" ||
         Name == "find" || Name == "find_if" || Name == "find_if_not" ||
         Name == "count" || Name == "count_if" ||
         // for_each is deliberately absent: [alg.foreach] applies its
         // function to `*i`, and a function taking a non-const reference
         // can assign through it, so it is not a read.
         Name == "min_element" || Name == "max_element" ||
         Name == "minmax_element" || Name == "equal" ||
         Name == "lexicographical_compare" || Name == "mismatch" ||
         Name == "is_sorted" || Name == "adjacent_find" ||
         Name == "search" || Name == "distance";
}

bool isConstSequenceReader(llvm::StringRef Name) {
  return Name == "size" || Name == "empty" || Name == "capacity" ||
         Name == "max_size" || Name == "begin" || Name == "end" ||
         Name == "cbegin" || Name == "cend" || Name == "rbegin" ||
         Name == "rend" || Name == "crbegin" || Name == "crend" ||
         Name == "front" || Name == "back" || Name == "at" ||
         Name == "data";
}

namespace {

/// Walks Body for writes to Container before UseLoc. Answers whether any
/// was found, and — through OnlyPermutations — whether every one of them
/// was an algorithm that merely reorders.
bool walkSequenceWrites(const clang::Stmt &Body,
                        const clang::VarDecl &Container,
                        clang::SourceLocation UseLoc,
                        const clang::SourceManager &SM,
                        bool *OnlyPermutations) {
  bool Mutated = false;
  bool AllPermuting = true;
  // Records one write. Permuting says whether THIS write only reorders;
  // the answer for the container is the AND over every write found.
  auto note = [&](bool Permuting) {
    Mutated = true;
    if (!Permuting)
      AllPermuting = false;
  };
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    // Every write still has to be seen even after one is found, since
    // the permutation answer is over ALL of them — so this no longer
    // stops at the first.
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    auto namesContainer = [&](const clang::Expr *E) {
      const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
      return Ref && Ref->getDecl() == &Container;
    };
    // `v[i] = x` and `v.at(i) = x` — the assignment's own left side names
    // a position of the container.
    if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
        Assign && Assign->isAssignmentOp()) {
      const clang::Expr *LHS = Assign->getLHS()->IgnoreParenImpCasts();
      if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(LHS);
          Sub && Sub->getOperator() == clang::OO_Subscript &&
          Sub->getNumArgs() == 2 && namesContainer(Sub->getArg(0)))
        note(/*Permuting=*/false);
      if (const auto *Sub = clang::dyn_cast<clang::ArraySubscriptExpr>(LHS);
          Sub && namesContainer(Sub->getBase()))
        note(/*Permuting=*/false);
      if (const auto *At = clang::dyn_cast<clang::CXXMemberCallExpr>(LHS);
          At && namesContainer(At->getImplicitObjectArgument()))
        note(/*Permuting=*/false);
    }
    // A RANGE INSERT reads its source and writes only its receiver.
    // [vector.modifiers] gives `a.insert(p, first, last)` the effect of
    // inserting COPIES of `[first, last)` before p, so the range it is
    // handed is read, never assigned through. Written as
    // `a.insert(a.end(), b.begin(), b.end())`, the source's own
    // `b.begin()`/`b.end()` are non-const iterator calls, and the
    // argument loop below noted them as writes of `b` — which made the
    // concatenation's own source unreadable by the very statement that
    // reads it, so `a[1]` after the append derived nothing.
    //
    // Only the RECEIVER is noted here, and then the walk descends past
    // the statement rather than falling through to the arms below.
    if (const auto *Insert = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = Insert->getMethodDecl();
      if (Method && Method->getIdentifier() &&
          Method->getName() == "insert" && Insert->getNumArgs() == 3) {
        if (namesContainer(Insert->getImplicitObjectArgument()))
          note(/*Permuting=*/false);
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
    }
    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      // A method with no simple identifier — operator[], a conversion —
      // is not one isConstSequenceReader names, so it counts as mutating
      // rather than reading getName() on a name that has none.
      if (Method && namesContainer(MemberCall->getImplicitObjectArgument()) &&
          (!Method->getIdentifier() ||
           !isConstSequenceReader(Method->getName())))
        note(/*Permuting=*/false);
    }
    // The container handed to a function by non-const reference —
    // `std::sort(v.begin(), v.end())`, `std::fill(...)`, `v.insert(...)`
    // reached through an iterator pair, or any call taking `v` itself.
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      // A bare `v[i]` READ is not a write of v. A class-typed container's
      // subscript is an `operator[]` CALL — a CXXOperatorCallExpr, which
      // IS-A CallExpr and is NOT a CXXMemberCallExpr, so neither the
      // member-call arm above nor either table below classifies it: it
      // reached the argument loop, where `v` sits at argument 0 against a
      // member `operator()`'s own ParamOffset of 1, failed the
      // by-const-reference test by underflow, and was noted as an
      // arbitrary non-permuting write.
      //
      // The effect was that the very read being derived disqualified the
      // container it reads: `std::ranges::sort(v); ... v[0]` reported a
      // non-permuting write and lost the permutation reading [alg.sort]
      // states, and `v[2] = x; ... v[2]` reported a write with no
      // statement of contents behind it.
      //
      // [sequence.reqmts] gives `operator[](n)` a reference to the n-th
      // element; obtaining that reference changes nothing. The WRITE
      // spelling is an assignment whose left side is that subscript, and
      // the assignment arms above already count exactly that — including
      // a class-typed element's `operator=` call. So a bare subscript is
      // skipped here, and only its own sub-expressions are walked.
      if (const auto *AsOperator =
              clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
          AsOperator && AsOperator->getOperator() == clang::OO_Subscript &&
          AsOperator->getNumArgs() == 2) {
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
      // A class-typed element's `v[i] = x` is an `operator=` CALL whose
      // first argument is the subscript — the BinaryOperator arm above
      // never sees it, so it is counted here.
      if (const auto *AsOperator =
              clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
          AsOperator && AsOperator->getOperator() == clang::OO_Equal &&
          AsOperator->getNumArgs() == 2) {
        if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(
                AsOperator->getArg(0)->IgnoreParenImpCasts());
            Sub && Sub->getOperator() == clang::OO_Subscript &&
            Sub->getNumArgs() == 2 && namesContainer(Sub->getArg(0)))
          note(/*Permuting=*/false);
      }
      // The algorithm's name for BOTH spellings. `std::ranges::sort(v)` is
      // a niebloid ([algorithms.requirements]/2), so its callee decl is an
      // unnamed `operator()` and neither table below recognized it: a
      // ranges sort read as an arbitrary write rather than a permutation,
      // and a ranges all_of/find read as a write of the range it only
      // reads.
      const llvm::StringRef Algorithm = algorithmCalleeName(Call);
      // Whether THIS call only reorders its range. `std::ranges::sort(v)`
      // and `std::sort(v.begin(), v.end())` are the same statement about
      // the container, so the callee's own name answers for both the
      // container-argument and the iterator-argument spellings below.
      const bool Permuting = isPermutingAlgorithm(Algorithm);
      // An algorithm that only READS its range leaves the container
      // exactly as it was, so neither the container nor an iterator into
      // it counts as a write here. Without this, `v.begin()` handed to
      // `std::accumulate` read as a write — begin() on a non-const
      // container returns a mutable iterator — and the construction that
      // states the elements became unreadable.
      if (isReadOnlyAlgorithm(Algorithm)) {
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
      // `transform` READS its input range and WRITES only through its
      // output iterator ([alg.transform]: it assigns through the range
      // beginning at `result`, and takes its input range by input
      // iterators). A ranges spelling passes that input range by
      // FORWARDING reference, which is neither const nor a plain value,
      // so the by-const-reference test below reads it as a write. The
      // effect is that a source container was reported mutated by the
      // very transform that only read it, and its own element set then
      // went unstated. Only the output iterator's own receiver is noted.
      if (Algorithm == "transform") {
        bool WritesThisContainer = false;
        for (unsigned I = 0, N = algorithmArgCount(Call); I < N; ++I) {
          const clang::Expr *Arg = algorithmArg(Call, I);
          if (!Arg)
            continue;
          const auto *Iter =
              clang::dyn_cast<clang::CXXMemberCallExpr>(peelReadWrappers(Arg));
          if (!Iter)
            continue;
          const clang::CXXMethodDecl *Method = Iter->getMethodDecl();
          if (!Method || simpleName(Method) != "begin" || Method->isConst())
            continue;
          if (namesContainer(Iter->getImplicitObjectArgument()))
            WritesThisContainer = true;
        }
        if (WritesThisContainer)
          note(/*Permuting=*/false);
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
      // The SET OPERATIONS read their two input ranges and write only
      // through the output iterator, exactly as transform does:
      // [set.union], [set.intersection] and [set.difference] each state
      // the effect as "Copies the first N elements of the sorted <result>
      // to the range [result, result + N)", and take the inputs by input
      // iterators. Their input containers' own `begin()`/`end()` calls
      // are non-const on a non-const container, so the argument loop
      // below noted BOTH inputs as written — which made the very
      // constructions that state their members unreadable by the
      // statement that reads them.
      //
      // Only the container the OUTPUT ITERATOR writes into is noted.
      if (Algorithm == "set_union" || Algorithm == "set_intersection" ||
          Algorithm == "set_difference" ||
          Algorithm == "set_symmetric_difference") {
        bool WritesThisContainer = false;
        for (unsigned I = 0, N = algorithmArgCount(Call); I < N; ++I) {
          const clang::Expr *Arg = algorithmArg(Call, I);
          if (!Arg)
            continue;
          const clang::Expr *Bare = peelReadWrappers(Arg);
          // `std::inserter(out, ...)` / `std::back_inserter(out)` — the
          // adaptor names its container as argument 0.
          if (const auto *Adaptor = clang::dyn_cast<clang::CallExpr>(Bare)) {
            const clang::FunctionDecl *Maker = Adaptor->getDirectCallee();
            if (Maker && Maker->getIdentifier() &&
                Adaptor->getNumArgs() >= 1) {
              llvm::StringRef Name = Maker->getName();
              if ((Name == "inserter" || Name == "back_inserter" ||
                   Name == "front_inserter") &&
                  namesContainer(Adaptor->getArg(0)->IgnoreParenImpCasts()))
                WritesThisContainer = true;
            }
          }
          // The output written as a bare `out.begin()`.
          if (const auto *Iter = clang::dyn_cast<clang::CXXMemberCallExpr>(Bare)) {
            const clang::CXXMethodDecl *Method = Iter->getMethodDecl();
            if (Method && Method->getIdentifier() &&
                Method->getName() == "begin" && !Method->isConst() &&
                I >= 4 && namesContainer(Iter->getImplicitObjectArgument()))
              WritesThisContainer = true;
          }
        }
        if (WritesThisContainer)
          note(/*Permuting=*/false);
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
      // A member `operator()` — which is what the niebloid spelling calls
      // — has the OBJECT at argument 0 and its own first parameter at
      // argument 1, so the argument index and the parameter index differ
      // by one. Reading the wrong parameter's type is how a range passed
      // by forwarding reference could be tested against the WRONG
      // parameter's constness.
      const unsigned ParamOffset =
          clang::isa<clang::CXXOperatorCallExpr>(Call) &&
                  clang::isa_and_nonnull<clang::CXXMethodDecl>(Callee)
              ? 1u
              : 0u;
      for (const clang::Expr *Arg : Call->arguments()) {
        const clang::Expr *Bare = Arg->IgnoreParenImpCasts();
        if (namesContainer(Bare)) {
          bool ByConstRef = false;
          if (Callee) {
            unsigned Index = 0;
            for (const clang::Expr *Other : Call->arguments()) {
              if (Other == Arg)
                break;
              ++Index;
            }
            if (Index >= ParamOffset &&
                Index - ParamOffset < Callee->getNumParams()) {
              clang::QualType P =
                  Callee->getParamDecl(Index - ParamOffset)->getType();
              ByConstRef = P->isReferenceType() &&
                           P->getPointeeType().isConstQualified();
            }
          }
          if (!ByConstRef)
            note(Permuting);
        }
        // A non-const iterator into the container, which every mutating
        // algorithm takes: `std::sort(v.begin(), v.end())`.
        if (const auto *Iter = clang::dyn_cast<clang::CXXMemberCallExpr>(Bare)) {
          const clang::CXXMethodDecl *Method = Iter->getMethodDecl();
          if (Method && Method->getIdentifier() &&
              namesContainer(Iter->getImplicitObjectArgument())) {
            llvm::StringRef Name = Method->getName();
            if ((Name == "begin" || Name == "end" || Name == "rbegin" ||
                 Name == "rend") &&
                !Method->isConst())
              note(Permuting);
          }
        }
      }
      // `std::ranges::sort(v)` and the other range algorithms take the
      // container itself; the argument loop above already caught a
      // by-value/by-non-const-reference pass of it.
    }
    if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(S);
        Unary && Unary->getOpcode() == clang::UO_AddrOf &&
        namesContainer(Unary->getSubExpr()))
      note(/*Permuting=*/false);
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (OnlyPermutations)
    *OnlyPermutations = Mutated && AllPermuting;
  return Mutated;
}

} // namespace

bool sequenceWrittenBefore(const clang::Stmt &Body,
                           const clang::VarDecl &Container,
                           clang::SourceLocation UseLoc,
                           const clang::SourceManager &SM) {
  return walkSequenceWrites(Body, Container, UseLoc, SM, nullptr);
}

bool sequenceOnlyPermutedBefore(const clang::Stmt &Body,
                                const clang::VarDecl &Container,
                                clang::SourceLocation UseLoc,
                                const clang::SourceManager &SM) {
  bool OnlyPermutations = false;
  walkSequenceWrites(Body, Container, UseLoc, SM, &OnlyPermutations);
  return OnlyPermutations;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
