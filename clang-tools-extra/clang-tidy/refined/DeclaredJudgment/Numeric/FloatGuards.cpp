#include "DeclaredJudgment/Numeric/FloatGuards.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclNames.h"
#include "FloatPremise.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/OperationKinds.h"
#include "clang/AST/Stmt.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cmath>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// The variable a plain DeclRefExpr names, once parens and implicit
/// casts are peeled, or nullptr — the same read FloatPremise.cpp's own
/// floatParam performs, restated here because that one lives in an
/// anonymous namespace and this unit needs it against a caller-supplied
/// variable rather than against a type test. Reads a LOCAL as readily as
/// a parameter: a guard states the same thing about either
/// (`if (parsed >= 0 && parsed <= 1)`), and every use below is an
/// identity comparison against the caller's own declaration.
const clang::VarDecl *namedParam(const clang::Expr *E) {
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
}

/// E's own value as a finite double, or nothing — a FloatingLiteral, an
/// IntegerLiteral (the corpus spells `x >= 0 && x <= 1` with bare
/// integer tokens), or either wrapped in a unary sign operator (`-1.5`
/// parses as UnaryOperator(Minus) over a positive literal). Declines a
/// literal that is not finite, so no endpoint this unit writes is ever
/// NaN or an infinity that did not come from the unbounded seed.
std::optional<double> literalDouble(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(E)) {
    if (UO->getOpcode() == clang::UO_Minus) {
      std::optional<double> Inner = literalDouble(UO->getSubExpr());
      return Inner ? std::optional<double>(-*Inner) : std::nullopt;
    }
    if (UO->getOpcode() == clang::UO_Plus)
      return literalDouble(UO->getSubExpr());
  }
  if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E))
    return IL->getValue().roundToDouble(IL->getType()->isSignedIntegerType());
  const auto *FL = clang::dyn_cast<clang::FloatingLiteral>(E);
  if (!FL)
    return std::nullopt;
  llvm::APFloat Value = FL->getValue();
  if (!Value.isFinite())
    return std::nullopt;
  bool LosesInfo = false;
  Value.convert(llvm::APFloat::IEEEdouble(),
                llvm::APFloat::rmNearestTiesToEven, &LosesInfo);
  return Value.convertToDouble();
}

/// True when E names Param anywhere in its own expression tree — what
/// tells a leaf that constrains this parameter apart from one that
/// constrains something else entirely. A leaf naming no part of Param is
/// not a decline: it simply proves nothing here.
bool mentionsParam(const clang::Expr *E, const clang::VarDecl &Param) {
  if (!E)
    return false;
  if (const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts()))
    if (Ref->getDecl() == &Param)
      return true;
  for (const clang::Stmt *Child : E->children())
    if (const auto *ChildExpr = clang::dyn_cast_or_null<clang::Expr>(Child))
      if (mentionsParam(ChildExpr, Param))
        return true;
  return false;
}

/// Drops every member of Facts.Exact that the interval no longer admits,
/// then pulls the interval in to the surviving members' own hull — the
/// float twin of WindowNarrowing's filterExactToWindow, plus the hull
/// tightening an exact list always earns (a membership guard's own
/// {0.5, 1.5} is already a tighter interval than whatever seed stood
/// before it). A member sitting exactly on a STRICT endpoint is out.
void reconcileExact(FloatFacts &Facts) {
  if (!Facts.Exact)
    return;
  std::vector<double> Kept;
  for (double Member : *Facts.Exact) {
    if (Member < Facts.Lo || (Facts.LoStrict && Member == Facts.Lo))
      continue;
    if (Member > Facts.Hi || (Facts.HiStrict && Member == Facts.Hi))
      continue;
    if (Facts.ExcludesZero && Member == 0.0)
      continue;
    Kept.push_back(Member);
  }
  Facts.Exact = Kept;
  if (Kept.empty())
    return;
  Facts.Lo = *std::min_element(Kept.begin(), Kept.end());
  Facts.Hi = *std::max_element(Kept.begin(), Kept.end());
  Facts.LoStrict = false;
  Facts.HiStrict = false;
  // Every member of an exact list is a real, finite double the guard
  // named — nothing in the list is NaN, and ±0 membership is decided by
  // the list itself now rather than by the ExcludesZero bit.
  Facts.AdmitsNaN = false;
  Facts.ExcludesZero = false;
}

void raiseLowerBound(FloatFacts &Facts, double Bound, bool Strict) {
  if (Bound > Facts.Lo) {
    Facts.Lo = Bound;
    Facts.LoStrict = Strict;
  } else if (Bound == Facts.Lo && Strict) {
    Facts.LoStrict = true;
  }
}

void lowerUpperBound(FloatFacts &Facts, double Bound, bool Strict) {
  if (Bound < Facts.Hi) {
    Facts.Hi = Bound;
    Facts.HiStrict = Strict;
  } else if (Bound == Facts.Hi && Strict) {
    Facts.HiStrict = true;
  }
}

/// The literal members of a local const array's own brace initializer,
/// read as doubles — `const auto allowed = std::array{0.5, 1.5}` reads
/// back {0.5, 1.5}. The float twin of WindowNarrowing/Membership.cpp's
/// localArrayLiteralMembers, peeling the same construction wrappers a
/// std::array/std::vector initializer parses through. std::nullopt the
/// moment any element is not a finite literal — all or nothing, never a
/// partial member list.
std::optional<std::vector<double>> arrayLiteralDoubles(const clang::Expr *E) {
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->hasInit())
    return std::nullopt;
  // Both collection spellings the corpus uses reach their own member
  // list here: `const std::array allowed{0.5, 1.5}` (direct aggregate
  // init, the InitListExpr straight off getInit) and
  // `const auto allowed = std::array{0.5, 1.5}` (CTAD copy-init, whose
  // prvalue arrives wrapped in a functional cast / bind-temporary /
  // materialize / construct chain). This peel stops AT the first
  // InitListExpr rather than through it — Diagnose.h's own
  // peelConvertingConstruction reads a single-element list as that
  // element, which is right for a scalar construction site and wrong
  // for a one-member collection, so the chain is restated here with
  // the list left standing.
  const clang::Expr *Init = Var->getInit();
  for (;;) {
    Init = Init->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Init)) {
      Init = Cleanups->getSubExpr();
    } else if (const auto *Bind =
                   clang::dyn_cast<clang::CXXBindTemporaryExpr>(Init)) {
      Init = Bind->getSubExpr();
    } else if (const auto *FnCast =
                   clang::dyn_cast<clang::CXXFunctionalCastExpr>(Init)) {
      Init = FnCast->getSubExpr();
    } else if (const auto *StdList =
                   clang::dyn_cast<clang::CXXStdInitializerListExpr>(Init)) {
      Init = StdList->getSubExpr();
    } else if (const auto *Materialize =
                   clang::dyn_cast<clang::MaterializeTemporaryExpr>(Init)) {
      Init = Materialize->getSubExpr();
    } else if (const auto *Construct =
                   clang::dyn_cast<clang::CXXConstructExpr>(Init);
               Construct && Construct->getNumArgs() == 1) {
      Init = Construct->getArg(0);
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
    return std::nullopt;
  std::vector<double> Members;
  for (const clang::Expr *Element : List->inits()) {
    std::optional<double> Value = literalDouble(Element);
    if (!Value)
      return std::nullopt;
    Members.push_back(*Value);
  }
  std::sort(Members.begin(), Members.end());
  Members.erase(std::unique(Members.begin(), Members.end()), Members.end());
  return Members;
}

/// The array a `find(collection, Param) != collection.end()` leaf proves
/// Param is a member of, read as its own literal member list — the float
/// twin of WindowNarrowing/Membership.cpp's applyMembershipGuard's
/// recognition half. Returns std::nullopt when Cond is not that shape.
/// Recognized on a `!=` (plain or through the iterator's own
/// operator!=) whose one side is a call whose callee's qualified name
/// contains "find" carrying the collection and Param among its
/// arguments, and whose other side is `.end()` on the SAME collection.
std::optional<std::vector<double>>
membershipMembers(const clang::Expr *Cond, const clang::VarDecl &Param) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  const clang::Expr *LHS = nullptr;
  const clang::Expr *RHS = nullptr;
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
      Bin && Bin->getOpcode() == clang::BO_NE) {
    LHS = Bin->getLHS()->IgnoreParenImpCasts();
    RHS = Bin->getRHS()->IgnoreParenImpCasts();
  } else if (const auto *Op =
                 clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped)) {
    if (Op->getOperator() != clang::OO_ExclaimEqual || Op->getNumArgs() != 2)
      return std::nullopt;
    LHS = Op->getArg(0)->IgnoreParenImpCasts();
    RHS = Op->getArg(1)->IgnoreParenImpCasts();
  } else {
    return std::nullopt;
  }

  const auto *Find = clang::dyn_cast<clang::CallExpr>(LHS);
  const clang::Expr *End = RHS;
  if (!Find || clang::isa<clang::CXXMemberCallExpr>(Find)) {
    Find = clang::dyn_cast<clang::CallExpr>(RHS);
    End = LHS;
    if (!Find || clang::isa<clang::CXXMemberCallExpr>(Find))
      return std::nullopt;
  }
  const clang::FunctionDecl *Callee = Find->getDirectCallee();
  if (!Callee ||
      Callee->getQualifiedNameAsString().find("find") == std::string::npos)
    return std::nullopt;

  const clang::VarDecl *Collection = nullptr;
  bool ParamPresent = false;
  std::optional<std::vector<double>> Members;
  for (const clang::Expr *Arg : Find->arguments()) {
    const clang::Expr *ArgExpr = Arg->IgnoreParenImpCasts();
    if (namedParam(ArgExpr) == &Param) {
      ParamPresent = true;
      continue;
    }
    if (std::optional<std::vector<double>> Read = arrayLiteralDoubles(ArgExpr)) {
      Members = std::move(Read);
      Collection = clang::cast<clang::VarDecl>(
          clang::cast<clang::DeclRefExpr>(ArgExpr)->getDecl());
    }
  }
  if (!ParamPresent || !Members || Members->empty() || !Collection)
    return std::nullopt;

  const auto *EndCall = clang::dyn_cast<clang::CXXMemberCallExpr>(End);
  if (!EndCall)
    return std::nullopt;
  if (simpleName(EndCall->getDirectCallee()) != "end")
    return std::nullopt;
  const auto *EndRef = clang::dyn_cast<clang::DeclRefExpr>(
      EndCall->getImplicitObjectArgument()->IgnoreParenImpCasts());
  if (!EndRef || EndRef->getDecl() != Collection)
    return std::nullopt;
  return Members;
}

/// The <cmath> sort predicate a call names over Param, or an empty
/// StringRef — `std::isfinite(x)`, `std::isnan(x)`, `std::signbit(x)`.
/// The argument must be Param itself: a predicate over some derived
/// expression states nothing this fold can carry.
llvm::StringRef sortPredicateName(const clang::Expr *Cond,
                                  const clang::VarDecl &Param) {
  const auto *Call =
      clang::dyn_cast<clang::CallExpr>(Cond->IgnoreParenImpCasts());
  if (!Call || Call->getNumArgs() != 1)
    return llvm::StringRef();
  if (namedParam(Call->getArg(0)) != &Param)
    return llvm::StringRef();
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || clang::isa<clang::CXXMethodDecl>(Callee))
    return llvm::StringRef();
  llvm::StringRef Name = simpleName(Callee);
  if (Name == "isfinite" || Name == "isnan" || Name == "isinf" ||
      Name == "signbit")
    return Name;
  return llvm::StringRef();
}

/// True when Cond is the near-equality leaf `std::abs(A - B) <op> tol`
/// (or `fabs`) whose subtraction names Param on one side — A2.xfer.near's
/// own shape. What it proves about PARAM ALONE is exactly one thing:
/// Param is not NaN, because `std::abs(a - b)` is NaN whenever a is
/// ([c.math]: NaN propagates through subtraction and through abs), and
/// every ordering comparison against NaN reads false ([expr.rel]). It
/// proves NO bound on Param's own magnitude: the leaf ties a to b, and b
/// is itself the whole sort, so `|a − b| < tol` admits every double for a
/// so long as b tracks it. Reading this leaf as a NaN exclusion and
/// nothing more is what lets the composition continue instead of
/// declining, and the resulting refusal names the set the guard actually
/// left standing.
bool isNearEqualityLeaf(const clang::Expr *Cond,
                        const clang::VarDecl &Param) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  if (Op != clang::BO_LT && Op != clang::BO_LE && Op != clang::BO_GT &&
      Op != clang::BO_GE)
    return false;
  for (const clang::Expr *Side : {Bin->getLHS(), Bin->getRHS()}) {
    const auto *Call =
        clang::dyn_cast<clang::CallExpr>(Side->IgnoreParenImpCasts());
    if (!Call || Call->getNumArgs() != 1)
      continue;
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!Callee || clang::isa<clang::CXXMethodDecl>(Callee))
      continue;
    llvm::StringRef Name = simpleName(Callee);
    if (Name != "abs" && Name != "fabs")
      continue;
    const auto *Diff = clang::dyn_cast<clang::BinaryOperator>(
        Call->getArg(0)->IgnoreParenImpCasts());
    if (!Diff || Diff->getOpcode() != clang::BO_Sub)
      continue;
    if (namedParam(Diff->getLHS()) == &Param ||
        namedParam(Diff->getRHS()) == &Param)
      return true;
  }
  return false;
}

/// Folds one guard leaf into Facts on the side Truth names. Returns
/// false when the leaf mentions Param in a shape this unit does not
/// read — the caller then declines the whole composition rather than
/// carrying a set the unread leaf may have already narrowed away.
bool foldLeaf(const clang::Expr *Cond, const clang::VarDecl &Param,
              bool Truth, FloatFacts &Facts);

/// A `&&` chain under TRUTH proves every conjunct; under FALSITY it
/// proves nothing (either conjunct alone could have failed). An `||`
/// chain is the mirror: under falsity De Morgan proves every disjunct
/// false; under truth it proves nothing. Both no-claim cases are a
/// DECLINE rather than a silent no-op, because the leaves inside still
/// name Param and this unit would otherwise report a set the guard
/// never proved.
bool foldJoin(const clang::BinaryOperator *Bin, const clang::VarDecl &Param,
              bool Truth, FloatFacts &Facts) {
  bool IsAnd = Bin->getOpcode() == clang::BO_LAnd;
  if (IsAnd == Truth)
    return foldLeaf(Bin->getLHS(), Param, Truth, Facts) &&
           foldLeaf(Bin->getRHS(), Param, Truth, Facts);
  return false;
}

/// One comparison leaf `Param <op> literal` (or the mirrored spelling)
/// folded on the side Truth names.
///
/// TRUE ordering (`<`, `<=`, `>`, `>=`): the bound holds AND NaN is
/// excluded, since IEEE 754 makes every ordering comparison false on
/// NaN — the comparison having read true is itself the proof.
///
/// FALSE ordering: the complementary bound holds for every NON-NaN
/// value, and NaN reaches here too (it made the comparison false). So
/// the bound narrows and AdmitsNaN is left ALONE — A2.guard.exit's
/// whole claim.
///
/// TRUE equality (`==`): an exact member, NaN excluded. `Param == Param`
/// is the self-equality shape: no bound at all, NaN excluded and nothing
/// else.
///
/// TRUE inequality (`!=`): one member subtracted from an exact list; a
/// bound only where the excluded value sits exactly on an endpoint, and
/// then only by making that endpoint strict (over the reals there is no
/// adjacent value to step to). NaN survives it ([expr.eq]: NaN != k is
/// true).
///
/// FALSE `==` is TRUE `!=` and FALSE `!=` is TRUE `==`, with one
/// difference this fold keeps: a FALSE `==` leaves NaN in place (NaN
/// took the false branch), while a TRUE `!=` does too, so the two agree.
/// A FALSE `!=` is a TRUE `==` and excludes NaN the same way.
bool foldComparison(const clang::BinaryOperator *Bin,
                    const clang::VarDecl &Param, bool Truth,
                    FloatFacts &Facts) {
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();

  // Self-equality: `x == x` true proves x is not NaN and nothing else;
  // `x != x` true proves x IS NaN, a set this fold has no member for, so
  // it declines.
  if ((Op == clang::BO_EQ || Op == clang::BO_NE) &&
      namedParam(LHS) == &Param && namedParam(RHS) == &Param) {
    bool ReadsAsEquality = (Op == clang::BO_EQ) == Truth;
    if (!ReadsAsEquality)
      return false;
    Facts.AdmitsNaN = false;
    return true;
  }

  std::optional<double> Bound;
  if (namedParam(LHS) == &Param) {
    Bound = literalDouble(RHS);
  } else if (namedParam(RHS) == &Param) {
    Bound = literalDouble(LHS);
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
  case clang::BO_GE:
  case clang::BO_LT:
  case clang::BO_LE: {
    bool Strict = Op == clang::BO_GT || Op == clang::BO_LT;
    bool LowerSide = Op == clang::BO_GT || Op == clang::BO_GE;
    if (Truth) {
      if (LowerSide)
        raiseLowerBound(Facts, *Bound, Strict);
      else
        lowerUpperBound(Facts, *Bound, Strict);
      // A true ordering comparison is itself the NaN proof (fp.1).
      Facts.AdmitsNaN = false;
    } else {
      // The complement: `x < k` false gives x >= k for every non-NaN
      // value; NaN also reaches here, so AdmitsNaN is untouched.
      if (LowerSide)
        lowerUpperBound(Facts, *Bound, /*Strict=*/!Strict);
      else
        raiseLowerBound(Facts, *Bound, /*Strict=*/!Strict);
    }
    reconcileExact(Facts);
    return true;
  }
  case clang::BO_EQ:
  case clang::BO_NE: {
    bool ReadsAsEquality = (Op == clang::BO_EQ) == Truth;
    if (ReadsAsEquality) {
      Facts.AdmitsNaN = false;
      if (Facts.Exact) {
        std::vector<double> Met;
        for (double Member : *Facts.Exact)
          if (Member == *Bound)
            Met.push_back(Member);
        Facts.Exact = Met;
      } else {
        Facts.Exact = std::vector<double>{*Bound};
      }
      reconcileExact(Facts);
      return true;
    }
    // The value is not *Bound. NaN passes this and stays a member.
    if (Facts.Exact) {
      std::vector<double> Kept;
      for (double Member : *Facts.Exact)
        if (Member != *Bound)
          Kept.push_back(Member);
      Facts.Exact = Kept;
      reconcileExact(Facts);
      return true;
    }
    // No exact list: an excluded point narrows an interval only at its
    // own edge, and there only by making that edge strict.
    if (*Bound == Facts.Lo)
      Facts.LoStrict = true;
    else if (*Bound == Facts.Hi)
      Facts.HiStrict = true;
    return true;
  }
  default:
    return false;
  }
}

bool foldLeaf(const clang::Expr *Cond, const clang::VarDecl &Param,
              bool Truth, FloatFacts &Facts) {
  if (!Cond)
    return true;
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();

  // A leaf that never names the parameter constrains something else.
  if (!mentionsParam(Stripped, Param))
    return true;

  if (const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
      Not && Not->getOpcode() == clang::UO_LNot)
    return foldLeaf(Not->getSubExpr(), Param, !Truth, Facts);

  if (std::optional<std::vector<double>> Members =
          membershipMembers(Stripped, Param)) {
    if (!Truth)
      // "not a member" subtracts a set from the whole domain — no
      // interval and no member list states that.
      return false;
    if (Facts.Exact) {
      std::vector<double> Met;
      std::set_intersection(Facts.Exact->begin(), Facts.Exact->end(),
                            Members->begin(), Members->end(),
                            std::back_inserter(Met));
      Facts.Exact = Met;
    } else {
      Facts.Exact = *Members;
    }
    reconcileExact(Facts);
    return true;
  }

  if (llvm::StringRef Predicate = sortPredicateName(Stripped, Param);
      !Predicate.empty()) {
    if (Predicate == "isnan") {
      // `isnan(x)` FALSE excludes NaN; TRUE says the value IS NaN, a set
      // this fold has no member for.
      if (Truth)
        return false;
      Facts.AdmitsNaN = false;
      return true;
    }
    if (Predicate == "isfinite") {
      // TRUE excludes NaN and both infinities. FALSE says the value is
      // one of NaN/±∞ — a set with no interval.
      if (!Truth)
        return false;
      Facts.AdmitsNaN = false;
      raiseLowerBound(Facts, -std::numeric_limits<double>::max(),
                      /*Strict=*/false);
      lowerUpperBound(Facts, std::numeric_limits<double>::max(),
                      /*Strict=*/false);
      reconcileExact(Facts);
      return true;
    }
    if (Predicate == "isinf")
      // Either side names an infinity fact this fold has no member for
      // (TRUE is exactly {±∞}; FALSE leaves NaN and every finite value).
      return false;
    // signbit: TRUE says the sign bit is set — negatives, −0, and
    // possibly a negative NaN; FALSE says it is clear — [0, ∞] and
    // possibly a positive NaN. Neither side says anything about NaN,
    // because the sign bit is set independently of the payload
    // ([c.math.fpclass]: signbit reports the sign bit, not the value).
    if (Truth) {
      lowerUpperBound(Facts, 0.0, /*Strict=*/false);
      reconcileExact(Facts);
      return true;
    }
    raiseLowerBound(Facts, 0.0, /*Strict=*/false);
    reconcileExact(Facts);
    return true;
  }

  // The near-equality leaf: a TRUE `std::abs(a − b) < tol` proves a is
  // not NaN and bounds nothing (see isNearEqualityLeaf). A FALSE one
  // proves nothing at all — NaN takes the fall-through, and so does
  // every value whose distance to b is large, which is again every
  // double. Both sides are a real reading, so neither declines.
  if (isNearEqualityLeaf(Stripped, Param)) {
    if (Truth)
      Facts.AdmitsNaN = false;
    return true;
  }

  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
    if (Bin->getOpcode() == clang::BO_LAnd || Bin->getOpcode() == clang::BO_LOr)
      return foldJoin(Bin, Param, Truth, Facts);
    return foldComparison(Bin, Param, Truth, Facts);
  }

  // The bare parameter as its own condition ([conv.bool]: every nonzero
  // value converts to true, NaN included — NaN is truthy in C++, unlike
  // JavaScript's ToBoolean). TRUE subtracts ±0 and nothing else; FALSE
  // pins the value to ±0 exactly.
  if (namedParam(Stripped) == &Param) {
    if (Truth) {
      Facts.ExcludesZero = true;
      reconcileExact(Facts);
      return true;
    }
    Facts.AdmitsNaN = false;
    Facts.Exact = std::vector<double>{0.0};
    reconcileExact(Facts);
    return true;
  }

  return false;
}

} // namespace

std::optional<FloatFacts>
floatGuardFacts(const clang::VarDecl &Param,
                const std::vector<GuardFact> &EnclosingConditions) {
  FloatFacts Facts;
  for (const GuardFact &Fact : EnclosingConditions)
    if (!foldLeaf(Fact.Cond, Param, Fact.Truth, Facts))
      return std::nullopt;
  return Facts;
}

std::string floatFactsSpelling(const FloatFacts &Facts,
                               const std::string &SortName) {
  if (Facts.Exact) {
    std::string Spelling = "{";
    for (std::size_t I = 0; I < Facts.Exact->size(); ++I) {
      if (I != 0)
        Spelling += ", ";
      Spelling += floatEndpointSpelling((*Facts.Exact)[I]);
    }
    return Spelling + "}";
  }

  bool Unbounded = std::isinf(Facts.Lo) && std::isinf(Facts.Hi);
  if (Unbounded) {
    if (Facts.AdmitsNaN && Facts.ExcludesZero)
      return "(ℝ ∪ {NaN, ±∞}) ∖ {0, −0}";
    if (!Facts.AdmitsNaN && Facts.ExcludesZero)
      return "(ℝ ∪ {±∞}) ∖ {0, −0}";
    if (!Facts.AdmitsNaN)
      return "ℝ ∪ {±∞}";
    return SortName;
  }

  std::string Spelling = Facts.LoStrict || std::isinf(Facts.Lo) ? "(" : "[";
  Spelling += std::isinf(Facts.Lo) ? "-inf" : floatEndpointSpelling(Facts.Lo);
  Spelling += ", ";
  Spelling += std::isinf(Facts.Hi) ? "inf" : floatEndpointSpelling(Facts.Hi);
  Spelling += Facts.HiStrict || std::isinf(Facts.Hi) ? ")" : "]";
  if (Facts.ExcludesZero)
    Spelling += " ∖ {0, −0}";
  return Spelling;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
