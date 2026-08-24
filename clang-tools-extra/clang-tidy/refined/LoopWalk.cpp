//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "LoopWalk.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

// ── the canonical counted-for head: T i = <int-literal>; i <op> n; ++i ──

/// One canonical counted-loop head: the loop variable's own Decl, its
/// start value (an int literal, mirroring StatementWalk.cpp's own
/// integerLiteralValue-gated seed reading), the comparison opcode
/// against the bound, and the bound expression itself.
struct CountedHead {
  const clang::VarDecl *Counter;
  int64_t Start;
  clang::BinaryOperatorKind CondOp;
  const clang::Expr *Bound;
};

/// True for `++i` or `i++` on Counter — the one step shape this unit
/// reads; a compound `i += 2` or a decrementing step is NOT this
/// shape, and a loop with either falls to loop.3's naming.
bool isUnitIncrement(const clang::Stmt *Inc, const clang::VarDecl *Counter) {
  const auto *UO = clang::dyn_cast_or_null<clang::UnaryOperator>(Inc);
  if (!UO || (UO->getOpcode() != clang::UO_PreInc &&
              UO->getOpcode() != clang::UO_PostInc))
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      UO->getSubExpr()->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == Counter;
}

/// Reads For's head as a CountedHead, or declines. The init must be a
/// single-declarator `T i = <int literal>;`; the condition `i <op>
/// <bound>` (either spelling, `i < n` or `n > i`) against the SAME
/// counter; the increment exactly `++i`/`i++`.
std::optional<CountedHead> countedHeadOf(const clang::ForStmt *For) {
  const auto *InitDecl = clang::dyn_cast_or_null<clang::DeclStmt>(For->getInit());
  if (!InitDecl || !InitDecl->isSingleDecl())
    return std::nullopt;
  const auto *Counter = clang::dyn_cast<clang::VarDecl>(InitDecl->getSingleDecl());
  if (!Counter || !Counter->hasInit())
    return std::nullopt;
  std::optional<int64_t> Start =
      integerLiteralValue(Counter->getInit()->IgnoreParenImpCasts());
  if (!Start)
    return std::nullopt;
  if (!signedIntegerWindow(Counter->getASTContext(), Counter->getType()))
    return std::nullopt;
  if (!For->getCond())
    return std::nullopt;

  const auto *CondBin = clang::dyn_cast_or_null<clang::BinaryOperator>(
      For->getCond()->IgnoreParenImpCasts());
  if (!CondBin)
    return std::nullopt;
  const clang::Expr *LHS = CondBin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = CondBin->getRHS()->IgnoreParenImpCasts();
  auto isCounterRef = [&](const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
    return Ref && Ref->getDecl() == Counter;
  };
  clang::BinaryOperatorKind Op = CondBin->getOpcode();
  const clang::Expr *Bound = nullptr;
  if (isCounterRef(LHS)) {
    Bound = RHS;
  } else if (isCounterRef(RHS)) {
    Bound = LHS;
    // mirrored spelling: `n > i` states the same bound as `i < n`
    switch (Op) {
    case clang::BO_LT:
      Op = clang::BO_GT;
      break;
    case clang::BO_LE:
      Op = clang::BO_GE;
      break;
    case clang::BO_GT:
      Op = clang::BO_LT;
      break;
    case clang::BO_GE:
      Op = clang::BO_LE;
      break;
    default:
      break;
    }
  } else {
    return std::nullopt;
  }
  if (Op != clang::BO_LT && Op != clang::BO_LE)
    return std::nullopt;
  if (!isUnitIncrement(For->getInc(), Counter))
    return std::nullopt;
  return CountedHead{Counter, *Start, Op, Bound};
}

// ── loop.2: the guard's own window inside the body ──

/// True when Then unconditionally leaves the function — the SAME
/// early-return shape GuardedDivide.cpp's thenAlwaysReturns reads,
/// duplicated here rather than exposed from that unit (this unit does
/// not otherwise depend on GuardedDivide.{h,cpp}, and the shape is
/// three lines).
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return Compound->size() == 1 &&
           clang::isa<clang::ReturnStmt>(*Compound->body_begin());
  }
  return false;
}

/// One early-return guard's own contribution to Param's fall-through
/// domain: a LOWER BOUND (`<`/`<=` failing), or the fact that exactly
/// ZERO is excluded (`==` against the literal 0 failing — the SAME
/// isEqualsZeroGuard shape GuardedDivide.cpp already reads for its own
/// division-safety premise). Never both from one guard.
struct GuardContribution {
  std::optional<int64_t> LowerBound;
  bool ExcludesZero = false;
};

/// One early-return guard `if (Param <op> literal) { return ...; }`,
/// read as what its FALSE side (the fall-through) proves — the
/// negation of the guard's own condition, read directly rather than
/// through WindowNarrowing.h's applyComparisonBound (which narrows a
/// condition read as TRUE). `<`/`<=` state a lower bound:
///   `<`  false → Param >= literal
///   `<=` false → Param >  literal, i.e. Param >= literal + 1
///   `>`/`>=` false state an UPPER bound, not read here (this gate
///   only ever needs a floor).
/// `==` against literal 0 failing states Param != 0 — GuardedDivide.cpp's
/// own isEqualsZeroGuard/hasDominatingZeroGuard reads exactly this
/// shape for its division-safety premise, so a fixture guarding a loop
/// bound this way satisfies BOTH units' premises from guards each
/// already understands on its own terms, composed below rather than
/// read as one bound by either alone.
GuardContribution earlyReturnContributionOf(const clang::Expr *Cond,
                                             const clang::ParmVarDecl *Param) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return {};
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  auto isParamRef = [&](const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
    return Ref && Ref->getDecl() == Param;
  };
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  std::optional<int64_t> Literal;
  if (isParamRef(LHS)) {
    Literal = integerLiteralValue(RHS);
  } else if (isParamRef(RHS)) {
    Literal = integerLiteralValue(LHS);
    // mirrored spelling: `literal > Param` states `Param < literal`;
    // `==` is symmetric and needs no flip.
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  if (!Literal)
    return {};
  if (Op == clang::BO_LT)
    return {*Literal, false}; // Param < literal false ⇒ Param >= literal
  if (Op == clang::BO_LE)
    return {*Literal + 1, false}; // Param <= literal false ⇒ Param >= literal+1
  if (Op == clang::BO_EQ && *Literal == 0)
    return {std::nullopt, true}; // Param == 0 false ⇒ Param != 0
  return {};
}

/// Walks Body's own top-level statements strictly before Before,
/// composing EVERY dominating early-return guard's own contribution
/// into the tightest lower bound they jointly prove for Param — the
/// same dominating-guard scan GuardedDivide.cpp's hasDominatingZeroGuard
/// performs, generalized from stopping at one guard to folding every
/// one found (mirrors a fixture stacking a zero-exclusion guard
/// GuardedDivide.cpp reads beside a lower-bound guard this unit reads,
/// each guard read on its own terms, composed here rather than by
/// either unit alone). The fold: every ordering guard's own bound
/// raises the running floor (std::max); an `== 0` exclusion raises a
/// floor that is currently exactly 0 up to 1 (the one shape where
/// "not exactly this point" and "already proved non-negative" combine
/// into "at least one") and otherwise contributes nothing further (a
/// floor already above 0 already excludes 0, and a floor still at
/// -infinity is not narrowed by excluding one interior point).
std::optional<int64_t> dominatingLowerBoundGuard(const clang::CompoundStmt *Body,
                                                  const clang::Stmt *Before,
                                                  const clang::ParmVarDecl *Param) {
  std::optional<int64_t> Floor;
  bool ExcludesZero = false;
  for (const clang::Stmt *S : Body->body()) {
    if (S == Before ||
        S->getSourceRange().fullyContains(Before->getSourceRange()))
      break;
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse() || !If->getCond())
      continue;
    if (!thenAlwaysReturns(If->getThen()))
      continue;
    GuardContribution Contribution = earlyReturnContributionOf(If->getCond(), Param);
    if (Contribution.LowerBound)
      Floor = Floor ? std::max(*Floor, *Contribution.LowerBound)
                    : Contribution.LowerBound;
    if (Contribution.ExcludesZero)
      ExcludesZero = true;
  }
  if (ExcludesZero && Floor && *Floor == 0)
    Floor = 1;
  return Floor;
}

/// The counter's window INSIDE the body: [Start, Hi] where Hi comes
/// from the condition's own bound — `i < n` (BO_LT) proves i <= n-1
/// inside the body, `i <= n` (BO_LE) proves i <= n. The bound must be
/// a fixed-width signed integer whose own window
/// (signedParam/localVarWindowAtUse) is readable, or nothing — the
/// SAME narrowing WindowNarrowing.h's applyComparisonBound performs
/// for an ordinary `if`, applied here to the loop's own condition
/// (mirrored per [stmt.for]'s equivalence to a while loop whose
/// condition is tested before every body execution,
/// specifications/cpp/source/statements.tex line 664-692). When Body
/// is supplied and a dominating early-return guard narrows the bound
/// parameter's own LOWER edge (dominatingLowerBoundGuard, above), that
/// narrowed floor replaces the parameter's declared-type floor — the
/// same guard-narrowed-window reading GuardedDivide.cpp's own
/// determined path takes, needed here so loop.1's `len >= 1` premise
/// (walk_relational_div.lean's lenAtLeastOne) can actually read true
/// for an otherwise-unbounded parameter.
std::optional<SignedWindow> counterWindowInBody(
    clang::ASTContext &Context, const CountedHead &Head,
    const clang::CompoundStmt *Body, const clang::Stmt *LoopStmt) {
  const clang::ParmVarDecl *BoundParam = signedParam(Head.Bound);
  std::optional<SignedWindow> BoundWindow;
  if (BoundParam) {
    BoundWindow = signedIntegerWindow(Context, BoundParam->getType());
    if (BoundWindow && Body) {
      if (std::optional<int64_t> GuardedLo =
              dominatingLowerBoundGuard(Body, LoopStmt, BoundParam))
        BoundWindow->Lo = std::max(BoundWindow->Lo, *GuardedLo);
    }
  } else if (std::optional<int64_t> Literal =
                 integerLiteralValue(Head.Bound->IgnoreParenImpCasts())) {
    BoundWindow = SignedWindow{*Literal, *Literal};
  }
  if (!BoundWindow)
    return std::nullopt;
  int64_t Hi = Head.CondOp == clang::BO_LT ? BoundWindow->Hi - 1 : BoundWindow->Hi;
  if (Hi < Head.Start)
    return std::nullopt;
  return SignedWindow{Head.Start, Hi};
}

// ── loop.1: the accumulate-then-divide relational program ──

/// True when Body is exactly one statement `total += <term>;` — the
/// same single-statement-body gate accumulationLoopOf reads
/// (relational_accumulation.go), restated for a ForStmt's own
/// CompoundStmt body.
const clang::CompoundAssignOperator *
singleAccumulationStatement(const clang::Stmt *Body,
                             const clang::VarDecl *Total) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body);
  if (!Compound || Compound->size() != 1)
    return nullptr;
  const auto *OnlyExpr =
      clang::dyn_cast<clang::Expr>(*Compound->body_begin());
  if (!OnlyExpr)
    return nullptr;
  const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(
      OnlyExpr->IgnoreParenImpCasts());
  if (!CAO || CAO->getOpcode() != clang::BO_AddAssign)
    return nullptr;
  const auto *Target = clang::dyn_cast<clang::DeclRefExpr>(
      CAO->getLHS()->IgnoreParenImpCasts());
  if (!Target || Target->getDecl() != Total)
    return nullptr;
  return CAO;
}

/// True when E is exactly `<Total> / <anything>` — a division whose
/// LHS names Total, the same shape isRelationalDivision
/// (relational_accumulation.go) reads before its own length-node
/// check; this unit's caller separately confirms the RHS names the
/// loop's own bound, so this reader only has to recognize "a division
/// of Total" to drive the exactly-once count below.
bool isDivisionOfTotal(const clang::Expr *E, const clang::VarDecl *Total) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
      E->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_Div)
    return false;
  const auto *Numerator = clang::dyn_cast<clang::DeclRefExpr>(
      Bin->getLHS()->IgnoreParenImpCasts());
  return Numerator && Numerator->getDecl() == Total;
}

/// Counts every `<Total> / <anything>` inside Expression and remembers
/// the first — the C++ restatement of accumulationDivisionsIn
/// (relational_accumulation.go), including its own boundary: a NESTED
/// FUNCTION/LAMBDA body is not descended into, since it is a separate
/// scope whose own `total` (if it shadows one) is a different binding
/// and whose division count is not provably exactly one from here.
/// *CountOut receives the total count found (0, 1, or more); the
/// return value is the FIRST one found, or nullptr if none.
const clang::BinaryOperator *divisionsOfTotalIn(const clang::Expr *Expression,
                                                 const clang::VarDecl *Total,
                                                 int *CountOut) {
  struct Visitor : clang::RecursiveASTVisitor<Visitor> {
    const clang::VarDecl *Total;
    const clang::BinaryOperator *Found = nullptr;
    int Count = 0;

    // A lambda, or a class/struct declared inline (a local aggregate
    // literal's own type, e.g.), is a SEPARATE scope: a division
    // inside either runs an unstated number of times (never, once per
    // call, many) from this walk's own point of view, so it can never
    // be shown to evaluate exactly once here — the same boundary
    // accumulationDivisionsIn's own doc comment states
    // (relational_accumulation.go). Overriding Traverse* and returning
    // true WITHOUT calling the base traversal on the node's own body
    // is what skips descending into it while still continuing the
    // walk over the rest of the tree.
    bool TraverseLambdaExpr(clang::LambdaExpr *) { return true; }
    bool TraverseCXXRecordDecl(clang::CXXRecordDecl *) { return true; }

    bool VisitBinaryOperator(clang::BinaryOperator *BO) {
      if (isDivisionOfTotal(BO, Total)) {
        if (!Found)
          Found = BO;
        Count++;
      }
      return true;
    }
  };
  Visitor V;
  V.Total = Total;
  V.TraverseStmt(const_cast<clang::Expr *>(Expression));
  *CountOut = V.Count;
  return V.Found;
}

/// True when Term reads the loop counter and integer literals only —
/// the C++ restatement of accumulationTermReadsElementOnly
/// (relational_accumulation.go): the kernel's relation is `total <=
/// count * termHi`, read off the counter's OWN window alone, so a
/// term reading anything else (the total itself, the count, a call)
/// breaks the premise the relation states.
bool termReadsCounterOnly(const clang::Expr *Term,
                          const clang::VarDecl *Counter) {
  Term = Term->IgnoreParenImpCasts();
  if (clang::isa<clang::IntegerLiteral>(Term))
    return true;
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Term))
    return Ref->getDecl() == Counter;
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Term)) {
    return termReadsCounterOnly(BO->getLHS(), Counter) &&
           termReadsCounterOnly(BO->getRHS(), Counter);
  }
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(Term))
    return termReadsCounterOnly(UO->getSubExpr(), Counter);
  return false;
}

/// The lowered "loopAccum" body effect for Term, over the fixed slot
/// layout {total=0, counter=1, bound=2, mean=3} — the same structural
/// square recognition (`i * i` reads as one squared read, not two
/// independent operands) EffectOf/LowerEffectExpression take on the TS
/// side, restated for the small term grammar this unit actually needs:
/// a bare counter read, a literal, `i * i`, or a sum/difference of
/// such. This is deliberately narrower than the TS side's general
/// EffectOf — it only has to spell what termReadsCounterOnly already
/// proved readable.
std::string lowerTermEffect(const clang::Expr *Term) {
  Term = Term->IgnoreParenImpCasts();
  if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(Term)) {
    int64_t V = IL->getValue().getSExtValue();
    return R"({"set":{"forms":[{"form":"oneOf","w":[{"num":)" +
           std::to_string(V) + R"(,"exp":0}]}]},"undef":false,"null":false,)"
           R"("nan":false})";
  }
  if (clang::isa<clang::DeclRefExpr>(Term))
    return R"({"var":1})"; // the counter rides the fixed element slot
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Term)) {
    // `i * i` (the SAME source read on both sides) is the one
    // structural square this unit recognizes, mirrored from
    // LoopEffectSquare's own "one variable read twice" reading — every
    // other binary shape lowers as an ordinary binary effect over its
    // own two operands.
    if (BO->getOpcode() == clang::BO_Mul) {
      const auto *L = clang::dyn_cast<clang::DeclRefExpr>(
          BO->getLHS()->IgnoreParenImpCasts());
      const auto *R = clang::dyn_cast<clang::DeclRefExpr>(
          BO->getRHS()->IgnoreParenImpCasts());
      if (L && R && L->getDecl() == R->getDecl())
        return R"({"sq":1})";
    }
    const char *Op = nullptr;
    switch (BO->getOpcode()) {
    case clang::BO_Add:
      Op = "binary64.add";
      break;
    case clang::BO_Sub:
      Op = "binary64.sub";
      break;
    case clang::BO_Mul:
      Op = "binary64.mul";
      break;
    default:
      return "";
    }
    return std::string(R"({"op":")") + Op +
           R"(","A":)" + lowerTermEffect(BO->getLHS()) +
           R"(,"B":)" + lowerTermEffect(BO->getRHS()) + "}";
  }
  return "";
}

/// The window a fixed-width signed integer read as a wire "set" state:
/// {"set":<windowWire>,"undef":false,"null":false,"nan":false} — the
/// KnownStateWire shape StateWire (narrow_questions.go) writes for a
/// plain, non-top state.
std::string stateWireOfWindow(const SignedWindow &Window) {
  return R"({"set":)" + windowWire(Window.Lo, Window.Hi) +
         R"(,"undef":false,"null":false,"nan":false})";
}

const std::string TopStateWire = R"({"top":true})";

/// Reads a kernel_walk "states" answer's slot Index back into a plain
/// [Lo, Hi] window, or nothing — the small parser this unit needs for
/// the TWO field shapes DecodeWireSet's own switch (wire_decode.go)
/// can actually answer for a bounded numeric slot: an "atLeast"+
/// "atMost" conjunction (an ordinary window, "integer" alongside it or
/// not — this reads the two bound forms wherever they sit, ignoring
/// any other form present), or a single "oneOf" singleton (the
/// kernel's own exactly-certified-point answer, read as [V, V]).
/// Mirrors MathSuite.cpp's own transferAnswerWindow in spirit — a
/// targeted substring read, not a general JSON parse — and, like that
/// reader, is honestly narrower than DecodeWireSet's full grammar:
/// a "multipleOf"/"union"/"difference"/multi-element "oneOf" answer is
/// NOT read here and falls through to std::nullopt, naming a real gap
/// rather than mis-decoding it. Declines on "top", on a set matching
/// neither read shape, or on any answer the seam did not actually
/// return (which the caller has already turned into a "did not
/// answer" report before reaching here).
std::optional<SignedWindow> walkAnswerWindow(const std::string &Raw,
                                             int SlotIndex) {
  // find the SlotIndex-th element of the top-level "states" array by
  // counting brace depth — the wire is built by this same file, so its
  // shape (one flat array of state objects, none nested inside
  // another's own top-level object beyond its own "set" field) is
  // known, not guessed.
  size_t StatesAt = Raw.find("\"states\":[");
  if (StatesAt == std::string::npos)
    return std::nullopt;
  size_t Pos = StatesAt + std::string("\"states\":[").size();
  int Depth = 0;
  int Seen = 0;
  size_t ElementStart = Pos;
  for (size_t I = Pos; I < Raw.size(); ++I) {
    char C = Raw[I];
    if (C == '{') {
      if (Depth == 0)
        ElementStart = I;
      Depth++;
    } else if (C == '}') {
      Depth--;
      if (Depth == 0) {
        if (Seen == SlotIndex) {
          std::string Element = Raw.substr(ElementStart, I - ElementStart + 1);
          if (Element.find("\"top\":true") != std::string::npos)
            return std::nullopt;
          auto readNum = [&](size_t At,
                              size_t PrefixLen) -> std::optional<int64_t> {
            size_t Start = At + PrefixLen;
            size_t End = Element.find(',', Start);
            size_t CloseBrace = Element.find('}', Start);
            if (End == std::string::npos ||
                (CloseBrace != std::string::npos && CloseBrace < End))
              End = CloseBrace;
            if (End == std::string::npos)
              return std::nullopt;
            // getAsInteger returns true ON FAILURE and never throws —
            // this codebase builds with exceptions disabled, so every
            // numeric parse here goes through it rather than std::stoll.
            int64_t Value = 0;
            if (llvm::StringRef(Element)
                    .substr(Start, End - Start)
                    .getAsInteger(10, Value))
              return std::nullopt;
            return Value;
          };
          const std::string AtLeastPrefix = R"("form":"atLeast","a":{"num":)";
          const std::string AtMostPrefix = R"("form":"atMost","a":{"num":)";
          size_t AtLeastAt = Element.find(AtLeastPrefix);
          size_t AtMostAt = Element.find(AtMostPrefix);
          if (AtLeastAt != std::string::npos && AtMostAt != std::string::npos) {
            std::optional<int64_t> Lo =
                readNum(AtLeastAt, AtLeastPrefix.size());
            std::optional<int64_t> Hi = readNum(AtMostAt, AtMostPrefix.size());
            if (Lo && Hi)
              return SignedWindow{*Lo, *Hi};
            return std::nullopt;
          }
          // the exactly-certified-point answer: a single-element oneOf
          const std::string OneOfPrefix = R"("form":"oneOf","w":[{"num":)";
          size_t OneOfAt = Element.find(OneOfPrefix);
          if (OneOfAt != std::string::npos) {
            std::optional<int64_t> V = readNum(OneOfAt, OneOfPrefix.size());
            if (V)
              return SignedWindow{*V, *V};
          }
          return std::nullopt;
        }
        Seen++;
      }
    } else if (C == ']' && Depth == 0) {
      break;
    }
  }
  return std::nullopt;
}

// ── loop.3's gate: a refusal is owed only where a VALUE is asked ─────

/// Collects every local VarDecl WRITTEN anywhere inside Body — a plain
/// assignment's LHS, a compound assignment's LHS, or an increment/
/// decrement's operand, each peeled to a DeclRefExpr naming a local
/// (not a parameter, not a member, not a global — those are not "a
/// local the body writes" the way this gate means). A local merely
/// READ (never written) inside the body is not collected: nothing
/// downstream consumes a value the loop itself produced for it.
class WrittenLocalsCollector
    : public clang::RecursiveASTVisitor<WrittenLocalsCollector> {
public:
  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Assign &&
        !clang::BinaryOperator::isCompoundAssignmentOp(BO->getOpcode()))
      return true;
    addIfLocal(BO->getLHS());
    return true;
  }
  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() != clang::UO_PreInc && UO->getOpcode() != clang::UO_PostInc &&
        UO->getOpcode() != clang::UO_PreDec && UO->getOpcode() != clang::UO_PostDec)
      return true;
    addIfLocal(UO->getSubExpr());
    return true;
  }

  std::vector<const clang::VarDecl *> Written;

private:
  void addIfLocal(const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        E->IgnoreParenImpCasts());
    if (!Ref)
      return;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->isLocalVarDecl())
      return;
    for (const clang::VarDecl *Already : Written)
      if (Already == Var)
        return;
    Written.push_back(Var);
  }
};

/// True when Var is READ (any DeclRefExpr naming it) anywhere inside
/// Stmts — the consumption test this unit's own refusal is gated on:
/// a body-written local nobody reads afterward has no VALUE riding on
/// this loop's own shape, so naming a blocking construct would refuse
/// something nothing asks for.
class LocalReadCollector
    : public clang::RecursiveASTVisitor<LocalReadCollector> {
public:
  explicit LocalReadCollector(const clang::VarDecl *Var) : Var(Var) {}
  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == Var)
      Found = true;
    return true;
  }
  bool Found = false;

private:
  const clang::VarDecl *Var;
};

bool isReadAnywhere(const clang::Stmt *S, const clang::VarDecl *Var) {
  LocalReadCollector Collector(Var);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(S));
  return Collector.Found;
}

/// True when the loop's own body writes at least one local that some
/// LATER top-level statement (Top[StartAfter..]) reads — the one
/// condition under which a refusal for an unread loop shape is owed
/// at all. A loop whose every body-written local is never read again
/// (a plain side-effecting scan, a body that only writes an array
/// element or a field, a loop whose accumulator dies at the closing
/// brace) is silent: nothing downstream asks this loop for a value,
/// so naming a blocking construct would report a defect no consumer
/// has.
bool aBodyWrittenLocalIsReadAfter(const clang::Stmt *LoopBody,
                                   const std::vector<const clang::Stmt *> &Top,
                                   size_t StartAfter) {
  WrittenLocalsCollector Writes;
  Writes.TraverseStmt(const_cast<clang::Stmt *>(LoopBody));
  if (Writes.Written.empty())
    return false;
  for (const clang::VarDecl *Var : Writes.Written) {
    for (size_t J = StartAfter; J < Top.size(); ++J) {
      if (isReadAnywhere(Top[J], Var))
        return true;
    }
  }
  return false;
}

/// One `Var = Var + <literal>;` RHS's own literal step (either operand
/// order), or std::nullopt — StatementWalk.cpp's own addStepOf,
/// duplicated here (not exposed from that unit, the same "three lines,
/// no cross-unit dependency" call GuardedDivide.cpp's thenAlwaysReturns
/// duplication already took in this file) so this gate can recognize
/// EXACTLY the shape StatementWalk.cpp's loop-carried-window member
/// reads before refusing a construct that unit already speaks for.
std::optional<int64_t> statementWalkAddStepOf(const clang::Expr *RHS,
                                               const clang::VarDecl &Var) {
  const auto *Add =
      clang::dyn_cast<clang::BinaryOperator>(RHS->IgnoreParenImpCasts());
  if (!Add || Add->getOpcode() != clang::BO_Add)
    return std::nullopt;
  auto namesVar = [&](const clang::Expr *E) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == &Var;
  };
  if (namesVar(Add->getLHS()))
    return integerLiteralValue(Add->getRHS());
  if (namesVar(Add->getRHS()))
    return integerLiteralValue(Add->getLHS());
  return std::nullopt;
}

/// True when S is `Var = Var + <literal>;` or `Var += <literal>;` —
/// StatementWalk.cpp's own stepStatementOf shape, duplicated for the
/// same reason statementWalkAddStepOf is. This is a narrower TEST than
/// that unit's own (which also confirms nothing ELSE touches Var in
/// the same body); the narrower test is what this gate needs — it only
/// has to recognize "the shape StatementWalk.cpp owns," not re-derive
/// that unit's own full determination.
bool isStatementWalkStepShape(const clang::Stmt *S, const clang::VarDecl &Var) {
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
    if (BO->getOpcode() != clang::BO_Assign)
      return false;
    const auto *LHS = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    if (!LHS || LHS->getDecl() != &Var)
      return false;
    return statementWalkAddStepOf(BO->getRHS(), Var).has_value();
  }
  if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S)) {
    if (CAO->getOpcode() != clang::BO_AddAssign)
      return false;
    const auto *LHS = clang::dyn_cast<clang::DeclRefExpr>(
        CAO->getLHS()->IgnoreParenImpCasts());
    if (!LHS || LHS->getDecl() != &Var)
      return false;
    return integerLiteralValue(CAO->getRHS()).has_value();
  }
  return false;
}

/// True when For's counter — the VarDecl its own init-statement
/// declares, if any — is stepped by EXACTLY the shape StatementWalk.cpp's
/// loop-carried-window member reads (isStatementWalkStepShape), in
/// EITHER of the two positions that shape can occupy on a `for` loop:
/// the loop's own increment clause (`for (...; ...; i = i + 1)` — the
/// canonical for-loop spelling of that shape, [stmt.for]'s own
/// equivalence to a while loop whose body ends with the increment
/// expression) or a body statement (a `for` loop that steps its
/// counter INSIDE the braces instead, the same shape a `while` loop
/// steps its own guard variable in).
///
/// This is the gate that keeps LoopWalk.cpp from refusing a
/// non-canonical-for construct StatementWalk.cpp already owns and
/// determines: a `for` loop whose increment is not `++i`/`i++` (so
/// countedHeadOf declines it) is still fully spoken for when its own
/// counter is exactly StatementWalk's `Var = Var + literal` shape —
/// naming loop-shape-not-walked here would contradict a determination
/// the other unit already serves for the SAME construct
/// (measured: p-surface-a.cpp's loop_carried_window_for, `for
/// (int32_t i = 0; i < 4; i = i + 1) { total = total + i; }`).
bool counterMatchesStatementWalkStepShape(const clang::ForStmt *For) {
  const auto *InitDecl =
      clang::dyn_cast_or_null<clang::DeclStmt>(For->getInit());
  if (!InitDecl || !InitDecl->isSingleDecl())
    return false;
  const auto *Counter =
      clang::dyn_cast<clang::VarDecl>(InitDecl->getSingleDecl());
  if (!Counter)
    return false;
  if (For->getInc() && isStatementWalkStepShape(For->getInc(), *Counter))
    return true;
  const auto *Compound = clang::dyn_cast_or_null<clang::CompoundStmt>(For->getBody());
  if (!Compound)
    return false;
  for (const clang::Stmt *S : Compound->body())
    if (isStatementWalkStepShape(S, *Counter))
      return true;
  return false;
}

} // namespace

void checkLoopWalk(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;
  clang::ASTContext &Context = Function->getASTContext();

  // A flat, top-level statement scan: this unit reads the
  // "total = 0; for (...) { total += ...; } <division>" shape exactly
  // where it sits in the function's own top-level statement list, the
  // same scope GuardedDivide.cpp's hasDominatingZeroGuard walks.
  std::vector<const clang::Stmt *> Top(Body->body_begin(), Body->body_end());

  for (size_t I = 0; I < Top.size(); ++I) {
    const auto *For = clang::dyn_cast<clang::ForStmt>(Top[I]);
    if (!For)
      continue;

    std::optional<CountedHead> Head = countedHeadOf(For);
    if (!Head) {
      // loop.3: a for-loop whose head this unit cannot read at all —
      // the decrementing/non-canonical-step/non-integer shapes named
      // in this unit's own header. A refusal is owed only where a
      // VALUE is asked: a body-written local this loop produces that
      // NOTHING later reads (an array-element write, a field write, a
      // side-effecting scan whose own accumulator dies at the closing
      // brace) has no consumer, so naming a blocking construct would
      // report a defect no one has asked this loop to answer — silent
      // instead, the same way an ordinary straight-line write nobody
      // reads is never itself a finding. A body-written local that IS
      // read by a later top-level statement (an accumulation someone
      // consumes) still gets the refusal: that consumer is asking this
      // exact loop for a bound this unit cannot derive. SKIP entirely
      // (no refusal, regardless of consumption) when the loop's own
      // counter is stepped by StatementWalk.cpp's own recognized
      // `Var = Var + literal`/`Var += literal` shape
      // (counterMatchesStatementWalkStepShape) — that construct is
      // already determined (or already named) by StatementWalk.cpp's
      // loop-carried-window member, so naming loop-shape-not-walked
      // here for the SAME loop would contradict a verdict the other
      // unit already owns.
      if (!counterMatchesStatementWalkStepShape(For) &&
          aBodyWrittenLocalIsReadAfter(For->getBody(), Top, I + 1)) {
        Report(For->getBeginLoc(),
               "undetermined: loop-shape-not-walked (the loop's head is "
               "not the canonical `for (T i = <literal>; i <op> <bound>; "
               "++i)` form this unit reads)");
      }
      continue;
    }

    // loop.2: the guard bounds the counter inside the body, regardless
    // of whether this loop also qualifies as loop.1's accumulation. Body
    // and For (as the loop's own position) let counterWindowInBody read
    // a dominating early-return guard narrowing the bound parameter's
    // lower edge, the same scan hasDominatingZeroGuard performs.
    std::optional<SignedWindow> InBody =
        counterWindowInBody(Context, *Head, Body, For);
    if (InBody) {
      recordRefinedWindow(Head->Counter->getSourceRange(), *InBody,
                          Head->Counter->getType().getAsString());
    } else {
      Report(For->getBeginLoc(),
             "undetermined: loop-guard-bound-not-derived (the loop's own "
             "bound is not a fixed-width signed integer parameter or "
             "literal with a derivable window)");
    }

    // loop.1: is Top[I-1] `T total = 0;` and does For's body read as
    // the single accumulation statement?
    if (I == 0 || I + 1 >= Top.size()) {
      continue; // no room for both the seed and the division
    }
    const auto *SeedDecl = clang::dyn_cast<clang::DeclStmt>(Top[I - 1]);
    const clang::VarDecl *Total =
        SeedDecl && SeedDecl->isSingleDecl()
            ? clang::dyn_cast<clang::VarDecl>(SeedDecl->getSingleDecl())
            : nullptr;
    if (!Total || !Total->hasInit()) {
      continue; // no recognized accumulator immediately before the loop
    }
    std::optional<int64_t> SeedValue =
        integerLiteralValue(Total->getInit()->IgnoreParenImpCasts());
    if (!SeedValue) {
      continue;
    }
    const clang::CompoundAssignOperator *Accum =
        singleAccumulationStatement(For->getBody(), Total);
    if (!Accum) {
      continue; // this for-loop is not the accumulation shape at all
    }
    if (!termReadsCounterOnly(Accum->getRHS(), Head->Counter)) {
      Report(Accum->getBeginLoc(),
             "undetermined: relational-accumulation-not-recognized (the "
             "per-pass term reads something other than the loop counter "
             "and constants, so the kernel's total<=count*termHi relation "
             "cannot be stated over it)");
      continue;
    }
    std::string TermWire = lowerTermEffect(Accum->getRHS());
    if (TermWire.empty()) {
      Report(Accum->getBeginLoc(),
             "undetermined: relational-accumulation-not-recognized (the "
             "per-pass term's own shape has no lowering this unit builds)");
      continue;
    }

    // the division: the very next top-level statement, either `T mean =
    // total / n;` (the declaration shape) or `return <expr containing
    // total / n exactly once>;` (the return shape, relational_
    // accumulation.go's accumulationReturnDivisionOf restated) — where n
    // is the SAME bound the loop's own condition tested.
    const clang::Stmt *Next = Top[I + 1];
    const clang::BinaryOperator *Division = nullptr;
    clang::SourceRange DivisionRange;
    const clang::VarDecl *MeanVar = nullptr;
    if (const auto *NextDecl = clang::dyn_cast<clang::DeclStmt>(Next)) {
      if (NextDecl->isSingleDecl()) {
        MeanVar = clang::dyn_cast<clang::VarDecl>(NextDecl->getSingleDecl());
        if (MeanVar && MeanVar->hasInit()) {
          const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
              MeanVar->getInit()->IgnoreParenImpCasts());
          if (Bin && Bin->getOpcode() == clang::BO_Div) {
            Division = Bin;
            DivisionRange = Bin->getSourceRange();
          }
        }
      }
    } else if (const auto *Return = clang::dyn_cast<clang::ReturnStmt>(Next)) {
      if (const clang::Expr *Returned = Return->getRetValue()) {
        int Count = 0;
        const clang::BinaryOperator *Found =
            divisionsOfTotalIn(Returned, Total, &Count);
        if (Found && Count == 1) {
          Division = Found;
          DivisionRange = Found->getSourceRange();
        }
      }
    }
    if (!Division) {
      continue; // no recognized division follows — loop.1 does not apply,
                // loop.2's guard reading above still stands on its own
    }
    const auto *NumeratorRef = clang::dyn_cast<clang::DeclRefExpr>(
        Division->getLHS()->IgnoreParenImpCasts());
    const auto *DenominatorRef = clang::dyn_cast<clang::DeclRefExpr>(
        Division->getRHS()->IgnoreParenImpCasts());
    bool SameBound =
        DenominatorRef &&
        clang::dyn_cast<clang::DeclRefExpr>(Head->Bound->IgnoreParenImpCasts()) &&
        clang::dyn_cast<clang::DeclRefExpr>(Head->Bound->IgnoreParenImpCasts())
                ->getDecl() == DenominatorRef->getDecl();
    if (!NumeratorRef || NumeratorRef->getDecl() != Total || !SameBound) {
      Report(DivisionRange.getBegin(),
             "undetermined: relational-accumulation-not-recognized (the "
             "division's own numerator/denominator are not the SAME "
             "accumulator and loop bound the recognized loop used)");
      continue;
    }

    // the recognized program: a "loopAccum" statement (total slot 0,
    // counter slot 1, bound slot 2, the term over slot 1) followed by
    // the division assignment into slot 3 — the C++ restatement of
    // relational_accumulation.go's accumulationProgram, minus the
    // sequence/element machinery a counted for-loop does not need (the
    // "element" IS the counter itself here, not a container's own
    // element read).
    // The SAME guard-narrowed bound window loop.2's own reading computed
    // above (InBody's own BoundWindow, dominatingLowerBoundGuard applied)
    // — recomputed here via signedParam/signedIntegerWindow plus the
    // identical guard scan, rather than the parameter's bare declared-
    // type window, since the kernel's len>=1 premise (lenAtLeastOne,
    // walk_relational_div.lean) needs the NARROWED floor: an unguarded
    // int32_t parameter's own type floor (INT32_MIN) never proves >= 1,
    // and the whole certification refuses without a guard supplying one.
    std::optional<SignedWindow> BoundWindow;
    if (const clang::ParmVarDecl *BoundParam = signedParam(Head->Bound)) {
      BoundWindow = signedIntegerWindow(Context, BoundParam->getType());
      if (BoundWindow) {
        if (std::optional<int64_t> GuardedLo =
                dominatingLowerBoundGuard(Body, For, BoundParam))
          BoundWindow->Lo = std::max(BoundWindow->Lo, *GuardedLo);
      }
    }
    if (!BoundWindow) {
      Report(DivisionRange.getBegin(),
             "undetermined: relational-accumulation-not-recognized (the "
             "loop bound is not a fixed-width signed integer parameter "
             "whose window this unit reads)");
      continue;
    }
    if (BoundWindow->Lo < 1) {
      // the kernel's len>=1 premise (lenAtLeastOne) reads the bound
      // slot's own floor: below 1, the whole certification refuses
      // before the ask is even sent, so this unit names that gap
      // directly rather than spending a kernel round-trip on a program
      // it already knows cannot certify.
      Report(DivisionRange.getBegin(),
             "undetermined: relational-accumulation-not-recognized (the "
             "loop bound's own floor is not proved >= 1 — no dominating "
             "guard narrows it, and the kernel's len>=1 premise for a "
             "certified quotient cannot read true without one)");
      continue;
    }
    if (!Seam || !Seam->IsLive()) {
      Report(DivisionRange.getBegin(),
             "undetermined: the kernel seam did not answer (the "
             "relational-accumulation program could not be walked)");
      continue;
    }

    std::string TotalState = stateWireOfWindow(SignedWindow{*SeedValue, *SeedValue});
    std::string CounterState = InBody ? stateWireOfWindow(*InBody) : TopStateWire;
    std::string BoundState = stateWireOfWindow(*BoundWindow);
    std::string MeanState = TopStateWire;

    std::string LoopAccumStmt =
        R"({"loopAccum":{"total":0,"src":1,"len":2,"body":)" + TermWire + "}}";
    std::string AssignStmt =
        R"({"assign":{"target":3,"e":{"op":"binary64.div","A":{"var":0},)"
        R"("B":{"var":2}}}})";

    // NO "certify" field — kernel_walk's plain path (walkProgramRel)
    // is what carries the loopAccum relation to the division that
    // consumes it; "certify":true would select the certified
    // statement-loop walk, which drops it, per this unit's own header
    // comment.
    std::string Wire = "{\"states\":[" + TotalState + "," + CounterState +
                        "," + BoundState + "," + MeanState +
                        "],\"stmts\":[" + LoopAccumStmt + "," + AssignStmt +
                        "]}";

    std::optional<std::string> Answer = Seam->Ask1("kernel_walk", Wire);
    if (!Answer) {
      Report(DivisionRange.getBegin(),
             "undetermined: the kernel seam did not answer (the "
             "relational-accumulation walk question returned nothing)");
      continue;
    }
    std::optional<SignedWindow> Quotient = walkAnswerWindow(*Answer, 3);
    if (!Quotient) {
      Report(DivisionRange.getBegin(),
             "undetermined: relational-accumulation-not-recognized (the "
             "kernel did not certify a bounded quotient for this program)");
      continue;
    }
    // determined: the proved quotient window, recorded at the
    // division's own source range — no diagnostic on success, the
    // same shape every other landed unit's satisfied-premise path
    // takes.
    recordRefinedWindow(DivisionRange, *Quotient,
                        MeanVar ? MeanVar->getType().getAsString() : "int");
  }
}

} // namespace clang::tidy::refined
