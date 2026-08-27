#include "SignedOverflow.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
#include "RefinedWindows.h"
#include "RelationalFacts.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// The derived window an addition of two signed-integer windows admits,
/// computed in int64 — LoA+LoB and HiA+HiB. Both operand windows come
/// from signedIntegerWindow, so both are bounded by a 32-bit-or-narrower
/// type's representable range when this is called (see the width guard
/// in VisitBinaryOperator below); the int64 sum of two such windows
/// cannot itself overflow int64, so this arithmetic needs no checking
/// of its own.
SignedWindow derivedSumWindow(const SignedWindow &A, const SignedWindow &B) {
  return SignedWindow{A.Lo + B.Lo, A.Hi + B.Hi};
}

/// True when Derived fits entirely inside Result — the addition axis's
/// definedness premise the walk reads locally today (two int64
/// comparisons). This is the seam a later kernel envelope ask (asking
/// whether the derived window is a subset of the result type's window,
/// the same "is this window inside that one" question GuardedDivide.cpp
/// asks as a disjointness question against {0}) is designed to replace,
/// once such an envelope/subset ask exists on the kernel side — the
/// comparison is written as its own function so that replacement is a
/// one-function swap rather than a rewrite of the caller.
bool fitsInsideResultWindow(const SignedWindow &Derived,
                             const SignedWindow &Result) {
  return Derived.Lo >= Result.Lo && Derived.Hi <= Result.Hi;
}

/// True when Function is never callable from outside this ONE
/// translation unit — the only "module-private" this single-file
/// checker can ever confirm, since refined-check analyzes one .cpp at
/// a time with no cross-TU linking model at all: every call this
/// checker could EVER see already lives in the same TU whenever
/// Function carries no separate prior declaration (a header-declared
/// prototype would mean an unseen TU could call it too) and its
/// linkage is not external-and-separately-declared. Gated narrowly on
/// "this is the function's only declaration, defined right here" —
/// isThisDeclarationADefinition() plus no earlier redeclaration in the
/// chain — rather than trying to model dllexport/visibility attributes
/// this checker has no other use for.
bool isCallSiteVisibleEverywhere(const clang::FunctionDecl *Function) {
  if (!Function->isThisDeclarationADefinition())
    return false;
  for (const clang::FunctionDecl *Redecl : Function->redecls()) {
    if (Redecl != Function)
      return false; // a separate prior declaration exists — an unseen
                     // TU could hold its own call through that
                     // declaration, invisible to this walk.
  }
  return true;
}

/// The JOIN of every call site's own argument window for Param's own
/// position, over every direct call to Param's enclosing function
/// found anywhere in this translation unit — the caller-side fact
/// A1.xfer.call's own incrementer row states: `incrementer(3)` and
/// `incrementer(200)` are the ONLY two ways this TU ever calls
/// incrementer, so a standalone walk of incrementer's OWN body (`return
/// n + 1;`, no enclosing guard on n at all) is sound to seed n's window
/// at the HULL of those two call sites' own argument windows ([3, 200])
/// rather than n's full declared-type range — the union bounds every
/// value n could actually hold, the same "the branch may or may not
/// run, so admit either" hull reasoning joinWindows already states for
/// a conditional assignment, restated here for a conditional CALLER
/// instead of a conditional branch. Declines (returns std::nullopt)
/// unless isCallSiteVisibleEverywhere confirms this TU sees every
/// possible caller, unless at least one call site exists, and unless
/// EVERY found call site's own argument at Param's position reads a
/// window: a plain integer literal, an omitted argument's own default
/// expression ([dcl.fct.default]), or a variable whose window the
/// guards of ITS OWN enclosing caller state (guardedVariableWindowAtUse
/// against that caller's body). A call whose argument is a compound
/// expression or a nested call — including a recursive callee's own
/// `f(n - 1)` — declines the whole reader rather than contributing a
/// widened guess.
std::optional<SignedWindow> callerJoinedParamWindow(
    const clang::ParmVarDecl &Param) {
  const auto *Function =
      clang::dyn_cast<clang::FunctionDecl>(Param.getDeclContext());
  if (!Function || !isCallSiteVisibleEverywhere(Function))
    return std::nullopt;
  unsigned Index = Param.getFunctionScopeIndex();
  clang::ASTContext &Context = Param.getASTContext();

  // Each call site sits inside its OWN caller's body, and the argument's
  // window is whatever that caller's guards prove there — `bump(x)`
  // under `if (x == 150)` passes {150}, not int32_t's full range. The
  // earlier reading accepted a plain integer literal only, so every A10
  // call site (which passes a GUARDED PARAMETER, the shape the whole
  // table is built on) declined and the callee's own `x + 1` read as a
  // full-range sum that of course escapes. Walking the enclosing
  // FunctionDecl gives the body guardedVariableWindowAtUse needs, which
  // is the same reader the callee-side operand path already uses.
  class CallSiteCollector
      : public clang::RecursiveASTVisitor<CallSiteCollector> {
  public:
    CallSiteCollector(clang::ASTContext &Context,
                      const clang::FunctionDecl &Callee, unsigned Index)
        : Context(Context), Callee(Callee), Index(Index) {}

    bool TraverseFunctionDecl(clang::FunctionDecl *Function) {
      const clang::FunctionDecl *Previous = EnclosingCaller;
      EnclosingCaller = Function;
      bool Continue =
          clang::RecursiveASTVisitor<CallSiteCollector>::TraverseFunctionDecl(
              Function);
      EnclosingCaller = Previous;
      return Continue;
    }

    bool VisitCallExpr(clang::CallExpr *Call) {
      const clang::FunctionDecl *Direct = Call->getDirectCallee();
      if (!Direct || Direct->getCanonicalDecl() != Callee.getCanonicalDecl())
        return true;
      if (Index >= Call->getNumArgs()) {
        Ok = false;
        return false;
      }
      const clang::Expr *Arg = Call->getArg(Index)->IgnoreParenImpCasts();
      // An omitted argument arrives as CXXDefaultArgExpr wrapping the
      // parameter's own default expression ([dcl.fct.default]);
      // IgnoreParenImpCasts does not peel it.
      if (const auto *DefaultArg =
              clang::dyn_cast<clang::CXXDefaultArgExpr>(Arg))
        Arg = DefaultArg->getExpr()->IgnoreParenImpCasts();

      std::optional<SignedWindow> ArgWindow;
      if (std::optional<int64_t> Literal = integerLiteralValue(Arg)) {
        ArgWindow = SignedWindow{*Literal, *Literal};
      } else if (const auto *CallerBody =
                     EnclosingCaller
                         ? clang::dyn_cast_or_null<clang::CompoundStmt>(
                               EnclosingCaller->getBody())
                         : nullptr) {
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Arg)) {
          if (const auto *Var =
                  clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
            ArgWindow = guardedVariableWindowAtUse(*Var, *CallerBody,
                                                   Arg->getExprLoc());
            if (ArgWindow) {
              // An UNGUARDED argument states nothing narrower than the
              // callee parameter's own declared range, so joining it
              // would be the identity — but it also must not be mistaken
              // for a narrowing fact. Keep it; the hull below is sound
              // either way.
            }
          }
        }
      }
      if (!ArgWindow) {
        Ok = false;
        return false;
      }
      Arguments.push_back(*ArgWindow);
      return true;
    }

    clang::ASTContext &Context;
    const clang::FunctionDecl &Callee;
    unsigned Index;
    const clang::FunctionDecl *EnclosingCaller = nullptr;
    std::vector<SignedWindow> Arguments;
    bool Ok = true;
  };

  CallSiteCollector Collector(Context, *Function, Index);
  Collector.TraverseDecl(Context.getTranslationUnitDecl());
  if (!Collector.Ok || Collector.Arguments.empty())
    return std::nullopt;
  SignedWindow Hull = Collector.Arguments.front();
  for (const SignedWindow &Window : Collector.Arguments) {
    Hull.Lo = std::min(Hull.Lo, Window.Lo);
    Hull.Hi = std::max(Hull.Hi, Window.Hi);
  }
  return Hull;
}

/// One operand's window, read by trying an integer LITERAL first (its
/// own singleton [V, V] — the shape E1.operator.cpp's own
/// signed_overflow_at_max row states, `x + 1`: a bare literal RHS was
/// previously invisible to this reader entirely, so the whole addition
/// was silently skipped rather than judged — the same literal-operand
/// read every sibling reader in this directory already takes
/// (flowingWindow, substitute, arithmeticOperandWindow)), then
/// signedParam (a bare fixed-width signed integer parameter — the shape
/// d-ub-axis.cpp's unguarded_sum row states, now narrowed by any guard
/// that DOMINATES this use via guardedParamWindowAtUse: an unguarded
/// parameter still reads its full declared-type window, exactly as
/// before, but a guarded one now reads the guard-narrowed window
/// instead of the window's undiscovered tighter bound) and, when that
/// declines, trying localVarWindowAtUse (a local VarDecl narrowed by
/// its own declaration/assignments — a-plain-types.cpp's narrow_sum
/// row's own shape: `b` seeded at 0, joined with the guarded
/// reassignment to 1). Every reader lands in the same SignedWindow
/// shape, so the caller (derivedSumWindow) never knows or cares which
/// one answered — one sum path, three ways to reach an operand's
/// window.
std::optional<SignedWindow> operandWindow(clang::ASTContext &Context,
                                           const clang::CompoundStmt &Body,
                                           const clang::Expr *Operand) {
  if (std::optional<int64_t> Literal =
          integerLiteralValue(Operand->IgnoreParenImpCasts()))
    return SignedWindow{*Literal, *Literal};

  if (const clang::ParmVarDecl *Param = signedParam(Operand)) {
    std::optional<SignedWindow> Guarded =
        guardedParamWindowAtUse(*Param, Body, Operand->getExprLoc());
    // A guard already narrowed Param below its own full declared-type
    // range: that fact wins outright — a caller-side join could only
    // widen it back toward the join's own hull, never sharpen past a
    // guard proven right here in the callee's own body.
    std::optional<SignedWindow> Declared =
        signedIntegerWindow(Context, Param->getType());
    if (Guarded && Declared &&
        (Guarded->Lo != Declared->Lo || Guarded->Hi != Declared->Hi))
      return Guarded;
    // Unguarded (or undeclared): try the caller-side join before
    // falling back to Param's own full declared-type range — a
    // module-private function's standalone walk is sound to narrow by
    // every call site this TU can see (callerJoinedParamWindow's own
    // doc comment), and strictly more informative whenever it answers.
    if (std::optional<SignedWindow> CallerJoined =
            callerJoinedParamWindow(*Param))
      return CallerJoined;
    return Guarded;
  }

  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Operand->IgnoreParenImpCasts());
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl())
    return std::nullopt;
  return localVarWindowAtUse(Context, Body, *Var, Ref->getBeginLoc());
}

/// True when A and B are the identical expression by AST shape — both
/// strip to a DeclRefExpr naming the same decl, or both strip to an
/// IntegerLiteral of the same value — mirrored from RelationalFacts.cpp's
/// own sameOffsetExpr (a syntactic identity test, not a value-window
/// equality: two different parameters sharing a window are not the same
/// operand, since nothing forces them to move together).
bool sameOperandShape(const clang::Expr *A, const clang::Expr *B) {
  A = A->IgnoreParenImpCasts();
  B = B->IgnoreParenImpCasts();
  if (const auto *RefA = clang::dyn_cast<clang::DeclRefExpr>(A))
    if (const auto *RefB = clang::dyn_cast<clang::DeclRefExpr>(B))
      return RefA->getDecl() == RefB->getDecl();
  std::optional<int64_t> LitA = integerLiteralValue(A);
  std::optional<int64_t> LitB = integerLiteralValue(B);
  return LitA && LitB && *LitA == *LitB;
}

/// True when Sum and the guard's own sum-shaped side read as the SAME
/// addition by AST shape — both LHS operands the same, both RHS
/// operands the same (sameOperandShape) — the syntactic-identity test a
/// guard directly ON the sum expression needs.
bool sameAdditionShape(const clang::BinaryOperator *Sum,
                       const clang::Expr *GuardLHS,
                       const clang::Expr *GuardRHS) {
  return sameOperandShape(Sum->getLHS(), GuardLHS) &&
         sameOperandShape(Sum->getRHS(), GuardRHS);
}

/// A literal two-sided bound read directly off a guard proven true over
/// Addition's OWN sum expression — A10.seed.conversion.cpp's own
/// curried_inside row: `if (x + y >= 0 && x + y <= 150) { return x + y;
/// }`, a guard on the SUM `x + y` itself rather than on either
/// individual operand (narrowWindowByCondition/guardedParamWindowAtUse
/// only read a bound on ONE bare parameter, so a guard shaped `param1 +
/// param2 <op> literal` is invisible to either — the derived per-operand
/// sum then stays each parameter's own full declared-type window, wide
/// enough that d-ub-axis.cpp's unguarded_sum shape's own overflow check
/// fails even though the guard, read as a fact about the SUM directly,
/// already proves it fits). Recurses a TRUE `&&`-conjunction the same
/// way narrowWindowByCondition does; each leaf `<sum-shape> <op>
/// literal` (or the literal-first mirror) narrows Window the same
/// normalize-then-switch table applyComparisonBound already runs, keyed
/// on the ADDITION's own syntactic shape (sameAdditionShape) rather than
/// a single ParmVarDecl identity.
void narrowSumByCondition(const clang::Expr *Cond,
                          const clang::BinaryOperator *Addition,
                          SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return;
  if (Bin->getOpcode() == clang::BO_LAnd) {
    narrowSumByCondition(Bin->getLHS(), Addition, Window);
    narrowSumByCondition(Bin->getRHS(), Addition, Window);
    return;
  }
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  const auto *SumOnLeft = clang::dyn_cast<clang::BinaryOperator>(LHS);
  const auto *SumOnRight = clang::dyn_cast<clang::BinaryOperator>(RHS);
  std::optional<int64_t> Bound;
  if (SumOnLeft && SumOnLeft->getOpcode() == clang::BO_Add &&
      sameAdditionShape(Addition, SumOnLeft->getLHS(), SumOnLeft->getRHS())) {
    Bound = integerLiteralValue(RHS);
  } else if (SumOnRight && SumOnRight->getOpcode() == clang::BO_Add &&
            sameAdditionShape(Addition, SumOnRight->getLHS(),
                              SumOnRight->getRHS())) {
    Bound = integerLiteralValue(LHS);
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  } else {
    return;
  }
  if (!Bound)
    return;
  switch (Op) {
  case clang::BO_GT: Window.Lo = std::max(Window.Lo, *Bound + 1); return;
  case clang::BO_GE: Window.Lo = std::max(Window.Lo, *Bound); return;
  case clang::BO_LT: Window.Hi = std::min(Window.Hi, *Bound - 1); return;
  case clang::BO_LE: Window.Hi = std::min(Window.Hi, *Bound); return;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Bound);
    Window.Hi = std::min(Window.Hi, *Bound);
    return;
  default:
    return;
  }
}

/// True when T (canonical, after stripping to its integer width) is
/// 32 bits or narrower — the same decline derivedSumWindow's own
/// comment states: its int64 arithmetic is exact only inside that
/// bound. Read off the operand's own expression type rather than a
/// ParmVarDecl's, since an operand may now be a local VarDecl instead.
bool isNarrowEnoughForInt64Sum(clang::ASTContext &Context, clang::QualType T) {
  return Context.getIntWidth(T.getCanonicalType()) <= 32;
}

/// One RecursiveASTVisitor collecting every BinaryOperator(BO_Add)
/// whose BOTH operands are either an integer LITERAL, a fixed-width
/// signed integer ParmVarDecl (signedParam), or a fixed-width signed
/// integer local VarDecl whose window localVarWindowAtUse derives — the
/// union of operand shapes d-ub-axis.cpp's unguarded_sum,
/// a-plain-types.cpp's narrow_sum, and E1.operator.cpp's
/// signed_overflow_at_max (`x + 1`) rows each state. Declines (skips
/// the addition) wherever either operand is neither: a call result,
/// a field access, a loop-carried or address-taken local, or any
/// other shape neither reader answers. Tracks the SAME
/// then-branch-enclosure EnclosingConditions list DivisionCollector
/// (GuardedDivide.cpp) already collects, so a later relational-offset
/// tightening pass (B1.keep.offset's own `i + k` under `i < n && ...`
/// shape) has the same guard context to read RelationalFacts.h's
/// offsetRelationUpperBound against.
class AdditionCollector : public clang::RecursiveASTVisitor<AdditionCollector> {
public:
  struct Found {
    const clang::BinaryOperator *Addition;
    SignedWindow LHSWindow;
    SignedWindow RHSWindow;
    SignedWindow ResultWindow;
    std::vector<const clang::Expr *> EnclosingConditions;
  };

  AdditionCollector(clang::ASTContext &Context, const clang::CompoundStmt &Body)
      : Context(Context), Body(Body) {}

  /// Mirrors DivisionCollector's own TraverseIfStmt (GuardedDivide.cpp),
  /// with one addition: the CONDITION is traversed too (with no guard
  /// active over it — an addition inside the condition itself, e.g.
  /// A10.seed.conversion.cpp's own curried_inside row's `x + y >= 0 &&
  /// x + y <= 150`, is not yet inside any THEN-branch while its own
  /// condition is being evaluated). Then the condition is pushed while
  /// walking the THEN-branch (it holds wherever that branch runs),
  /// popped back off afterward, and the ELSE-branch (if any) is walked
  /// with no condition pushed (the condition is FALSE there, which this
  /// reader does not narrow by).
  bool TraverseIfStmt(clang::IfStmt *If) {
    if (If->getCond() && !TraverseStmt(If->getCond()))
      return false;
    if (If->getCond() && If->getThen()) {
      ActiveConditions.push_back(If->getCond());
      bool Continue = TraverseStmt(If->getThen());
      ActiveConditions.pop_back();
      if (!Continue)
        return false;
    }
    if (If->getElse())
      return TraverseStmt(If->getElse());
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Add)
      return true;

    std::optional<SignedWindow> LHSWindow =
        operandWindow(Context, Body, BO->getLHS());
    std::optional<SignedWindow> RHSWindow =
        operandWindow(Context, Body, BO->getRHS());
    if (!LHSWindow || !RHSWindow)
      return true;

    std::optional<SignedWindow> ResultWindow =
        signedIntegerWindow(Context, BO->getType());
    if (!ResultWindow)
      return true;

    // Decline widths beyond 32 bits: the int64 sum below is exact only
    // when both operand windows fit inside a 32-bit-or-narrower signed
    // range (their sum's magnitude then stays well under int64's own
    // range). Wider fixed-width types would need the same derived-window
    // arithmetic done at a wider precision than int64 offers — out of
    // scope for this unit rather than approximated.
    if (!isNarrowEnoughForInt64Sum(Context, BO->getLHS()->getType()) ||
        !isNarrowEnoughForInt64Sum(Context, BO->getRHS()->getType()))
      return true;

    Additions.push_back(
        {BO, *LHSWindow, *RHSWindow, *ResultWindow, ActiveConditions});
    return true;
  }

  std::vector<Found> Additions;

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt &Body;
  std::vector<const clang::Expr *> ActiveConditions;
};

} // namespace

void checkSignedOverflows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  AdditionCollector Collector(Function->getASTContext(), *Body);
  Collector.TraverseStmt(Function->getBody());

  for (const AdditionCollector::Found &Found : Collector.Additions) {
    // The DISPATCH seam for this reader's own answer about Found's
    // addition. Opened per addition rather than per function, mirroring
    // ChronoInstant.cpp's checkChronoInstants: without a span open,
    // declineSpan writes onto no span at all, so the Report below
    // recorded an undetermined whose trace carried no declined span —
    // a reported undetermined always has a blocking construct, and this
    // span is where it is written down.
    SpanScope Span("signed-overflow", Found.Addition);

    SignedWindow Derived = derivedSumWindow(Found.LHSWindow, Found.RHSWindow);
    if (fitsInsideResultWindow(Derived, Found.ResultWindow)) {
      // The sum's derived window is the determined fact: the addition
      // is confirmed defined AND its own value is bounded tighter than
      // the plain result type window whenever the operands' windows
      // are themselves narrower than their full types — Derived is
      // that tighter interval, exactly representable as a SignedWindow.
      Span.answered(declared_judgment::windowSpelling(Derived));
      recordRefinedWindow(Found.Addition->getSourceRange(), Derived,
                          Found.Addition->getType().getAsString());
      continue;
    }

    // The plain per-operand sum did not fit — try RelationalFacts.h's
    // own offset-preserves-order reading before giving up: B1.keep.offset's
    // own `i + k` under `i >= 0 && i <= 150 && n >= 0 && n <= 150 && i <
    // n && k >= 0 && k <= 10 && n + k <= 150` shape states an UPPER bound
    // on `i + k` no per-operand interval union can state (i's own window
    // is [0, 150], k's is [0, 10], and their plain sum [0, 160] escapes
    // Age's [0, 150] — but `i < n` and `n + k <= 150` together prove `i +
    // k < n + k <= 150`, a strictly tighter fact). Only the HIGH side is
    // retried this way — offsetRelationUpperBound states only the upper
    // bound the relation proves, and Derived's own Lo (already sound
    // per-operand interval arithmetic) still applies regardless of the
    // relation.
    std::vector<RelationalFact> Facts =
        collectRelationalFacts(Found.EnclosingConditions);
    if (std::optional<int64_t> TighterHi = offsetRelationUpperBound(
            Found.Addition, Found.EnclosingConditions, Facts)) {
      SignedWindow Tightened{Derived.Lo, *TighterHi};
      if (fitsInsideResultWindow(Tightened, Found.ResultWindow)) {
        Span.answered(declared_judgment::windowSpelling(Tightened));
        recordRefinedWindow(Found.Addition->getSourceRange(), Tightened,
                            Found.Addition->getType().getAsString());
        continue;
      }
    }

    // Still no fit — try a guard proven directly ON the sum expression
    // itself: A10.seed.conversion.cpp's own curried_inside row, `if (x +
    // y >= 0 && x + y <= 150) { return x + y; }`. Neither operand reader
    // above sees this guard at all (it bounds the SUM, not either bare
    // parameter), so Derived is still each parameter's own full
    // declared-type window at this point — narrowSumByCondition reads
    // the guard's own two-sided literal bound on the identical `x + y`
    // shape directly, replacing Derived outright (not merely tightening
    // it) since the guard states the sum's OWN window, a strictly more
    // precise fact than the per-operand union whenever it applies.
    SignedWindow SumGuardWindow = Derived;
    bool NarrowedBySumGuard = false;
    for (const clang::Expr *Cond : Found.EnclosingConditions) {
      SignedWindow Before = SumGuardWindow;
      narrowSumByCondition(Cond, Found.Addition, SumGuardWindow);
      if (SumGuardWindow.Lo != Before.Lo || SumGuardWindow.Hi != Before.Hi)
        NarrowedBySumGuard = true;
    }
    if (NarrowedBySumGuard &&
        fitsInsideResultWindow(SumGuardWindow, Found.ResultWindow)) {
      Span.answered(declared_judgment::windowSpelling(SumGuardWindow));
      recordRefinedWindow(Found.Addition->getSourceRange(), SumGuardWindow,
                          Found.Addition->getType().getAsString());
      continue;
    }

    clang::SourceLocation Loc = Found.Addition->getBeginLoc();
    Report(Loc,
           "undetermined: " +
               projectedSentence(declineSpan(
                   Function->getASTContext(), "signed-overflow-on-addition",
                   Found.Addition, Found.Addition,
                   "the operands' windows admit a sum outside the result "
                   "type's window")));
  }
}

} // namespace clang::tidy::refined
