#include "CallResultWindow.h"
#include "Arithmetic.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredRefinement.h"
#include "DerivationTrace.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <optional>
#include <unordered_map>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// The callee's own single `return <expr>;`, or nullptr when Body is
/// not a CompoundStmt with EXACTLY one top-level statement that is a
/// ReturnStmt carrying an expression — this unit's own summarization
/// floor (FactExport.cpp's "straight-line, single/joined return"
/// narrowed further to one statement, one return).
const clang::Expr *singleReturnExprOf(const clang::Stmt *Body) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body);
  if (!Compound || Compound->size() != 1)
    return nullptr;
  const auto *Return = clang::dyn_cast<clang::ReturnStmt>(*Compound->body_begin());
  if (!Return || !Return->getRetValue())
    return nullptr;
  return Return->getRetValue();
}

/// True when S is (or, for a CompoundStmt, ends in) a `throw` —
/// [except.throw]'s own control-transfer, the same "provably transfers
/// control out" shape DeclaredJudgment.cpp's own armStatementTerminates
/// reads for a switch arm, restated here for a callee's own if-branch.
bool statementIsThrow(const clang::Stmt *S) {
  if (!S)
    return false;
  if (const auto *E = clang::dyn_cast<clang::Expr>(S))
    return clang::isa<clang::CXXThrowExpr>(E->IgnoreParenImpCasts());
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(S))
    return !Compound->body_empty() &&
           statementIsThrow(Compound->body_back());
  return false;
}

/// The callee's own single NON-THROWING `return <expr>;`, for a body
/// shaped `{ if (C) { throw ...; } return <expr>; }` or the mirrored
/// `{ if (C) { return <expr>; } throw ...; }` (A10.xfer.throwset's own
/// `maybe_throw` row) — [except.throw]: a thrown branch never reaches
/// its own return, so the callee's own value-producing contract is
/// exactly the ONE remaining return, argued the identical way
/// singleReturnExprOf's own single-statement body is (this reader is
/// this unit's own second, narrower "exactly one value-producing exit"
/// shape, tried only once singleReturnExprOf itself declines — a body
/// with more than these two top-level statements, or whose if-branch
/// is not provably a throw on one side and a plain fall-through
/// return on the other, is not this shape). std::nullopt for any other
/// two-statement body.
const clang::Expr *nonThrowingSingleReturnExprOf(const clang::Stmt *Body) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body);
  if (!Compound || Compound->size() != 2)
    return nullptr;
  const clang::Stmt *First = *Compound->body_begin();
  const clang::Stmt *Second = *(Compound->body_begin() + 1);
  const auto *If = clang::dyn_cast<clang::IfStmt>(First);
  const auto *TrailingReturn = clang::dyn_cast<clang::ReturnStmt>(Second);
  if (If && TrailingReturn && !If->getElse() &&
      statementIsThrow(If->getThen()))
    return TrailingReturn->getRetValue();
  // The mirrored order: `if (C) { return <expr>; } throw ...;` — the
  // THEN-branch is the value-producing exit, the trailing statement is
  // the throw.
  const auto *LeadingReturnIf = clang::dyn_cast<clang::IfStmt>(First);
  if (LeadingReturnIf && !LeadingReturnIf->getElse() && statementIsThrow(Second)) {
    if (const auto *ThenReturn =
            clang::dyn_cast<clang::ReturnStmt>(LeadingReturnIf->getThen()))
      return ThenReturn->getRetValue();
    if (const auto *ThenCompound =
            clang::dyn_cast<clang::CompoundStmt>(LeadingReturnIf->getThen())) {
      if (ThenCompound->size() == 1) {
        if (const auto *Only =
                clang::dyn_cast<clang::ReturnStmt>(*ThenCompound->body_begin()))
          return Only->getRetValue();
      }
    }
  }
  return nullptr;
}

/// Every ReturnStmt in Callee's own body, collected in source order —
/// the MULTI-return summarization floor (singleReturnExprOf's own
/// sibling, for a callee whose body is a guarded if with more than one
/// top-level return, e.g. `if (x >= 0 && x <= 150) { return x; } return
/// 0;`). Does not descend into a nested FunctionDecl/LambdaExpr's own
/// body — a callee's own returns only.
class ReturnCollector : public clang::RecursiveASTVisitor<ReturnCollector> {
public:
  bool VisitReturnStmt(clang::ReturnStmt *Return) {
    Returns.push_back(Return);
    return true;
  }
  bool TraverseLambdaExpr(clang::LambdaExpr *) { return true; }
  std::vector<clang::ReturnStmt *> Returns;
};

/// The MULTI-return summarization floor callResultWindowThroughCallee
/// falls to once singleReturnExprOf declines: Callee's own return
/// WINDOW as the HULL of every one of its own ReturnStmts' own windows,
/// each read under THAT return's own dominating guard
/// (guardedParamWindowAtUse, WindowNarrowing.h — the same top-level
/// THEN-branch-enclosure/early-return-guard reading
/// callResultWindowOf's own single-return path has no need of, since a
/// single unconditional return carries no guard to apply). A returned
/// expression is read exactly two ways: a bare ParmVarDecl of Callee's
/// own (guardedParamWindowAtUse at THAT return statement's own
/// location), or an integer literal (its own singleton window) — ANY
/// other returned shape (a nested call, a compound expression, a
/// non-integer type) declines the WHOLE callee, never a partial hull
/// over only the readable returns. This reads Callee's OWN body-derived
/// contract, independent of the call-site's own argument window (there
/// is no single expression tree left to substitute a call-site argument
/// into once more than one return exists) — the same argument-
/// independent posture bodilessDeclaredReturnWindow/
/// declaredValidatorReturnWindow already take for their own callee-only
/// reads. std::nullopt when Callee has no ReturnStmt at all, any return
/// carries no expression (a bare `return;`, only valid for void — this
/// reader is never reached for a void return since the caller already
/// gates on a fixed-width signed integer return type), or any return's
/// expression is not one of the two readable shapes.
std::optional<SignedWindow>
multiReturnWindowOf(clang::ASTContext &Context,
                    const clang::FunctionDecl *Callee) {
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Callee->getBody());
  if (!Body)
    return std::nullopt;
  ReturnCollector Collector;
  Collector.TraverseStmt(const_cast<clang::CompoundStmt *>(Body));
  if (Collector.Returns.empty())
    return std::nullopt;

  std::optional<SignedWindow> Hull;
  for (const clang::ReturnStmt *Return : Collector.Returns) {
    const clang::Expr *Value = Return->getRetValue();
    if (!Value)
      return std::nullopt;
    const clang::Expr *Stripped = Value->IgnoreParenImpCasts();
    std::optional<SignedWindow> ReturnWindow;
    if (std::optional<int64_t> Literal = integerLiteralValue(Stripped)) {
      ReturnWindow = SignedWindow{*Literal, *Literal};
    } else if (const auto *Ref =
                   clang::dyn_cast<clang::DeclRefExpr>(Stripped)) {
      if (const auto *Param =
              clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl())) {
        ReturnWindow = guardedParamWindowAtUse(*Param, *Body,
                                               Return->getBeginLoc());
      } else if (const auto *Var =
                     clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
        // A returned LOCAL is the third readable shape, the sibling of
        // the returned parameter above: `int32_t result = value + delta;
        // if (result >= 0 && result <= 150) { return result; } return
        // 0;` (A10.xfer.this's read_value) and `int32_t sum = a + b; if
        // (sum >= 0 && sum <= 200) { return sum; } return 200;`
        // (A10.seed.conversion's add_two_wide) both return a local whose
        // window the enclosing guard states. Without this the whole
        // callee declined, so a body whose every return IS bounded read
        // as though nothing about it were known.
        if (Var->isLocalVarDecl()) {
          // The value-origin reading first (tighter when it answers),
          // then the guard-at-this-return reading underneath it — the
          // same two-tier order Integer.cpp's own flowing-local ladder
          // takes.
          ReturnWindow = localVarWindowAtUse(Context, *Body, *Var,
                                             Return->getBeginLoc());
          if (!ReturnWindow)
            ReturnWindow = guardedVariableWindowAtUse(*Var, *Body,
                                                      Return->getBeginLoc());
        }
      }
    }
    if (!ReturnWindow)
      return std::nullopt;
    Hull = Hull ? SignedWindow{std::min(Hull->Lo, ReturnWindow->Lo),
                               std::max(Hull->Hi, ReturnWindow->Hi)}
                : ReturnWindow;
  }
  return Hull;
}

/// Substitutes Args (keyed by ParmVarDecl) into Expr's own small
/// expression tree — a bare parameter reads its own substituted
/// window directly; `A + B` / `A - B` combines two substituted
/// sub-windows via Arithmetic.h's mathematicalSumWindow/
/// mathematicalDifferenceWindow; an integer literal reads its own
/// singleton window. Anything else (a nested call, a cast, any other
/// operator) declines — the caller reports
/// "call-return-expression-not-summarized" for that case.
std::optional<SignedWindow> substitute(
    const clang::Expr *Expr,
    const std::unordered_map<const clang::ParmVarDecl *, SignedWindow> &Args) {
  Expr = Expr->IgnoreParenImpCasts();

  if (std::optional<int64_t> Literal = integerLiteralValue(Expr))
    return SignedWindow{*Literal, *Literal};

  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Expr)) {
    if (const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl())) {
      auto It = Args.find(Param);
      if (It != Args.end())
        return It->second;
    }
    return std::nullopt;
  }

  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Expr)) {
    if (Bin->getOpcode() != clang::BO_Add && Bin->getOpcode() != clang::BO_Sub &&
        Bin->getOpcode() != clang::BO_Mul)
      return std::nullopt;
    std::optional<SignedWindow> LHS = substitute(Bin->getLHS(), Args);
    std::optional<SignedWindow> RHS = substitute(Bin->getRHS(), Args);
    if (!LHS || !RHS)
      return std::nullopt;
    if (Bin->getOpcode() == clang::BO_Add)
      return mathematicalSumWindow(*LHS, *RHS);
    if (Bin->getOpcode() == clang::BO_Sub)
      return mathematicalDifferenceWindow(*LHS, *RHS);
    return mathematicalProductWindow(*LHS, *RHS);
  }

  return std::nullopt;
}

struct CallFound {
  const clang::CallExpr *Call;
  const clang::FunctionDecl *Callee;
};

/// True when Callee is a shape this unit is even IN THE BUSINESS of
/// judging: a resolved FunctionDecl whose body is NOT in a system
/// header (SourceManager::isInSystemHeader on the body's own
/// getBeginLoc()) — corpus-measured fix: std::optional<T>::operator*/
/// operator->/value(), std::toupper, and every std::chrono member all
/// carry an INLINE BODY that clang's own AST makes visible right there
/// in the libc++ header, so Callee->hasBody() alone is TRUE for every
/// one of them — hasBody() answers "does this checker have source to
/// read," not "is this a callee THIS unit owns." A system-header body
/// is another unit's own surface (OptionalNarrowing.h, StringMethodWindows
/// .h, ChronoDurationWindow.h/ChronoInstant.h, ...) by construction,
/// exactly the same way ExternalModule.h already owns a callee with NO
/// body at all — the two are siblings on the SAME "not this unit's
/// construct" axis (no source at all vs. source this project did not
/// write), and this unit collects neither. The declared RETURN type
/// must ALSO be a fixed-width signed integer (signedIntegerWindow
/// accepts it) — a void-returning call, or a call into a sort this
/// unit does not model, is never even collected — no diagnostic of any
/// kind is owed by THIS unit for it, mirroring NullDereference.cpp's
/// own "not this unit's construct at all, so no site is recorded"
/// posture for a `this`-rooted field.
bool isJudgeableCallee(clang::ASTContext &Context,
                       const clang::FunctionDecl *Callee) {
  if (!Callee || !Callee->hasBody())
    return false;
  if (Context.getSourceManager().isInSystemHeader(
          Callee->getBody()->getBeginLoc()))
    return false;
  return signedIntegerWindow(Context, Callee->getReturnType()).has_value();
}

/// Peels E down to a CallExpr this unit should judge, or nullptr —
/// consumption is the gate (per this unit's own corpus-measured
/// finding: a refusal is owed only where a VALUE is asked of the call,
/// never merely because the call exists), so this is only ever probed
/// at a position already known to CONSUME its operand (a return value,
/// an initializer, an arithmetic/comparison operand) — never from a
/// blind expression-statement walk, which would catch a void call
/// (`mu.Lock();`) or any other discarded result.
const clang::CallExpr *judgeableCallIn(clang::ASTContext &Context,
                                        const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Call = clang::dyn_cast<clang::CallExpr>(E);
  if (!Call)
    return nullptr;
  if (!isJudgeableCallee(Context, Call->getDirectCallee()))
    return nullptr;
  return Call;
}

/// One RecursiveASTVisitor collecting every CONSUMED call site this
/// unit is in the business of judging — visiting the CONSUMING
/// construct directly (a return, a declaration's own initializer, an
/// arithmetic/comparison operand) rather than every CallExpr blindly,
/// so a void call, a discarded call-expression statement, or a call
/// whose result feeds a construct this unit does not model (a
/// constructor argument, a function argument, a member-call receiver)
/// is never even visited — those are silent by omission, the same
/// "not this unit's construct at all" floor NullDereference.cpp's own
/// this-rooted exclusion states.
class CallCollector : public clang::RecursiveASTVisitor<CallCollector> {
public:
  explicit CallCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitReturnStmt(clang::ReturnStmt *Return) {
    if (!Return->getRetValue())
      return true;
    collect(Return->getRetValue());
    return true;
  }

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (Var->hasInit())
      collect(Var->getInit());
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    // Consumption positions only: arithmetic (the result feeds a
    // further computation), comparison (the result is tested), and
    // plain assignment (the result is stored) — a call as the LHS of
    // an assignment is never this shape (assigning INTO a call result
    // is not well-formed C++ for a plain function call), so only the
    // RHS is probed there.
    if (BO->isAdditiveOp() || BO->isMultiplicativeOp() ||
        BO->isComparisonOp()) {
      collect(BO->getLHS());
      collect(BO->getRHS());
    } else if (BO->getOpcode() == clang::BO_Assign) {
      collect(BO->getRHS());
    }
    return true;
  }

  std::vector<CallFound> Calls;

private:
  void collect(const clang::Expr *E) {
    if (const clang::CallExpr *Call = judgeableCallIn(Context, E))
      Calls.push_back({Call, Call->getDirectCallee()});
  }

  clang::ASTContext &Context;
};

} // namespace

void checkCallResultWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  clang::ASTContext &Context = Function->getASTContext();
  const auto *CallerBody =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!CallerBody)
    return;

  CallCollector Collector(Context);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));

  for (const CallFound &Found : Collector.Calls) {
    // The DISPATCH seam for this reader's own answer about Found's call,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per call
    // rather than per function, since without a span open declineSpan
    // writes onto no span at all — every Report below then reported an
    // undetermined whose trace carried no declined span, a reported
    // undetermined always naming a blocking construct that this span is
    // where it gets written down.
    SpanScope Span("call-result-window", Found.Call);
    clang::SourceLocation Loc = Found.Call->getBeginLoc();

    const clang::Expr *ReturnExpr = singleReturnExprOf(Found.Callee->getBody());
    if (!ReturnExpr) {
      // The single-return floor declined (a guarded if with more than
      // one top-level return, e.g. clamp_to_age's `if (x < 0) return 0;
      // if (x > 150) return 150; return x;`) — the SAME multi-return
      // hull callResultWindowThroughCallee already falls to for its own
      // caller (DeclaredJudgment.cpp's guarded-function-pointer path)
      // is tried here too, argument-independent (multiReturnWindowOf
      // reads the callee's OWN body-derived contract, not this call
      // site's arguments) — a callee whose every return resolves this
      // way owes no diagnostic at all, the same determined-and-silent
      // shape the single-return path below already takes.
      if (std::optional<SignedWindow> Hull =
              multiReturnWindowOf(Context, Found.Callee)) {
        Span.answered(declared_judgment::windowSpelling(*Hull));
        recordRefinedWindow(Found.Call->getSourceRange(), *Hull,
                            Found.Callee->getReturnType().getAsString());
        continue;
      }
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "call-callee-body-not-single-return",
                     Found.Call, Found.Call,
                     "the callee's body is not exactly one top-level "
                     "return statement")));
      continue;
    }

    // Every callee parameter must be a fixed-width signed integer, and
    // every argument at THIS call site must read a window (an integer
    // literal, a signed ParmVarDecl of the CALLER, or a local VarDecl
    // localVarWindowAtUse can derive in the CALLER's own body).
    std::unordered_map<const clang::ParmVarDecl *, SignedWindow> Args;
    bool EveryArgDerived = true;
    bool EveryParamInteger = true;
    for (unsigned I = 0; I < Found.Callee->getNumParams() &&
                          I < Found.Call->getNumArgs();
         ++I) {
      const clang::ParmVarDecl *Param = Found.Callee->getParamDecl(I);
      if (!signedIntegerWindow(Context, Param->getType())) {
        EveryParamInteger = false;
        break;
      }
      const clang::Expr *Arg = Found.Call->getArg(I)->IgnoreParenImpCasts();
      // An omitted argument at the call site — `grow()` calling
      // `int32_t grow(int32_t age = 18)` — surfaces here as a
      // CXXDefaultArgExpr wrapping the PARAMETER's own default-argument
      // expression ([dcl.fct.default]); reading THROUGH it to that
      // default expression is the same "read the value a set rides on"
      // shape every other argument shape below already takes, restated
      // for the one position the call site itself never spells.
      if (const auto *DefaultArg =
              clang::dyn_cast<clang::CXXDefaultArgExpr>(Arg))
        Arg = DefaultArg->getExpr()->IgnoreParenImpCasts();

      std::optional<SignedWindow> ArgWindow;
      if (std::optional<int64_t> Literal = integerLiteralValue(Arg)) {
        ArgWindow = SignedWindow{*Literal, *Literal};
      } else if (const clang::ParmVarDecl *CallerParam = signedParam(Arg)) {
        // Guard-narrowed at this call site first, the declared range
        // only when no guard states anything — the same order
        // PlainArgumentWindow below takes.
        ArgWindow = guardedVariableWindowAtUse(*CallerParam, *CallerBody, Loc);
        if (!ArgWindow)
          ArgWindow = signedIntegerWindow(Context, CallerParam->getType());
      } else if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Arg)) {
        if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
          if (Var->isLocalVarDecl()) {
            ArgWindow = localVarWindowAtUse(Context, *CallerBody, *Var, Loc);
            if (!ArgWindow)
              ArgWindow = guardedVariableWindowAtUse(*Var, *CallerBody, Loc);
          }
        }
      }
      if (!ArgWindow) {
        EveryArgDerived = false;
        break;
      }
      Args.emplace(Param, *ArgWindow);
    }

    if (!EveryParamInteger) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "call-callee-parameter-not-integer-window",
                     Found.Call, Found.Call,
                     "a callee parameter is not a fixed-width signed "
                     "integer type")));
      continue;
    }
    if (!EveryArgDerived) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "call-argument-window-not-derived", Found.Call,
                     Found.Call,
                     "an argument at this call site is not an integer "
                     "literal, a signed parameter, or a straight-line "
                     "local with a derivable window")));
      continue;
    }

    std::optional<SignedWindow> ResultWindow = substitute(ReturnExpr, Args);
    if (!ResultWindow) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "call-return-expression-not-summarized",
                     Found.Call, Found.Call,
                     "the callee's return expression is wider than a bare "
                     "parameter or one +/- application")));
      continue;
    }

    Span.answered(declared_judgment::windowSpelling(*ResultWindow));
    recordRefinedWindow(Found.Call->getSourceRange(), *ResultWindow,
                        Found.Callee->getReturnType().getAsString());
  }
}

std::optional<SignedWindow> callResultWindowThroughCallee(
    clang::ASTContext &Context, const clang::FunctionDecl *Callee,
    const clang::CallExpr *Call,
    const std::function<std::optional<SignedWindow>(const clang::Expr *)>
        &ArgumentWindow) {
  if (!Callee || !Callee->hasBody())
    return std::nullopt;
  // A SYSTEM-HEADER body is not this unit's construct — the SAME
  // boundary isJudgeableCallee above already draws for the collection
  // side, drawn here too because this reader is what the DERIVATION
  // side (assignedValueWindow's own call arm, DeclaredJudgment's
  // transferCall) reaches.
  //
  // hasBody() is true for every std:: template clang instantiates, so
  // without this test the readers below walk libc++'s own internals.
  // `std::accumulate(v.begin(), v.end(), 0)` is exactly that: its body
  // is a loop over `__init` ending in `return __init;`, which
  // singleReturnExprOf declines and multiReturnWindowOf then reads as a
  // returned LOCAL — whose window guardedVariableWindowAtUse seeds at
  // the DECLARED TYPE's full range and narrows by nothing, since no
  // guard in libc++'s loop bounds it. That full int range is the return
  // TYPE, not the value's flowing set, and it reached the sink as
  // though it were derived — A7.xfer.reduce's own three `Age{total}`
  // sinks, all three firing [-2147483648, 2147483647] against Age's
  // [0, 150].
  //
  // The honest set for such a call is what the ALGORITHM's own clause
  // states over the construction it was handed ([accumulate]'s fold,
  // which TransferOps.cpp's own accumulate arm computes). Declining
  // here lets the caller's ladder continue to that reader instead of
  // stopping at a window this unit never derived. A call no model
  // answers is left undetermined, naming the call — never served its
  // return type.
  if (Context.getSourceManager().isInSystemHeader(
          Callee->getBody()->getBeginLoc()))
    return std::nullopt;
  const clang::Expr *ReturnExpr = singleReturnExprOf(Callee->getBody());
  if (!ReturnExpr)
    // A callee whose body is exactly one guard plus one throw plus one
    // trailing return (A10.xfer.throwset's own `maybe_throw`,
    // [except.throw]: the thrown branch contributes nothing to the
    // returned value) still has exactly ONE value-producing exit, so
    // THIS call site's own argument windows substitute into it the
    // identical way the plain single-return shape above does — tried
    // before falling to multiReturnWindowOf's own argument-INDEPENDENT
    // hull, since a throw/return body still has a single expression
    // tree to substitute into, unlike a genuine multi-return callee.
    ReturnExpr = nonThrowingSingleReturnExprOf(Callee->getBody());
  if (!ReturnExpr) {
    // A callee whose body is not either single-value-producing-exit
    // shape above (a guarded if with more than one top-level return,
    // e.g. `if (x >= 0 && x <= 150) { return x; } return 0;`) still
    // owes a window — Callee's OWN hull over every one of its own
    // returns (multiReturnWindowOf), read under each return's own
    // dominating guard and independent of THIS call's own argument
    // (there is no single expression left to substitute a call-site
    // argument into once more than one return exists).
    return multiReturnWindowOf(Context, Callee);
  }
  std::unordered_map<const clang::ParmVarDecl *, SignedWindow> Args;
  for (unsigned I = 0;
       I < Callee->getNumParams() && I < Call->getNumArgs(); ++I) {
    const clang::ParmVarDecl *Param = Callee->getParamDecl(I);
    if (!signedIntegerWindow(Context, Param->getType()))
      return std::nullopt;
    const clang::Expr *Arg = Call->getArg(I)->IgnoreParenImpCasts();
    if (const auto *DefaultArg = clang::dyn_cast<clang::CXXDefaultArgExpr>(Arg))
      Arg = DefaultArg->getExpr()->IgnoreParenImpCasts();
    std::optional<SignedWindow> ArgWindow = ArgumentWindow(Arg);
    if (!ArgWindow)
      return std::nullopt;
    Args.emplace(Param, *ArgWindow);
  }
  return substitute(ReturnExpr, Args);
}

std::optional<SignedWindow>
callResultWindowOf(clang::ASTContext &Context, const clang::CallExpr *Call,
                   const clang::CompoundStmt *CallerBody) {
  // This unit's own plain argument reader: a literal, a signed
  // ParmVarDecl read at its full DECLARED-TYPE window (no enclosing
  // guard applied — a caller that has its own guard-narrowed reading,
  // e.g. DeclaredJudgment.cpp's operandWindow, calls
  // callResultWindowThroughCallee directly with THAT reader instead),
  // or a local VarDecl localVarWindowAtUse can read.
  auto PlainArgumentWindow =
      [&](const clang::Expr *Arg) -> std::optional<SignedWindow> {
    if (std::optional<int64_t> Literal = integerLiteralValue(Arg))
      return SignedWindow{*Literal, *Literal};
    if (const clang::ParmVarDecl *CallerParam = signedParam(Arg)) {
      // The guards enclosing THIS call state the argument's window here
      // — `if (n >= 0 && n <= 9) { ... add_one(n) ... }` passes [0, 9],
      // not int32_t's full range. Reading the declared type alone threw
      // away the very fact the call site's own guard establishes, which
      // is the fact every A10 row is built on.
      if (CallerBody)
        if (std::optional<SignedWindow> Guarded = guardedVariableWindowAtUse(
                *CallerParam, *CallerBody, Call->getBeginLoc()))
          return Guarded;
      return signedIntegerWindow(Context, CallerParam->getType());
    }
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Arg)) {
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        if (Var->isLocalVarDecl() && CallerBody) {
          if (std::optional<SignedWindow> Origin = localVarWindowAtUse(
                  Context, *CallerBody, *Var, Call->getBeginLoc()))
            return Origin;
          return guardedVariableWindowAtUse(*Var, *CallerBody,
                                            Call->getBeginLoc());
        }
    }
    return std::nullopt;
  };
  return callResultWindowThroughCallee(Context, Call->getDirectCallee(), Call,
                                       PlainArgumentWindow);
}

namespace {

/// True when no declaration in Callee's own redeclaration chain carries
/// a body — the same whole-chain test ExternalModule.cpp's own
/// noRedeclarationHasABody applies (a function merely forward-declared
/// so far in THIS translation unit, but defined later in the same TU,
/// is not bodiless; only walking every redecl answers that correctly).
bool noBodyAnywhereInTU(const clang::FunctionDecl *Callee) {
  for (const clang::FunctionDecl *Redecl : Callee->redecls()) {
    if (Redecl->hasBody())
      return false;
  }
  return true;
}

} // namespace

std::optional<BodilessReturnWindow>
bodilessDeclaredReturnWindow(clang::ASTContext &Context,
                             const clang::CallExpr *Call) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || !noBodyAnywhereInTU(Callee))
    return std::nullopt;

  clang::QualType ReturnType = Callee->getReturnType();
  // A return type carrying its OWN rfl::Validator wrapper is a
  // narrower declared set than "the type's full range" — that is a
  // different (refined) construction site, left to DeclaredJudgment's
  // own Validator-reading judges rather than widened past here.
  if (readDeclaredValidator(Context, ReturnType, Call->getSourceRange()))
    return std::nullopt;

  std::optional<SignedWindow> Window = signedIntegerWindow(Context, ReturnType);
  if (!Window)
    return std::nullopt;

  return BodilessReturnWindow{*Window, ReturnType.getAsString()};
}

std::optional<SignedWindow>
declaredValidatorReturnWindow(clang::ASTContext &Context,
                              const clang::CallExpr *Call) {
  // [expr.call]: a call expression's own type IS its callee's return
  // type — read directly off Call, no callee resolution needed, so
  // this reads identically whether Call is a direct call to a
  // FunctionDecl or an indirect call through a function-pointer VALUE
  // (`fp(x)` where fp is a ParmVarDecl/VarDecl of function-pointer
  // type has type Age exactly the way `Age f(int32_t)` called directly
  // would).
  clang::QualType ReturnType = Call->getType();
  std::optional<DeclaredRefinement> Declared =
      readDeclaredValidator(Context, ReturnType, Call->getSourceRange());
  if (!Declared)
    return std::nullopt;
  if (Declared->UnderlyingType.isNull() ||
      !Declared->UnderlyingType->isIntegerType())
    return std::nullopt;
  return declaredNumericWindow(Context, Declared->UnderlyingType,
                               Declared->Constraints);
}

} // namespace clang::tidy::refined
