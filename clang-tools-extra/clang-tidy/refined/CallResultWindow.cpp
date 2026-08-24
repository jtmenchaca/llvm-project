//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "CallResultWindow.h"
#include "Arithmetic.h"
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
    if (Bin->getOpcode() != clang::BO_Add && Bin->getOpcode() != clang::BO_Sub)
      return std::nullopt;
    std::optional<SignedWindow> LHS = substitute(Bin->getLHS(), Args);
    std::optional<SignedWindow> RHS = substitute(Bin->getRHS(), Args);
    if (!LHS || !RHS)
      return std::nullopt;
    return Bin->getOpcode() == clang::BO_Add
               ? mathematicalSumWindow(*LHS, *RHS)
               : mathematicalDifferenceWindow(*LHS, *RHS);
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
    clang::SourceLocation Loc = Found.Call->getBeginLoc();

    const clang::Expr *ReturnExpr = singleReturnExprOf(Found.Callee->getBody());
    if (!ReturnExpr) {
      Report(Loc, "undetermined: call-callee-body-not-single-return (the "
                  "callee's body is not exactly one top-level return "
                  "statement)");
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
        ArgWindow = signedIntegerWindow(Context, CallerParam->getType());
      } else if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Arg)) {
        if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
          if (Var->isLocalVarDecl())
            ArgWindow = localVarWindowAtUse(Context, *CallerBody, *Var, Loc);
        }
      }
      if (!ArgWindow) {
        EveryArgDerived = false;
        break;
      }
      Args.emplace(Param, *ArgWindow);
    }

    if (!EveryParamInteger) {
      Report(Loc, "undetermined: call-callee-parameter-not-integer-window "
                  "(a callee parameter is not a fixed-width signed integer "
                  "type)");
      continue;
    }
    if (!EveryArgDerived) {
      Report(Loc, "undetermined: call-argument-window-not-derived (an "
                  "argument at this call site is not an integer literal, a "
                  "signed parameter, or a straight-line local with a "
                  "derivable window)");
      continue;
    }

    std::optional<SignedWindow> ResultWindow = substitute(ReturnExpr, Args);
    if (!ResultWindow) {
      Report(Loc, "undetermined: call-return-expression-not-summarized "
                  "(the callee's return expression is wider than a bare "
                  "parameter or one +/- application)");
      continue;
    }

    recordRefinedWindow(Found.Call->getSourceRange(), *ResultWindow,
                        Found.Callee->getReturnType().getAsString());
  }
}

std::optional<SignedWindow>
callResultWindowOf(clang::ASTContext &Context, const clang::CallExpr *Call,
                   const clang::CompoundStmt *CallerBody) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || !Callee->hasBody())
    return std::nullopt;
  const clang::Expr *ReturnExpr = singleReturnExprOf(Callee->getBody());
  if (!ReturnExpr)
    return std::nullopt;
  std::unordered_map<const clang::ParmVarDecl *, SignedWindow> Args;
  for (unsigned I = 0;
       I < Callee->getNumParams() && I < Call->getNumArgs(); ++I) {
    const clang::ParmVarDecl *Param = Callee->getParamDecl(I);
    if (!signedIntegerWindow(Context, Param->getType()))
      return std::nullopt;
    const clang::Expr *Arg = Call->getArg(I)->IgnoreParenImpCasts();
    if (const auto *DefaultArg = clang::dyn_cast<clang::CXXDefaultArgExpr>(Arg))
      Arg = DefaultArg->getExpr()->IgnoreParenImpCasts();
    std::optional<SignedWindow> ArgWindow;
    if (std::optional<int64_t> Literal = integerLiteralValue(Arg)) {
      ArgWindow = SignedWindow{*Literal, *Literal};
    } else if (const clang::ParmVarDecl *CallerParam = signedParam(Arg)) {
      ArgWindow = signedIntegerWindow(Context, CallerParam->getType());
    } else if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Arg)) {
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        if (Var->isLocalVarDecl() && CallerBody)
          ArgWindow = localVarWindowAtUse(Context, *CallerBody, *Var,
                                          Call->getBeginLoc());
    }
    if (!ArgWindow)
      return std::nullopt;
    Args.emplace(Param, *ArgWindow);
  }
  return substitute(ReturnExpr, Args);
}

} // namespace clang::tidy::refined
