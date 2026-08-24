//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "SignedOverflow.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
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

/// One operand's window, read by trying signedParam first (a bare
/// fixed-width signed integer parameter — the shape d-ub-axis.cpp's
/// unguarded_sum row states, now narrowed by any guard that DOMINATES
/// this use via guardedParamWindowAtUse: an unguarded parameter still
/// reads its full declared-type window, exactly as before, but a
/// guarded one now reads the guard-narrowed window instead of the
/// window's undiscovered tighter bound) and, when that declines, trying
/// localVarWindowAtUse (a local VarDecl narrowed by its own
/// declaration/assignments — a-plain-types.cpp's narrow_sum row's own
/// shape: `b` seeded at 0, joined with the guarded reassignment to 1).
/// Both readers land in the same SignedWindow shape, so the caller
/// (derivedSumWindow) never knows or cares which one answered — one
/// sum path, two ways to reach an operand's window.
std::optional<SignedWindow> operandWindow(clang::ASTContext &Context,
                                           const clang::CompoundStmt &Body,
                                           const clang::Expr *Operand) {
  if (const clang::ParmVarDecl *Param = signedParam(Operand))
    return guardedParamWindowAtUse(*Param, Body, Operand->getExprLoc());

  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Operand->IgnoreParenImpCasts());
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl())
    return std::nullopt;
  return localVarWindowAtUse(Context, Body, *Var, Ref->getBeginLoc());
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
/// whose BOTH operands are either a fixed-width signed integer
/// ParmVarDecl (signedParam) or a fixed-width signed integer local
/// VarDecl whose window localVarWindowAtUse derives — the union of
/// the two operand shapes d-ub-axis.cpp's unguarded_sum and
/// a-plain-types.cpp's narrow_sum rows each state. Declines (skips
/// the addition) wherever either operand is neither: a call result,
/// a field access, a loop-carried or address-taken local, or any
/// other shape neither reader answers.
class AdditionCollector : public clang::RecursiveASTVisitor<AdditionCollector> {
public:
  struct Found {
    const clang::BinaryOperator *Addition;
    SignedWindow LHSWindow;
    SignedWindow RHSWindow;
    SignedWindow ResultWindow;
  };

  AdditionCollector(clang::ASTContext &Context, const clang::CompoundStmt &Body)
      : Context(Context), Body(Body) {}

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

    Additions.push_back({BO, *LHSWindow, *RHSWindow, *ResultWindow});
    return true;
  }

  std::vector<Found> Additions;

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt &Body;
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
    SignedWindow Derived = derivedSumWindow(Found.LHSWindow, Found.RHSWindow);
    if (fitsInsideResultWindow(Derived, Found.ResultWindow)) {
      // The sum's derived window is the determined fact: the addition
      // is confirmed defined AND its own value is bounded tighter than
      // the plain result type window whenever the operands' windows
      // are themselves narrower than their full types — Derived is
      // that tighter interval, exactly representable as a SignedWindow.
      recordRefinedWindow(Found.Addition->getSourceRange(), Derived,
                          Found.Addition->getType().getAsString());
      continue;
    }

    clang::SourceLocation Loc = Found.Addition->getBeginLoc();
    Report(Loc,
           "undetermined: signed-overflow-on-addition (the operands' "
           "windows admit a sum outside the result type's window)");
  }
}

} // namespace clang::tidy::refined
