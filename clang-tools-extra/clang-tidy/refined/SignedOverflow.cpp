//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "SignedOverflow.h"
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

/// One RecursiveASTVisitor collecting every BinaryOperator(BO_Add)
/// whose BOTH operands name fixed-width signed integer ParmVarDecls.
class AdditionCollector : public clang::RecursiveASTVisitor<AdditionCollector> {
public:
  struct Found {
    const clang::BinaryOperator *Addition;
    SignedWindow LHSWindow;
    SignedWindow RHSWindow;
    SignedWindow ResultWindow;
  };

  explicit AdditionCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Add)
      return true;

    const clang::ParmVarDecl *LHSParam = signedParam(BO->getLHS());
    const clang::ParmVarDecl *RHSParam = signedParam(BO->getRHS());
    if (!LHSParam || !RHSParam)
      return true;

    std::optional<SignedWindow> LHSWindow =
        signedIntegerWindow(Context, LHSParam->getType());
    std::optional<SignedWindow> RHSWindow =
        signedIntegerWindow(Context, RHSParam->getType());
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
    if (Context.getIntWidth(LHSParam->getType().getCanonicalType()) > 32 ||
        Context.getIntWidth(RHSParam->getType().getCanonicalType()) > 32)
      return true;

    Additions.push_back({BO, *LHSWindow, *RHSWindow, *ResultWindow});
    return true;
  }

  std::vector<Found> Additions;

private:
  clang::ASTContext &Context;
};

} // namespace

void checkSignedOverflows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  AdditionCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const AdditionCollector::Found &Found : Collector.Additions) {
    SignedWindow Derived = derivedSumWindow(Found.LHSWindow, Found.RHSWindow);
    if (fitsInsideResultWindow(Derived, Found.ResultWindow))
      continue;

    clang::SourceLocation Loc = Found.Addition->getBeginLoc();
    Report(Loc,
           "undetermined: signed-overflow-on-addition (the operands' "
           "windows admit a sum outside the result type's window)");
  }
}

} // namespace clang::tidy::refined
