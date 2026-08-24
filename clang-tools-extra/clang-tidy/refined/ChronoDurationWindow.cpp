//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "ChronoDurationWindow.h"
#include "DeclNames.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {

namespace {

/// True when T's own canonical spelling names std::chrono::duration
/// (every named alias — seconds, milliseconds, ... — is this same
/// template, so the string-based check StringIndexBounds.cpp already
/// uses for std::string reads every alias identically once the
/// canonical type is spelled out).
bool isChronoDuration(clang::QualType T) {
  return T.getCanonicalType().getUnqualifiedType().getAsString().find(
             "duration<") != std::string::npos;
}

/// One RecursiveASTVisitor tracking, per function body, every local
/// `std::chrono::duration` VarDecl's own constructor argument (a
/// literal window when recognized, std::nullopt when not — arithmetic
/// or an unrecognized source), and reporting each `.count()` call
/// against that window.
class ChronoDurationCollector
    : public clang::RecursiveASTVisitor<ChronoDurationCollector> {
public:
  explicit ChronoDurationCollector(
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Report(Report) {}

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->isLocalVarDecl() || !Var->hasInit() ||
        !isChronoDuration(Var->getType()))
      return true;

    const clang::Expr *Init = Var->getInit()->IgnoreParenImpCasts();

    // `std::chrono::seconds total = a + b;` copy-initializes `total`
    // from `a + b`'s own RESULT — a chrono::duration is a class type,
    // so `+` between two durations is an OVERLOADED operator lowering
    // to a CXXOperatorCallExpr, never a plain clang::BinaryOperator
    // (BinaryOperator is only ever produced for a BUILT-IN operator on
    // scalar/pointer operands per [expr.arith.conv]'s own scope — a
    // class-typed operand always routes through operator overload
    // resolution instead). The copy/move-construction from that
    // CXXOperatorCallExpr's own prvalue result is ALSO wrapped in its
    // own CXXConstructExpr (the same single-argument converting-
    // construction shape a literal argument takes) — so arithmetic
    // detection must run BEFORE unwrapping a CXXConstructExpr's own
    // single argument, checking that unwrapped argument for the
    // CXXOperatorCallExpr shape rather than assuming it is always a
    // plain literal. The earlier revision of this reader checked
    // BinaryOperator in an `else if` AFTER the CXXConstructExpr
    // unwrap, which (a) never matched an overloaded duration `+` at
    // all (BinaryOperator never represents one) and (b) even if it
    // had, ran too late — a CXXConstructExpr-wrapped arithmetic
    // expression fell through to the "not a literal" bucket instead
    // of the arithmetic one.
    const clang::Expr *Candidate = Init;
    if (const auto *Construct =
            clang::dyn_cast<clang::CXXConstructExpr>(Candidate)) {
      if (Construct->getNumArgs() == 1)
        Candidate = Construct->getArg(0)->IgnoreParenImpCasts();
    }

    bool IsArithmetic = false;
    if (const auto *OpCall =
            clang::dyn_cast<clang::CXXOperatorCallExpr>(Candidate)) {
      clang::OverloadedOperatorKind Op = OpCall->getOperator();
      if ((Op == clang::OO_Plus || Op == clang::OO_Minus) &&
          OpCall->getNumArgs() == 2 &&
          isChronoDuration(OpCall->getArg(0)->getType()) &&
          isChronoDuration(OpCall->getArg(1)->getType()))
        IsArithmetic = true;
    } else if (const auto *BO =
                   clang::dyn_cast<clang::BinaryOperator>(Candidate)) {
      // Kept for a hypothetical built-in-operator shape this unit's
      // own recognition might meet on a different standard library;
      // libc++/libstdc++'s own chrono::duration always routes through
      // CXXOperatorCallExpr above, per this function's own comment.
      if (BO->isAdditiveOp() && isChronoDuration(BO->getLHS()->getType()) &&
          isChronoDuration(BO->getRHS()->getType()))
        IsArithmetic = true;
    }

    if (IsArithmetic) {
      Windows[Var] = std::nullopt;
      ArithmeticSource.insert(Var);
      return true;
    }

    Windows[Var] = integerLiteralValue(Candidate);
    return true;
  }

  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *Call) {
    const auto *Method = Call->getMethodDecl();
    if (!Method || simpleName(Method) != "count")
      return true;
    const clang::Expr *Base = Call->getImplicitObjectArgument();
    if (!Base || !isChronoDuration(Base->getType()))
      return true;
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(Base->IgnoreParenImpCasts());
    if (!Ref)
      return true;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    auto It = Var ? Windows.find(Var) : Windows.end();
    if (It == Windows.end())
      return true;

    if (It->second) {
      // The determined path: count() returns rep_ exactly
      // ([time.duration.observer]) — a singleton window.
      recordRefinedWindow(Call->getSourceRange(),
                          SignedWindow{*It->second, *It->second},
                          Var->getType().getAsString());
      return true;
    }

    if (ArithmeticSource.contains(Var)) {
      Report(Call->getBeginLoc(),
             "undetermined: chrono-duration-arithmetic-not-derived (the "
             "duration's own value came from +/- between two durations)");
    } else {
      Report(Call->getBeginLoc(),
             "undetermined: chrono-duration-source-not-literal (the "
             "constructor argument is not an integer literal)");
    }
    return true;
  }

private:
  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
  llvm::DenseMap<const clang::VarDecl *, std::optional<int64_t>> Windows;
  llvm::DenseSet<const clang::VarDecl *> ArithmeticSource;
};

} // namespace

void checkChronoDurationWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  ChronoDurationCollector Collector(Report);
  Collector.TraverseStmt(Function->getBody());
}

} // namespace clang::tidy::refined
