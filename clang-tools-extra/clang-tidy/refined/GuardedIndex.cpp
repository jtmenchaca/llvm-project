//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "GuardedIndex.h"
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

/// Peels an ArraySubscriptExpr's base down to a DeclRefExpr naming a
/// local VarDecl of ConstantArrayType, or nullptr — the array-side
/// analogue of signedParam (WindowNarrowing.h), restricted to the
/// fixed-size-local-array shape d-ub-axis.cpp's unguarded_index row
/// states.
const clang::ConstantArrayType *localConstantArray(const clang::Expr *Base) {
  Base = Base->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Base);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl())
    return nullptr;
  return Var->getASTContext().getAsConstantArrayType(Var->getType());
}

/// The array's own valid indexable window, [0, size-1] — a
/// ConstantArrayType's size fits in int64 for every fixed-size local
/// array the fixture states, so this needs no width guard beyond the
/// zero-extend getZExtValue already does.
SignedWindow arrayIndexWindow(const clang::ConstantArrayType &ArrayType) {
  int64_t Size = static_cast<int64_t>(ArrayType.getZExtSize());
  return SignedWindow{0, Size - 1};
}

/// True when Narrowed fits entirely inside Valid — the out-of-bounds
/// axis's definedness premise, read as the same "is this window inside
/// that one" subset question GuardedDivide.cpp asks (there, as
/// disjointness against {0}; here, as containment inside [0, size-1]).
bool fitsInsideArrayWindow(const SignedWindow &Narrowed,
                           const SignedWindow &Valid) {
  return Narrowed.Lo >= Valid.Lo && Narrowed.Hi <= Valid.Hi;
}

/// One RecursiveASTVisitor collecting every ArraySubscriptExpr whose
/// base is a local fixed-size array and whose index names a
/// fixed-width signed integer ParmVarDecl, alongside the conditions of
/// every enclosing `if` whose THEN-branch contains the subscript —
/// the same ActiveConditions tracking DivisionCollector
/// (GuardedDivide.cpp) uses, so a guard like `if (index >= 0 && index
/// <= 3)` narrows the index's window before the containment check.
class IndexCollector : public clang::RecursiveASTVisitor<IndexCollector> {
public:
  struct Found {
    const clang::ArraySubscriptExpr *Subscript;
    const clang::ParmVarDecl *Index;
    SignedWindow IndexWindow;
    SignedWindow ArrayWindow;
    std::vector<const clang::Expr *> EnclosingConditions;
  };

  explicit IndexCollector(clang::ASTContext &Context) : Context(Context) {}

  /// Tracks the then-branch conditions on the way down, mirroring
  /// DivisionCollector::TraverseIfStmt exactly: the else-branch is
  /// walked without the condition, since the condition is FALSE there.
  bool TraverseIfStmt(clang::IfStmt *If) {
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

  bool VisitArraySubscriptExpr(clang::ArraySubscriptExpr *Sub) {
    const clang::ConstantArrayType *ArrayType =
        localConstantArray(Sub->getBase());
    if (!ArrayType)
      return true;

    const clang::ParmVarDecl *Index = signedParam(Sub->getIdx());
    if (!Index)
      return true;
    std::optional<SignedWindow> IndexWindow =
        signedIntegerWindow(Context, Index->getType());
    if (!IndexWindow)
      return true;

    Indices.push_back({Sub, Index, *IndexWindow, arrayIndexWindow(*ArrayType),
                        ActiveConditions});
    return true;
  }

  std::vector<Found> Indices;

private:
  clang::ASTContext &Context;
  std::vector<const clang::Expr *> ActiveConditions;
};

} // namespace

void checkGuardedIndices(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  IndexCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const IndexCollector::Found &Found : Collector.Indices) {
    SignedWindow Narrowed = Found.IndexWindow;
    for (const clang::Expr *Cond : Found.EnclosingConditions)
      narrowWindowByCondition(Cond, Found.Index, Narrowed);

    if (fitsInsideArrayWindow(Narrowed, Found.ArrayWindow)) {
      // The narrowed index window is the determined fact: the subscript
      // is confirmed in-bounds, and Narrowed IS the index's own bounded
      // range at this site — the same interval fitsInsideArrayWindow
      // just confirmed sits inside [0, size-1].
      recordRefinedWindow(Found.Index->getSourceRange(), Narrowed,
                          Found.Index->getType().getAsString());
      continue;
    }

    clang::SourceLocation Loc = Found.Subscript->getBeginLoc();
    Report(Loc,
           "undetermined: out-of-bounds-array-index (the index's window "
           "is not a subset of the array's valid range)");
  }
}

} // namespace clang::tidy::refined
