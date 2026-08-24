//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "CompoundAssignmentWindow.h"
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

namespace clang::tidy::refined {

// foldCompoundStep (the +=/-=/*= single-literal-step fold) moved to this
// header's own declaration — CompoundAssignmentWindow.h — so
// DeclaredJudgment.cpp's flowingWindow can fold a parameter's own
// straight-line compound assignment through the SAME arithmetic this
// unit already runs for a local, rather than a second implementation of
// [expr.assign]'s table.
std::optional<SignedWindow> foldCompoundStep(clang::BinaryOperatorKind Opcode,
                                              const SignedWindow &Current,
                                              int64_t Literal) {
  switch (Opcode) {
  case clang::BO_AddAssign:
    return SignedWindow{Current.Lo + Literal, Current.Hi + Literal};
  case clang::BO_SubAssign:
    return SignedWindow{Current.Lo - Literal, Current.Hi - Literal};
  case clang::BO_MulAssign: {
    int64_t Corners[4] = {Current.Lo * Literal, Current.Hi * Literal,
                          Current.Lo * Literal, Current.Hi * Literal};
    int64_t Lo = Corners[0], Hi = Corners[0];
    for (int64_t Corner : Corners) {
      Lo = std::min(Lo, Corner);
      Hi = std::max(Hi, Corner);
    }
    return SignedWindow{Lo, Hi};
  }
  default:
    return std::nullopt;
  }
}

// mentionsCompoundAssignmentOn (the "does S mutate Var anywhere inside
// it" test both this unit's own if/loop carve-outs use) moved to this
// header's own declaration — CompoundAssignmentWindow.h — so
// DeclaredJudgment.cpp's flowingWindow can share the identical test for
// its own parameter-compound-assignment fold's if/loop carve-outs.
bool mentionsCompoundAssignmentOn(const clang::VarDecl &Var,
                                  const clang::Stmt *S) {
  class NestedMutationFinder
      : public clang::RecursiveASTVisitor<NestedMutationFinder> {
  public:
    explicit NestedMutationFinder(const clang::VarDecl &Var) : Var(Var) {}
    bool VisitCompoundAssignOperator(clang::CompoundAssignOperator *CAO) {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          CAO->getLHS()->IgnoreParenImpCasts());
      if (Ref && Ref->getDecl() == &Var)
        Found = true;
      return true;
    }
    const clang::VarDecl &Var;
    bool Found = false;
  };
  NestedMutationFinder Finder(Var);
  Finder.TraverseStmt(const_cast<clang::Stmt *>(S));
  return Finder.Found;
}

namespace {

/// True when Derived fits entirely inside the local's own declared type
/// window — the same fits/doesn't-fit shape SignedOverflow.cpp's
/// fitsInsideResultWindow reads, renamed locally to avoid an
/// unnecessary cross-TU symbol.
bool fitsInsideDeclaredWindow(const SignedWindow &Derived,
                              const SignedWindow &Declared) {
  return Derived.Lo >= Declared.Lo && Derived.Hi <= Declared.Hi;
}

/// The value V wraps to modulo 2^Width, read into [0, 2^Width-1] —
/// [basic.fundamental]p2's own unsigned-arithmetic law ("the result is
/// the unique value of the result type that is congruent to the exact
/// result modulo 2^n"), restated here as a plain reduction since Width
/// is at most 63 (signedIntegerWindow's own unsigned ceiling) so
/// 2^Width fits an int64 divisor exactly.
int64_t wrapUnsigned(int64_t V, unsigned Width) {
  int64_t Modulus = int64_t(1) << Width;
  int64_t Wrapped = V % Modulus;
  if (Wrapped < 0)
    Wrapped += Modulus;
  return Wrapped;
}

/// Folded's own window wrapped modulo 2^Width — E1.wrap.cpp's own
/// uint8_wraps_on_overflow row: `uint8_t x = 255; x += 1;` folds to the
/// mathematical [256, 256], which escapes [0, 255] the same way a
/// signed step would, EXCEPT [basic.fundamental]p2 makes this a
/// DEFINED wraparound for an unsigned type, not UB — the folded value
/// is simply read modulo 2^Width rather than refused. Sound only when
/// Folded's own Lo and Hi wrap to the SAME copy of the modulus (both
/// endpoints land in one contiguous [k*2^Width, (k+1)*2^Width) band):
/// a folded window spanning MORE than one full period (or straddling a
/// period boundary without covering it entirely) wraps to two disjoint
/// arcs, not one interval a SignedWindow can state — std::nullopt then,
/// the same "not one window" decline this file's own switch-arm
/// default-narrowing (DeclaredJudgment.cpp) takes for an interior
/// exclusion.
std::optional<SignedWindow> wrapIntoUnsignedWindow(const SignedWindow &Folded,
                                                    unsigned Width) {
  int64_t Modulus = int64_t(1) << Width;
  int64_t LoPeriod =
      Folded.Lo >= 0 ? Folded.Lo / Modulus : -((-Folded.Lo - 1) / Modulus) - 1;
  int64_t HiPeriod =
      Folded.Hi >= 0 ? Folded.Hi / Modulus : -((-Folded.Hi - 1) / Modulus) - 1;
  if (LoPeriod != HiPeriod)
    return std::nullopt;
  return SignedWindow{wrapUnsigned(Folded.Lo, Width),
                      wrapUnsigned(Folded.Hi, Width)};
}

/// Walks Body's own top-level statement list for one local Var: reads
/// its literal declaration initializer as the seed window, then folds
/// each straight-line CompoundAssignOperator on Var in statement order.
///
/// A LOOP (for/while/do) containing a compound assignment on Var stops
/// the fold SILENTLY — no Report call at all. An accumulation carried
/// across loop iterations is LoopWalk's own construct, not this unit's:
/// reporting compound-assignment-not-straight-line here put a decline
/// on every accumulator `+=` inside every loop in the corpus
/// (r-math-loops.cpp's own rows), naming a construct another unit
/// already owns. This unit's own floor stays straight-line-only; a loop
/// body is simply outside its collection scope, the same way
/// NullDereference.h's own `this`-rooted carve-out is not collected as
/// a site at all rather than named as a decline.
///
/// An IF containing a compound assignment on Var DOES stop the fold
/// with a named decline (compound-assignment-not-straight-line) — an
/// if-branch is not loop-carried accumulation, and no other unit in
/// this fork owns "did this conditional branch's compound assignment
/// run," so the construct genuinely has no other owner yet.
///
/// A DeclRefExpr read of Var found in a later straight-line statement
/// (outside any nested compound-assignment expression) records the
/// window accumulated up to that point.
void walkCompoundAssignments(
    clang::ASTContext &Context, const clang::VarDecl &Var,
    const clang::CompoundStmt &Body, SignedWindow DeclaredWindow,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  std::optional<int64_t> Seed =
      integerLiteralValue(Var.getInit()->IgnoreParenImpCasts());
  if (!Seed)
    return;
  SignedWindow Current{*Seed, *Seed};
  bool SawAnyCompoundStep = false;

  for (const clang::Stmt *S : Body.body()) {
    if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S)) {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          CAO->getLHS()->IgnoreParenImpCasts());
      if (!Ref || Ref->getDecl() != &Var)
        continue;

      SawAnyCompoundStep = true;
      std::optional<int64_t> Literal =
          integerLiteralValue(CAO->getRHS()->IgnoreParenImpCasts());
      if (!Literal) {
        Report(CAO->getBeginLoc(),
               "undetermined: compound-assignment-operand-not-literal "
               "(the right-hand side is not an integer literal)");
        return;
      }

      std::optional<SignedWindow> Folded =
          foldCompoundStep(CAO->getOpcode(), Current, *Literal);
      if (!Folded)
        continue; // not one of +=/-=/*= — not read by this unit

      if (!fitsInsideDeclaredWindow(*Folded, DeclaredWindow)) {
        // A signed local escaping its declared window is UB
        // ([expr.assign]'s aliasing rule, SignedOverflow.cpp's own
        // citation) — undetermined, no value this unit can state
        // soundly. An UNSIGNED local instead wraps modulo 2^Width by
        // definition ([basic.fundamental]p2) — E1.wrap.cpp's own
        // uint8_wraps_on_overflow row — so that escape is read as a
        // determined wrapped value instead of refused, wherever the
        // fold stays inside one period of the modulus
        // (wrapIntoUnsignedWindow's own decline covers the rarer case
        // where it does not).
        if (Var.getType().getCanonicalType()->isUnsignedIntegerType()) {
          unsigned Width = Context.getIntWidth(Var.getType().getCanonicalType());
          if (std::optional<SignedWindow> Wrapped =
                  wrapIntoUnsignedWindow(*Folded, Width)) {
            Current = *Wrapped;
            recordRefinedWindow(CAO->getSourceRange(), Current,
                                Var.getType().getAsString());
            continue;
          }
        }
        Report(CAO->getBeginLoc(),
               "undetermined: signed-overflow-on-compound-assignment (the "
               "folded window does not fit inside the local's declared "
               "type window)");
        return;
      }

      Current = *Folded;
      recordRefinedWindow(CAO->getSourceRange(), Current,
                          Var.getType().getAsString());
      continue;
    }

    // A loop (for/while/do) containing a compound assignment on Var
    // stops the fold SILENTLY — LoopWalk's own construct, not a
    // decline this unit names. See this function's own doc comment for
    // why: an accumulator `+=` inside a loop is not this unit's
    // straight-line shape at all, so no site is collected for it here,
    // the same "not a construct this unit has a name for" carve-out
    // NullDereference.h's own `this`-rooted dereferences take.
    if (clang::isa<clang::ForStmt>(S) || clang::isa<clang::WhileStmt>(S) ||
        clang::isa<clang::DoStmt>(S)) {
      if (mentionsCompoundAssignmentOn(Var, S))
        return; // silent: LoopWalk's own construct, no Report call
      continue;
    }

    // An if-branch containing a compound assignment on Var DOES stop
    // the fold with a named decline — no other unit owns "did this
    // conditional branch's compound assignment run."
    if (clang::isa<clang::IfStmt>(S)) {
      if (mentionsCompoundAssignmentOn(Var, S)) {
        Report(S->getBeginLoc(),
               "undetermined: compound-assignment-not-straight-line (a "
               "compound assignment on this local sits inside an if, "
               "outside this unit's straight-line scope)");
        return;
      }
      continue;
    }
  }
  (void)SawAnyCompoundStep;
}

/// One RecursiveASTVisitor finding every local VarDecl of fixed-width
/// signed integer type with an integer-literal declaration initializer
/// — the seed shape walkCompoundAssignments needs.
class CompoundAssignmentCollector
    : public clang::RecursiveASTVisitor<CompoundAssignmentCollector> {
public:
  CompoundAssignmentCollector(
      clang::ASTContext &Context, const clang::CompoundStmt &Body,
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Context(Context), Body(Body), Report(Report) {}

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->isLocalVarDecl() || !Var->hasInit())
      return true;
    std::optional<SignedWindow> DeclaredWindow =
        signedIntegerWindow(Context, Var->getType());
    if (!DeclaredWindow)
      return true;
    if (!integerLiteralValue(Var->getInit()->IgnoreParenImpCasts()))
      return true;

    walkCompoundAssignments(Context, *Var, Body, *DeclaredWindow, Report);
    return true;
  }

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt &Body;
  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
};

} // namespace

void checkCompoundAssignmentWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  CompoundAssignmentCollector Collector(Function->getASTContext(), *Body,
                                        Report);
  Collector.TraverseStmt(Function->getBody());
}

} // namespace clang::tidy::refined
