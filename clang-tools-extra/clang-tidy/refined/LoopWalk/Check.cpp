//
// Orchestrator for the LoopWalk Module — the sole definition of
// checkLoopWalk. External Interface stays LoopWalk.h.
//
//===----------------------------------------------------------------------===//

#include "LoopWalk.h"
#include "KernelSeam.h"
#include "LoopWalk/Accumulation.h"
#include "LoopWalk/Bound.h"
#include "LoopWalk/Consumption.h"
#include "LoopWalk/Head.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

void checkLoopWalk(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  using namespace loop_walk;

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
      // loop.3: a for-loop whose head this unit cannot read at all.
      // SKIP entirely when the loop's own counter is stepped by
      // StatementWalk.cpp's own recognized `Var = Var + literal`/
      // `Var += literal` shape — that construct is already determined
      // (or already named) by StatementWalk.cpp's loop-carried-window
      // member.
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
    // of whether this loop also qualifies as loop.1's accumulation.
    std::optional<SignedWindow> InBody =
        counterWindowInBody(Context, *Head, Body, For);
    if (InBody) {
      recordRefinedWindow(Head->Counter->getSourceRange(), *InBody,
                          Head->Counter->getType().getAsString());
    } else if (counterFlowsIntoConsumedLocal(For->getBody(), Head->Counter,
                                             Top, I + 1)) {
      Report(For->getBeginLoc(),
             "undetermined: loop-guard-bound-not-derived (the loop's own "
             "bound is not a fixed-width signed integer parameter or "
             "literal with a derivable window)");
    }

    // loop.1: is Top[I-1] `T total = 0;` and does For's body read as
    // the single accumulation statement? Gated on InBody (loop.2's own
    // derived counter window) having actually succeeded.
    if (!InBody || I == 0 || I + 1 >= Top.size()) {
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
    // total / n exactly once>;` (the return shape).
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
      continue; // no recognized division follows — loop.1 does not apply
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

    // The SAME guard-narrowed bound window loop.2's own reading computed
    // above — recomputed here via signedParam/signedIntegerWindow plus
    // the identical guard scan, rather than the parameter's bare
    // declared-type window, since the kernel's len>=1 premise needs the
    // NARROWED floor.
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
    // division's own source range — no diagnostic on success.
    recordRefinedWindow(DivisionRange, *Quotient,
                        MeanVar ? MeanVar->getType().getAsString() : "int");
  }
}

} // namespace clang::tidy::refined
