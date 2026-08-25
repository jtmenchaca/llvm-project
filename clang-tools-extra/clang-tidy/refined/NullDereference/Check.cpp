//
// Orchestrator for the NullDereference Module — the sole definition of
// checkNullDereferences. External Interface stays NullDereference.h.
//
//===----------------------------------------------------------------------===//

#include "NullDereference.h"
#include "NullDereference/Collect.h"
#include "NullDereference/Diagnose.h"
#include "NullDereference/Guards.h"
#include "NullDereference/SmartPointer.h"
#include "NullDereference/State.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <functional>
#include <string>

namespace clang::tidy::refined {

void checkNullDereferences(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  using namespace null_dereference;
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  clang::SourceManager &SM = Function->getASTContext().getSourceManager();

  for (const auto &[Deref, Base] : collectDereferenceSites(Function->getBody())) {
    const clang::ValueDecl *Var = pointerVar(Base);
    if (!Var) {
      // Not a raw-pointer local/parameter — try this unit's one named
      // smart-pointer construct before falling to the generic decline.
      const clang::ValueDecl *SmartVar = smartPointerVar(Base);
      if (SmartVar) {
        clang::SourceLocation Loc = Deref->getBeginLoc();
        const auto *SmartLocal = clang::dyn_cast<clang::VarDecl>(SmartVar);
        bool IsLocal = SmartLocal && SmartLocal->isLocalVarDecl();
        if (hasDominatingSmartPointerGuard(Body, Deref, SmartVar, SM))
          continue; // determined defined: no diagnostic owed on this row.
        // A local's own declaration/factory shape, folded forward
        // through every straight-line reassignment AND move-transfer
        // preceding this exact use (smartPointerStateAtUse), derives
        // the state directly — a moved-FROM smart pointer's own
        // post-move value is [unique.ptr.single.ctor]'s own \ensures
        // clause (nullptr), a fact this unit reads on its own rather
        // than deferring to UseAfterMove.cpp's kernel-seam question (that
        // question is for a value-typed local's moved-from CONTENT,
        // which this unit has no premise for at all; a named smart
        // pointer's post-move VALUE is the standard's own stated fact).
        // A parameter (no declaration-site initializer this unit reads)
        // starts Unknown, mirroring pointerVar's own parameter posture.
        //
        // SmartPointerState.MovedFromLoc, when set, names the more
        // specific construct: after a move the pointer is CERTAINLY
        // null (the standard's own \ensures clause, not a maybe), so
        // "may be nullptr" understates a determined fact and
        // use-after-move is the stronger, more specific truth — ruled
        // 2026-08-24, resolving the corpus-wide finding that
        // state/C2.transfer/C2.transfer.cpp:17 (`u->value` immediately
        // after `auto t = std::move(u);`) and
        // membership/A11.xfer.copy/A11.xfer.copy.cpp:17 (`*u`
        // immediately after `std::unique_ptr<int32_t> moved =
        // std::move(u);`) are the SAME construct: both now take the
        // use-after-move kind. A null state with NO move cause (a
        // default-constructed declaration, an explicit nullptr/reset
        // assignment — membership/A11.seed.declaration's own
        // `std::unique_ptr<int32_t> u;`) keeps the null-dereference
        // kind unchanged.
        SmartPointerState SmartState =
            IsLocal ? smartPointerStateAtUse(*Body, *SmartLocal, Loc, SM)
                    : SmartPointerState{NullState::Unknown, std::nullopt};
        if (SmartState.State == NullState::NonNull)
          continue; // determined defined: no diagnostic owed on this row.
        if (SmartState.State == NullState::Null && SmartState.MovedFromLoc) {
          Report(Loc, "use-after-move: " + SmartVar->getNameAsString() +
                          " was moved from on the previous line; "
                          "dereferencing it is undefined behavior");
          continue;
        }
        Report(Loc, "null-dereference: " + SmartVar->getNameAsString() +
                        " may be nullptr; dereferencing it is undefined "
                        "behavior");
        continue;
      }
      // `m.try_emplace(k, v).first->second` (or .insert/.emplace) — the
      // iterator [map.modifiers] guarantees valid, checked before the
      // generic aliasing decline: Base here is `.first` itself, a
      // MemberExpr this unit's own pointerVar/smartPointerVar both miss
      // (a map iterator is neither a raw pointer nor one of the three
      // named smart-pointer templates).
      if (isMapInsertResultFirst(Base))
        continue; // determined defined: no diagnostic owed on this row.
      // `it->field` inside `for (auto it = ...; it != end; ++it)` (or
      // the equivalent while form) — Base here is it.operator->()'s own
      // call result; the loop's own `!=` guard proves it is not the
      // sentinel end position at every use inside the loop body, the
      // same "guard excludes the disqualifying state" reasoning
      // hasDominatingNonNullGuard already gives an if-guarded raw
      // pointer, restated for a for/while loop's own condition.
      if (const clang::ValueDecl *IteratorVar = arrowOperatorReceiver(Base)) {
        if (hasDominatingIteratorLoopGuard(*Body, Deref, IteratorVar))
          continue; // determined defined: no diagnostic owed on this row.
      }
      Report(Deref->getBeginLoc(), namedConstructDecline(Base));
      continue;
    }

    clang::SourceLocation Loc = Deref->getBeginLoc();
    NullState State;
    if (const auto *LocalVar = clang::dyn_cast<clang::VarDecl>(Var);
        LocalVar && LocalVar->isLocalVarDecl()) {
      // A local declared directly from array-decay pointer arithmetic
      // whose literal offset is AT or beyond the array's own bound
      // (arrayDecayOffsetInBounds's own false case) is a valid pointer
      // VALUE but not a valid dereference target — GuardedIndex.cpp's
      // own out-of-bounds-index axis owns that verdict, not this
      // unit's null axis, so this unit stays silent on it entirely
      // rather than asserting Unknown and firing a null verdict that
      // does not name the actual construct.
      if (LocalVar->hasInit() &&
          arrayDecayOffsetInBounds(LocalVar->getInit()->IgnoreParenImpCasts()) ==
              false)
        continue;
      // A local ever assigned a nested block's own local's address is
      // LocalEscape.cpp's own block-scope-escape construct on this
      // exact site (a dangling, non-null pointer) — stay silent rather
      // than re-report it under this unit's less specific null wording.
      if (isEverAssignedInnerBlockAddress(*Body, *LocalVar))
        continue;
      State = localVarNullStateAtUse(*Body, *LocalVar, Loc, SM);
    } else if (isArrayDecayParam(Var)) {
      // A fixed-size array parameter's own decayed pointer always
      // designates the caller's real array storage (isArrayDecayParam's
      // own [conv.array] citation) — provably non-null, independent of
      // any guard.
      State = NullState::NonNull;
    } else if (isArgvParam(Var)) {
      // [basic.start.main]'s own non-null guarantee on the argv
      // convention — provably non-null, independent of any guard.
      State = NullState::NonNull;
    } else {
      // A ParmVarDecl (or any non-local ValueDecl) has no
      // declaration-site initializer this unit reads: it starts
      // Unknown, exactly the way a bare divisor parameter starts at
      // its full window in GuardedDivide.cpp.
      State = NullState::Unknown;
    }

    if (State == NullState::NonNull)
      continue; // determined defined: no diagnostic owed on this row.

    // A dereference sitting inside the THEN-branch of a dominating
    // `if (p == nullptr)` guard is a decided fire under its own
    // branch-scoped wording — p IS null there by the condition's own
    // truth, independent of whatever straight-line State otherwise
    // derived (Null or Unknown both read the same fact once this
    // branch-scoped guard is confirmed).
    if (hasDominatingEqualityNullGuard(Body, Deref, Var)) {
      Report(Loc, "null-dereference: " + Var->getNameAsString() +
                      " is nullptr in this branch; dereferencing it is "
                      "undefined behavior");
      continue;
    }

    if (State == NullState::Null) {
      // A fully-known construction: the pointer's straight-line-
      // derived state is provably null at this exact dereference —
      // the same decided-fire posture as the branch-scoped case above,
      // stated with the general "may be nullptr" wording since there
      // is no guard branch to name.
      Report(Loc, "null-dereference: " + Var->getNameAsString() +
                      " may be nullptr; dereferencing it is undefined "
                      "behavior");
      continue;
    }

    // Unknown: determined defined only under a dominating
    // `if (p)`/`if (p != nullptr)` guard (bare, or one conjunct of an
    // `&&` chain) whose then-branch contains this dereference, or an
    // early exit `if (!p) return ...;` before it.
    if (hasDominatingNonNullGuard(Body, Deref, Var, SM))
      continue; // determined defined: no diagnostic owed on this row.
    if (hasDominatingNullExitGuard(*Body, Deref, Var, SM))
      continue; // determined defined: no diagnostic owed on this row.

    // No guard proves Var non-null here: [expr.unary.op] names
    // dereferencing anything not proven non-null undefined outright,
    // so this is itself the fully-known fact — a decided fire, not a
    // deferred "undetermined" answer.
    Report(Loc, "null-dereference: " + Var->getNameAsString() +
                    " may be nullptr; dereferencing it is undefined "
                    "behavior");
  }
}

} // namespace clang::tidy::refined
