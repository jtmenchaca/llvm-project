//
// Orchestrator for the NullDereference Module — the sole definition of
// checkNullDereferences. External Interface stays NullDereference.h.
//
//===----------------------------------------------------------------------===//

#include "NullDereference.h"
#include "DerivationTrace.h"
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
    // The DISPATCH seam for one presence judgment: whether this
    // dereference's own receiver is proved non-null here. One span per
    // dereference site, carrying that site's own spelling.
    SpanScope Span("null-dereference-judgment", Deref);
    const clang::ValueDecl *Var = pointerVar(Base);
    if (!Var) {
      // Not a raw-pointer local/parameter — try this unit's one named
      // smart-pointer construct before falling to the generic decline.
      const clang::ValueDecl *SmartVar = smartPointerVar(Base);
      if (SmartVar) {
        clang::SourceLocation Loc = Deref->getBeginLoc();
        const auto *SmartLocal = clang::dyn_cast<clang::VarDecl>(SmartVar);
        bool IsLocal = SmartLocal && SmartLocal->isLocalVarDecl();
        if (hasDominatingSmartPointerGuard(Body, Deref, SmartVar, SM)) {
          Span.answered("non-null");
          continue; // determined defined: no diagnostic owed on this row.
        }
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
        if (SmartState.State == NullState::NonNull) {
          Span.answered("non-null");
          continue; // determined defined: no diagnostic owed on this row.
        }
        // The two paths below DETERMINE a state and report an error on
        // it. A determined error is an answered derivation — declined
        // means the derivation stopped, never that a defect was found.
        if (SmartState.State == NullState::Null && SmartState.MovedFromLoc) {
          Span.answered("null (moved from)");
          Report(Loc, "use-after-move: " + SmartVar->getNameAsString() +
                          " was moved from on the previous line; "
                          "dereferencing it is undefined behavior");
          continue;
        }
        Span.answered("null admitted");
        Report(Loc, "null-dereference: " + SmartVar->getNameAsString() +
                        " may be nullptr; dereferencing it is undefined "
                        "behavior");
        continue;
      }
      // `*copy[0]` — a smart pointer stored as one ELEMENT of a
      // sequence. Its non-nullness is the CONSTRUCTION's: a container
      // whose braced initializer places a factory call at every position
      // holds no null handle, since
      // [util.smartptr.shared.create]/[unique.ptr.create] both state the
      // returned owner as freshly allocated, never null — and a copy of
      // such a container copies those same handles ([class.copy.ctor]'s
      // memberwise copy), so the copy's elements are non-null too.
      //
      // Read here rather than through smartPointerVar, which requires a
      // NAME: an element read is not one, so every such dereference fell
      // straight to the generic aliasing decline with no state derived.
      if (smartPointerElementIsFactoryConstructed(Base)) {
        Span.answered("non-null");
        continue; // determined defined: no diagnostic owed on this row.
      }
      // `m.try_emplace(k, v).first->second` (or .insert/.emplace) — the
      // iterator [map.modifiers] guarantees valid, checked before the
      // generic aliasing decline: Base here is `.first` itself, a
      // MemberExpr this unit's own pointerVar/smartPointerVar both miss
      // (a map iterator is neither a raw pointer nor one of the three
      // named smart-pointer templates).
      if (isMapInsertResultFirst(Base)) {
        Span.answered("non-null");
        continue; // determined defined: no diagnostic owed on this row.
      }
      // `it->field` inside `for (auto it = ...; it != end; ++it)` (or
      // the equivalent while form) — Base here is it.operator->()'s own
      // call result; the loop's own `!=` guard proves it is not the
      // sentinel end position at every use inside the loop body, the
      // same "guard excludes the disqualifying state" reasoning
      // hasDominatingNonNullGuard already gives an if-guarded raw
      // pointer, restated for a for/while loop's own condition.
      // `*s.begin()` — a dereference of the TEMPORARY iterator a
      // container's own begin() hands back. [container.reqmts] gives
      // `c.empty()` the value `c.begin() == c.end()`, so a held
      // `!c.empty()` states `begin() != end()` and the dereference is
      // defined ([iterator.requirements.general]). The temporary names
      // no variable, so derefOperatorReceiver reads nothing from it and
      // this shape fell to the generic decline.
      if (const clang::ValueDecl *Container = beginCallContainer(Base)) {
        if (hasDominatingNonEmptyGuard(Body, Deref, Container, SM)) {
          Span.answered("not the end iterator");
          continue; // determined defined: no diagnostic owed on this row.
        }
      }
      if (const clang::ValueDecl *IteratorVar = derefOperatorReceiver(Base)) {
        if (hasDominatingIteratorLoopGuard(*Body, Deref, IteratorVar)) {
          Span.answered("not the end iterator");
          continue; // determined defined: no diagnostic owed on this row.
        }
        // The same not-end premise reached through an `if` rather than a
        // loop — `if (it != m.end() && ...) { ...it->second... }`, the
        // shape a single map/find lookup takes.
        if (hasDominatingIteratorNotEndGuard(Body, Deref, IteratorVar, SM)) {
          Span.answered("not the end iterator");
          continue; // determined defined: no diagnostic owed on this row.
        }
        // The same not-end premise established by an EARLY EXIT rather
        // than by an enclosing guard — `if (it == m.end()) { throw ...; }`
        // before the read, after which the comparison is known false.
        if (hasDominatingIteratorEndExitGuard(*Body, Deref, IteratorVar, SM)) {
          Span.answered("not the end iterator");
          continue; // determined defined: no diagnostic owed on this row.
        }
        // No guard proves the iterator is off the end here.
        // [iterator.requirements.general] defines `*i` only for an
        // iterator i with i != end, so reading through it without such a
        // guard is refused outright — a decided fact about the program,
        // the same posture the raw-pointer arm below takes for a
        // dereference no guard proves non-null, not an open question
        // about what this unit could read.
        Span.answered("the end iterator admitted");
        Report(Deref->getBeginLoc(),
               "uninitialized-read: " + IteratorVar->getNameAsString() +
                   " may equal the end iterator; dereferencing it without "
                   "an end() guard is refused");
        continue;
      }
      // The one undetermined this unit reaches: the receiver's shape is
      // one no presence reader peels. namedConstructDecline already
      // names the blocking construct; the gate is that name with its
      // "undetermined: " prefix stripped, and the operand is the
      // receiver the presence question failed on.
      {
        std::string Named = namedConstructDecline(Base);
        llvm::StringRef Gate(Named);
        Gate.consume_front("undetermined: ");
        Report(Deref->getBeginLoc(),
               "undetermined: " +
                   declineSpan(Function->getASTContext(), Gate, Deref, Base,
                               "no derived null state for " +
                                   Base->getType().getAsString()));
      }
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
              false) {
        Span.answered("a valid pointer value out of the array's bound "
                      "(the index axis owns this verdict)");
        continue;
      }
      // A local ever assigned a nested block's own local's address is
      // LocalEscape.cpp's own block-scope-escape construct on this
      // exact site (a dangling, non-null pointer) — stay silent rather
      // than re-report it under this unit's less specific null wording.
      if (isEverAssignedInnerBlockAddress(*Body, *LocalVar)) {
        Span.answered("non-null but dangling (the escape axis owns this "
                      "verdict)");
        continue;
      }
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

    if (State == NullState::NonNull) {
      Span.answered("non-null");
      continue; // determined defined: no diagnostic owed on this row.
    }

    // A dereference sitting inside the THEN-branch of a dominating
    // `if (p == nullptr)` guard is a decided fire under its own
    // branch-scoped wording — p IS null there by the condition's own
    // truth, independent of whatever straight-line State otherwise
    // derived (Null or Unknown both read the same fact once this
    // branch-scoped guard is confirmed).
    if (hasDominatingEqualityNullGuard(Body, Deref, Var)) {
      Span.answered("null in this branch");
      Report(Loc, "null-dereference: " + Var->getNameAsString() +
                      " is nullptr in this branch; dereferencing it is "
                      "undefined behavior");
      continue;
    }

    if (State == NullState::Null) {
      Span.answered("null");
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
    if (hasDominatingNonNullGuard(Body, Deref, Var, SM)) {
      Span.answered("non-null");
      continue; // determined defined: no diagnostic owed on this row.
    }
    if (hasDominatingNullExitGuard(*Body, Deref, Var, SM)) {
      Span.answered("non-null");
      continue; // determined defined: no diagnostic owed on this row.
    }

    // No guard proves Var non-null here: [expr.unary.op] names
    // dereferencing anything not proven non-null undefined outright,
    // so this is itself the fully-known fact — a decided fire, not a
    // deferred "undetermined" answer.
    Span.answered("null admitted");
    Report(Loc, "null-dereference: " + Var->getNameAsString() +
                    " may be nullptr; dereferencing it is undefined "
                    "behavior");
  }
}

} // namespace clang::tidy::refined
