#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "DeclaredJudgment/FlowFacts/DurationCount.h"
#include "DeclaredJudgment/FlowFacts/OptionalDeref.h"
#include "DeclaredJudgment/FlowFacts/ParamCompoundAssign.h"
#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclaredJudgment/FlowFacts/RawPointerDeref.h"
#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DeclaredJudgment/FlowFacts/SwitchArms.h"
#include "DeclaredRefinement.h"
#include "RelationalFacts.h"
#include "WindowNarrowing.h"
#include "WindowNarrowing/Internal.h"
#include "clang/AST/Expr.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <iterator>
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

namespace {

/// Every ValueDecl named anywhere inside E, appended to Out. A local's
/// initializer read this way gives the set of names its value derives
/// from — what guardedLocalWindow needs to tell a guard that bounds
/// the local indirectly (`d < CUTOFF` for a local computed from `d`)
/// apart from a guard about something else entirely.
void collectReferencedDecls(const clang::Expr *E,
                            std::vector<const clang::ValueDecl *> &Out) {
  if (!E)
    return;
  if (const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts()))
    if (const auto *Value =
            clang::dyn_cast<clang::ValueDecl>(Ref->getDecl()))
      Out.push_back(Value);
  for (const clang::Stmt *Child : E->children())
    if (const auto *ChildExpr = clang::dyn_cast_or_null<clang::Expr>(Child))
      collectReferencedDecls(ChildExpr, Out);
}

/// The MemberExpr E reads whose declared member type is an integer
/// refinement, or nullptr. `p.a` answers the member itself; `p.a.value_`
/// steps through the refinement's own storage field first, since both
/// spellings name the same object ([class.mem]).
const clang::MemberExpr *refinedMemberOf(clang::ASTContext &Context,
                                         const clang::Expr *E) {
  if (!E)
    return nullptr;
  const clang::Expr *Read = peelReadWrappers(E);
  if (!Read)
    return nullptr;
  if (const auto *Storage = clang::dyn_cast<clang::MemberExpr>(Read);
      Storage && !Storage->isArrow() && Storage->getMemberDecl() &&
      Storage->getMemberDecl()->getIdentifier() &&
      Storage->getMemberDecl()->getName() == "value_")
    Read = peelReadWrappers(Storage->getBase());
  const auto *Member = clang::dyn_cast_or_null<clang::MemberExpr>(Read);
  if (!Member || Member->isArrow())
    return nullptr;
  const auto *Field =
      clang::dyn_cast<clang::FieldDecl>(Member->getMemberDecl());
  if (!Field)
    return nullptr;
  std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
      Context, Field->getType(), Field->getSourceRange());
  if (!Declared || Declared->UnderlyingType.isNull() ||
      !Declared->UnderlyingType->isIntegerType())
    return nullptr;
  return Member;
}

} // namespace

bool isRefinedMemberRead(clang::ASTContext &Context, const clang::Expr *E) {
  return refinedMemberOf(Context, E) != nullptr;
}

std::optional<SignedWindow>
flowingWindow(clang::ASTContext &Context, const clang::Expr *Init,
              const std::vector<GuardFact> &EnclosingConditions,
              const std::vector<CaseArmContext> &EnclosingCaseArms,
              const clang::CompoundStmt *Body) {
  if (std::optional<int64_t> Literal = integerLiteralValue(Init))
    return SignedWindow{*Literal, *Literal};

  if (const auto *Deref = clang::dyn_cast<clang::UnaryOperator>(
          Init->IgnoreParenImpCasts());
      Deref && Deref->getOpcode() == clang::UO_Deref) {
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Deref->getSubExpr()->IgnoreParenImpCasts()))
      if (const auto *PointerVar =
              clang::dyn_cast<clang::ValueDecl>(Ref->getDecl()))
        if (PointerVar->getType()->isPointerType())
          return rawPointerDerefWindow(Context, PointerVar,
                                       EnclosingConditions);
  }

  // `*opt` / `opt.value()` on a std::optional<T> — the contained
  // object's own window, narrowed by any `*opt <op> literal` conjuncts
  // among the enclosing guards. Its PRESENCE is a separate question,
  // owned by OptionalNarrowing.cpp, which reports at this same read
  // when no guard proves has_value(); this reader answers only what
  // values the contained object can hold, so a presence-guarded read
  // gets its declared judgment instead of going undetermined.
  if (const clang::ValueDecl *Opt = optionalDerefTarget(Init))
    return optionalDerefWindow(Context, Opt, EnclosingConditions);

  // `opt->member` / `it->second` — one arrow-member read over a named
  // class receiver. The member's own type range, narrowed by any
  // `receiver->member <op> literal` conjunct among the enclosing guards.
  // Whether the receiver may be read at all is a separate question:
  // OptionalNarrowing.cpp's for an optional, NullDereference.cpp's
  // not-end guard reading for an iterator.
  if (OptionalArrowRead Arrow = optionalArrowTarget(Init); Arrow.Opt)
    return optionalArrowWindow(Context, Arrow, EnclosingConditions);

  // `*it` — an overloaded operator*() over a named class receiver. The
  // element type the call answers, narrowed by the same guards. `*opt`
  // is handled above by its own reader; this arm serves every other
  // class receiver, an iterator first among them.
  if (const clang::ValueDecl *StarReceiver = overloadedStarTarget(Init))
    return overloadedStarWindow(Context, Init, StarReceiver,
                                EnclosingConditions);

  // `v[0]` / `v.at(0)` / `xs[0].value_` — one ELEMENT of a named
  // sequence container at a literal index. The element type's own set
  // (a refined element type's declared window included), narrowed by
  // every guard conjunct naming the SAME read. Whether the index is in
  // bounds is GuardedIndex.cpp's question, reported at this same read;
  // this reader answers only what values the element can hold, so a
  // length-guarded read gets its declared judgment rather than going
  // undetermined for want of a window.
  // Body and the read's own location bound what the element type is
  // still allowed to say: a local container a statement before this read
  // has written holds what that statement put there, not what its
  // element type admits.
  if (SequenceElementRead Element = sequenceElementTarget(Init);
      Element.Container)
    if (std::optional<SignedWindow> ElementWindow = sequenceElementWindow(
            Context, Element, EnclosingConditions, Body, Init->getBeginLoc()))
      return ElementWindow;

  // `v.size()` — a named sequence container's LENGTH. A sequence's set
  // is both its element set and its length window, and this is the
  // second half. [container.reqmts] gives the count its non-negative
  // seed; a std::array's own N pins it exactly; a `v.size() == 16`
  // guard narrows it to that one value.
  // Body and the read's own location bound what the seed is still
  // allowed to say, the same way the element read above is bounded: a
  // local container a statement before this read has FILLED holds a
  // count those statements state, not size_type's whole range.
  if (const clang::ValueDecl *Container = sequenceLengthTarget(Init))
    if (std::optional<SignedWindow> LengthWindow =
            sequenceLengthWindow(Context, Container, EnclosingConditions, Body,
                                 Init->getBeginLoc()))
      return LengthWindow;

  // `d.count()` — a named chrono duration's own stored count.
  // [time.duration.observer] states the observer as "Returns: rep_", so
  // the read is a PURE function of the named duration and two reads of
  // one unwritten duration name the same value. That is what lets
  // `if (d.count() == 100) { ... d.count() ... }` state the sink
  // exactly: the guard names an expression rather than a variable, so
  // every name-keyed reader read nothing from it until this arm.
  if (const clang::ValueDecl *Duration = durationCountTarget(Init))
    if (std::optional<SignedWindow> CountWindow = durationCountWindow(
            Context, Duration, EnclosingConditions, Body))
      return CountWindow;

  // `std::get<0>(t)` / `std::get<int32_t>(x)` — one SLOT of a named
  // tuple, pair, or variant. A tuple's set is per-slot, so this is the
  // tuple's analogue of the element read above: the slot's own type
  // ([tuple.elem], [variant.get] both give the read a reference to the
  // stored object), narrowed by guards naming the same slot.
  if (SlotRead Slot = slotReadTarget(Init); Slot.Container)
    if (std::optional<SignedWindow> SlotWindow =
            slotReadWindow(Context, Slot, EnclosingConditions))
      return SlotWindow;

  // `x.value_` — a declared-refinement PARAMETER read through the field
  // it stores its integer in. A refinement is a class wrapping the value
  // (`rfl::Validator<int32_t, ...>` holds it in `value_`), so every use
  // of a refined parameter's number is spelled this way, and the guards
  // written over it name the PARAMETER — `find(members, x.value_) !=
  // members.end()` proves x is one of the members. Keying the parameter
  // arm below on a bare name alone looked past the field read entirely,
  // so a refined parameter's own guarded value reached no window at all.
  //
  // The field read carries the same set the parameter does: [class.mem]
  // makes `x.value_` the object x stores, so a guard proving x is {175}
  // proves the field is {175}. So the arm below is entered with the
  // parameter the field belongs to, and every guard naming that parameter
  // narrows it exactly as it would a plain one.
  const clang::Expr *ParamRead = Init;
  if (const auto *Member =
          clang::dyn_cast<clang::MemberExpr>(Init->IgnoreParenImpCasts());
      Member && !Member->isArrow())
    if (signedParam(Member->getBase()->IgnoreParenImpCasts()))
      ParamRead = Member->getBase();

  // A REFINED MEMBER of a plain struct — `p.a` and `p.a.value_` where
  // `struct P { Age a; }`. [class.mem] makes the member declaration the
  // statement about what the object holds, and a member whose TYPE is a
  // declared refinement therefore holds that refinement's set on every
  // well-formed object: nothing can construct a `P` whose `a` is outside
  // Age's window without the construction itself being judged.
  //
  // Distinct from the parameter arm just above, which reads a refined
  // parameter through its own storage field. Here the refinement sits on
  // a FIELD of an unrefined receiver, so no parameter carries the set and
  // that arm answers nothing — every `p.a` read went undetermined for
  // want of this one, including the guard it makes decidable
  // (A8.sink.dead's `a > 200` over Age's [0, 150]).
  if (const clang::MemberExpr *Member = refinedMemberOf(Context, Init)) {
    const auto *Field = clang::cast<clang::FieldDecl>(Member->getMemberDecl());
    std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
        Context, Field->getType(), Field->getSourceRange());
    if (std::optional<SignedWindow> FieldWindow = declaredNumericWindow(
            Context, Declared->UnderlyingType, Declared->Constraints)) {
      // A guard naming this same member read narrows it further — the
      // ordinary comparison table, the same one every other pure-read
      // reader folds its guards with.
      foldGuards(EnclosingConditions,
                 [&](const clang::Expr *E) {
                   const clang::MemberExpr *Other =
                       refinedMemberOf(Context, E);
                   return Other &&
                          Other->getMemberDecl() == Member->getMemberDecl();
                 },
                 *FieldWindow);
      if (FieldWindow->Lo <= FieldWindow->Hi)
        return FieldWindow;
    }
  }

  const clang::ParmVarDecl *Param = signedParam(ParamRead);
  if (!Param)
    return std::nullopt;
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, Param->getType());
  if (!Window) {
    if (std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
            Context, Param->getType(), Param->getSourceRange()))
      if (!Declared->UnderlyingType.isNull() &&
          Declared->UnderlyingType->isIntegerType())
        Window = declaredNumericWindow(Context, Declared->UnderlyingType,
                                       Declared->Constraints);
  }
  if (!Window)
    return std::nullopt;
  // The guards are read in two passes, exactly the way guardedLocalWindow
  // below reads them for a local. First every guard this unit CAN state,
  // so the window carries everything the readable guards prove; then the
  // unread ones are judged against what that left.
  //
  // Reading them in ONE pass made the answer depend on arrival order: a
  // site whose guards are of both kinds — `if (elapsed_ms >= delay_ms &&
  // elapsed_ms == 100)` (A6.xfer.timer), where the first conjunct
  // compares two parameters and the second pins one against a literal —
  // returned nothing the moment the unreadable conjunct came up, before
  // the readable one had narrowed anything.
  // Every fact narrows FIRST, whether or not it is fully read, and the
  // unread ones are judged afterwards against what the narrowing left.
  //
  // Narrowing a partly-read fact is sound on its own terms.
  // narrowWindowByCondition descends a conjunction leaf-wise and applies
  // whichever leaves it can state: [expr.log.and] makes every conjunct
  // true when the conjunction is, so a bound read off ONE leaf is a true
  // bound regardless of what the other leaf says. The window that leaves
  // is correct and merely wider than the program proves — which is
  // exactly what the AnyUnread test below then refuses to refuse
  // against.
  //
  // Skipping the fact entirely, as this did, made the two kinds of
  // conjunct inseparable when they share ONE condition.
  // `if (elapsed_ms >= delay_ms && elapsed_ms == 100)` (A6.xfer.timer)
  // arrives as a single GuardFact whose first leaf compares two
  // parameters and whose second pins one against a literal.
  // conditionFullyRead answers for the WHOLE condition, so the readable
  // `== 100` leaf was never applied, the window stayed the declared
  // int32_t range, and the pinned-to-one-value escape below — the whole
  // reason the two passes exist — could never trigger.
  bool AnyUnread = false;
  for (const GuardFact &Fact : EnclosingConditions) {
    if (!conditionFullyRead(Fact.Cond, Param, {}))
      AnyUnread = true;
    if (Fact.Truth)
      narrowWindowByCondition(Fact.Cond, Param, *Window);
    else
      narrowWindowByConditionFalse(Fact.Cond, Param, *Window);
  }
  // This window seeds from the DECLARED TYPE's full range, so it is a
  // claim only as strong as the guards actually read into it. A guard
  // that bears on Param but whose bound this unit cannot state leaves
  // the window wider than the program proves, and a caller refusing a
  // value against it reports an error the program does not contain.
  // Answer nothing instead, so the site goes undetermined and names the
  // construct it could not read.
  //
  // Unless the readable guards already pinned Param to ONE value. A
  // guard can only REMOVE values from the set a variable ranges over, so
  // a set already down to a single member has nothing left for the
  // unread guard to remove: the window is exactly what the program
  // proves, whether or not that guard is understood. The identical rule
  // guardedLocalWindow below already states for a local, restated here
  // for the parameter path rather than left to differ between the two.
  const bool PinnedToOneValue = Window->Lo == Window->Hi;
  if (AnyUnread && !PinnedToOneValue)
    return std::nullopt;
  if (std::optional<RelationalOperand> ParamOperand =
          relationalOperandOf(Init)) {
    std::vector<const clang::Expr *> TrueConditions;
    for (const GuardFact &Fact : EnclosingConditions)
      if (Fact.Truth)
        TrueConditions.push_back(Fact.Cond);
    std::vector<RelationalFact> Facts = collectRelationalFacts(TrueConditions);
    auto OtherOperandWindow =
        [&](const RelationalOperand &Other) -> std::optional<SignedWindow> {
      return relationalOperandLiteralWindow(Context, Other, TrueConditions);
    };
    auto OtherReassigned = [&](const RelationalOperand &Other) -> bool {
      return nameReassignedBetween(Body, Other, {}, Init->getBeginLoc());
    };
    *Window = relationallyTightenedWindow(*ParamOperand, *Window, Facts,
                                          OtherOperandWindow, OtherReassigned);
  }
  if (Body && !foldParamCompoundAssignmentsUpTo(*Param, *Body,
                                                Init->getBeginLoc(), Context,
                                                *Window))
    return std::nullopt;
  for (const CaseArmContext &Arm : EnclosingCaseArms) {
    if (!Arm.Valid || !Arm.SwitchCond)
      continue;
    if (signedParam(Arm.SwitchCond->IgnoreParenImpCasts()) != Param)
      continue;
    if (!Arm.IsDefault) {
      int64_t ArmLo = Arm.LabelValues.front();
      int64_t ArmHi = Arm.LabelValues.front();
      for (int64_t Value : Arm.LabelValues) {
        if (Value < ArmLo)
          ArmLo = Value;
        if (Value > ArmHi)
          ArmHi = Value;
      }
      if (ArmLo > Window->Lo)
        Window->Lo = ArmLo;
      if (ArmHi < Window->Hi)
        Window->Hi = ArmHi;
    } else {
      bool Changed = true;
      while (Changed && Window->Lo <= Window->Hi) {
        Changed = false;
        for (const clang::SwitchCase *Listed = Arm.Switch->getSwitchCaseList();
             Listed; Listed = Listed->getNextSwitchCase()) {
          const auto *Case = clang::dyn_cast<clang::CaseStmt>(Listed);
          if (!Case || Case->getRHS())
            continue;
          std::optional<int64_t> Value =
              caseLabelValue(Context, Case->getLHS());
          if (!Value)
            continue;
          if (*Value == Window->Lo) {
            Window->Lo++;
            Changed = true;
          }
          if (*Value == Window->Hi) {
            Window->Hi--;
            Changed = true;
          }
        }
      }
    }
    if (Window->Lo > Window->Hi)
      return std::nullopt;
  }
  return Window;
}

std::optional<SignedWindow>
windowNarrowedByCaseArms(const SignedWindow &Window, const clang::VarDecl &Var,
                         const std::vector<CaseArmContext> &EnclosingCaseArms) {
  SignedWindow Narrowed = Window;
  for (const CaseArmContext &Arm : EnclosingCaseArms) {
    if (!Arm.Valid || !Arm.SwitchCond || Arm.IsDefault ||
        Arm.LabelValues.empty())
      continue;
    if (namedVar(Arm.SwitchCond->IgnoreParenImpCasts()) != &Var)
      continue;
    std::vector<int64_t> Labels(Arm.LabelValues);
    std::sort(Labels.begin(), Labels.end());
    Labels.erase(std::unique(Labels.begin(), Labels.end()), Labels.end());
    if (Labels.front() > Narrowed.Lo)
      Narrowed.Lo = Labels.front();
    if (Labels.back() < Narrowed.Hi)
      Narrowed.Hi = Labels.back();
    // The labels are a FULLY KNOWN member list, not merely a hull — the
    // arm admits those values and no others — so Exact carries them,
    // the same pair an equality-disjunction guard already writes.
    if (Narrowed.Exact) {
      std::vector<int64_t> Met;
      std::set_intersection(Narrowed.Exact->begin(), Narrowed.Exact->end(),
                            Labels.begin(), Labels.end(),
                            std::back_inserter(Met));
      Narrowed.Exact = Met;
    } else {
      Narrowed.Exact = Labels;
    }
    if (Narrowed.Lo > Narrowed.Hi)
      return std::nullopt;
  }
  return Narrowed;
}

std::optional<SignedWindow>
guardedLocalWindow(clang::ASTContext &Context, const clang::VarDecl &Var,
                   const std::vector<GuardFact> &EnclosingConditions,
                   const std::vector<CaseArmContext> &EnclosingCaseArms,
                   const clang::CompoundStmt *Body,
                   clang::SourceLocation UseLoc) {
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, Var.getType());
  if (!Window)
    return std::nullopt;
  // The seed, kept to compare against at the end: this window starts as
  // the DECLARED TYPE's full range, and whether anything narrowed it is
  // what decides if the answer states the program's flowing set or only
  // restates Var's type.
  const SignedWindow TypeSeed = *Window;

  // The names Var's own value was derived from — every decl its
  // initializer reads. A guard on one of those bounds Var too, even
  // when it never spells Var's own name.
  std::vector<const clang::ValueDecl *> Sources;
  if (Var.hasInit())
    collectReferencedDecls(Var.getInit(), Sources);

  // The guards are read in two passes. First every guard this unit CAN
  // state, so the window carries everything the readable guards prove;
  // then the unread ones are judged against what that left.
  //
  // Splitting them is what lets a site close whose guards are of both
  // kinds. `if (year_month_day{floor<days>(t)}.year() == year{2024}) {
  // int32_t offset_ms = duration_cast<ms>(t - REFERENCE).count(); if
  // (offset_ms == 100) { ... } }` — A6.guard.member's own shape — has
  // an outer guard naming a SOURCE this unit has no transfer for, and
  // an inner guard naming offset_ms itself against a literal. Read in
  // one pass, the outer guard's arrival order decided the answer: it
  // returned nothing before the inner guard was ever applied.
  // Every fact narrows FIRST, whether or not it is fully read, and the
  // unread ones are judged afterwards against what the narrowing left —
  // the same ordering the parameter path above takes, for the same
  // reason and with the same soundness.
  //
  // A conjunction is descended leaf-wise by narrowWindowByCondition, and
  // [expr.log.and] makes each conjunct true when the conjunction is, so
  // a bound read off one leaf holds whatever the unread leaf says. A
  // leaf naming only a SOURCE never names Var at all and narrows
  // nothing, so applying it changes no window while still being counted
  // unread below.
  //
  // Skipping the fact entirely made the two kinds of conjunct
  // inseparable inside ONE condition: conditionFullyRead answers for the
  // whole guard, so a readable `local == 175` leaf sharing an `&&` with
  // a leaf this unit has no transfer for was never applied, and the
  // pinned-to-one-value escape below could not trigger.
  std::vector<const GuardFact *> Unread;
  for (const GuardFact &Fact : EnclosingConditions) {
    if (!conditionFullyRead(Fact.Cond, &Var, Sources))
      Unread.push_back(&Fact);
    if (Fact.Truth)
      narrowWindowByCondition(Fact.Cond, &Var, *Window);
    else
      narrowWindowByConditionFalse(Fact.Cond, &Var, *Window);
  }
  // An enclosing switch ARM whose scrutinee IS Var. [stmt.switch]
  // transfers control to the label whose constant-expression equals the
  // promoted condition, so inside a case arm Var holds one of exactly
  // that arm's stacked label values — `switch (offset_ms) { case 175:
  // ... offset_ms ... }`, A6.guard.arm's own shape, states {175}. The
  // parameter path above reads the identical facts through signedParam;
  // this reads them through namedVar, which recognizes a LOCAL
  // scrutinee as well as a parameter.
  //
  // Only the case arms are read here. The DEFAULT arm's own "none of the
  // listed values" narrowing is the parameter path's, over a window
  // seeded the same way, and is not restated for a local until a row
  // asks it.
  Window = windowNarrowedByCaseArms(*Window, Var, EnclosingCaseArms);
  if (!Window)
    return std::nullopt;

  // This window seeds from the DECLARED TYPE's full range, so it is a
  // claim only as strong as the guards actually read into it. When an
  // enclosing guard bears on Var but this unit cannot state its bound,
  // the window left here is generally wider than the program proves —
  // and a caller refusing a value against it would report an error the
  // program does not contain. Answer nothing instead, so the site goes
  // undetermined and names the construct it could not read.
  //
  // Unless the readable guards already pinned Var to ONE value. A guard
  // can only remove values from the set a variable ranges over, so a
  // set already down to a single member has nothing left for the unread
  // guard to remove: the window is exactly what the program proves,
  // whether or not that guard is understood. (An EMPTY window is the
  // unreachable-path case, left to the caller's own Lo > Hi reading
  // rather than claimed here.)
  const bool PinnedToOneValue = Window->Lo == Window->Hi;
  if (!Unread.empty() && !PinnedToOneValue)
    return std::nullopt;
  // A guard relating the local to ANOTHER name (`decoded == v`) states
  // no literal bound, so the loop above reads nothing from it — but the
  // relational ledger does, and it already names a local as an operand
  // (RelationalOperand covers any ValueDecl). This is the same
  // tightening block the parameter path above runs, over the same
  // Facts, so a local guarded against a windowed parameter inherits
  // that parameter's window exactly as one parameter guarded against
  // another already does.
  RelationalOperand LocalOperand{&Var, nullptr};
  std::vector<const clang::Expr *> TrueConditions;
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth)
      TrueConditions.push_back(Fact.Cond);
  std::vector<RelationalFact> Facts = collectRelationalFacts(TrueConditions);
  auto OtherOperandWindow =
      [&](const RelationalOperand &Other) -> std::optional<SignedWindow> {
    return relationalOperandLiteralWindow(Context, Other, TrueConditions);
  };
  auto OtherReassigned = [&](const RelationalOperand &Other) -> bool {
    return nameReassignedBetween(Body, Other, {}, UseLoc);
  };
  *Window = relationallyTightenedWindow(LocalOperand, *Window, Facts,
                                        OtherOperandWindow, OtherReassigned);

  // Var HAS an initializer that no reader above this one could read, so
  // the set it ranges over here is UNKNOWN. A type-seeded window is a
  // claim about the flowing set only for a value that genuinely ranges
  // the whole type — an unguarded parameter does, since its declaration
  // is all the program says about it. A LOCAL is different: its
  // initializer decides its value, and when that initializer went
  // unread the declared type is not what the program proved. Answering
  // the type's range here hands the sink a set it never derived, and
  // the containment check then refutes against a window the program
  // does not prove — D7.count's own `int32_t bounded =
  // static_cast<int32_t>(millis % 151);`, whose remainder arm declines
  // because `millis` is a system_clock count no clause positions, so
  // the local carried full int32 into a sink that refuted [0, 150]
  // against it.
  //
  // A guard over that unknown base does not repair it. A guard only
  // REMOVES values, and removing from unknown leaves unknown, so a seed
  // the guards moved on ONE side — `if (n < 5)` taking int32's range to
  // [-2147483648, 4] — is exactly as underived as the untouched seed
  // was, and refuting a value against it is the same wrong answer.
  // Testing only whether ANYTHING narrowed let every such half-narrowed
  // seed through.
  //
  // The one exception is a seed the guards pinned to a SINGLE member (or
  // to a fully-known Exact list): a set already down to its members has
  // nothing left for the unread initializer to disagree about, since
  // control reached this statement and the guard holds here. That is the
  // same singleton escape the Unread-guard block above already draws.
  //
  // Decline otherwise, so the position goes undetermined and names the
  // initializer that blocked it — the same statement LocalWindow.cpp's
  // local-binding-initializer gate already records when its own walk
  // finds no window.
  //
  // A local with NO initializer keeps the type-seeded answer: nothing
  // was read because there is nothing to read, and the declared type IS
  // what the program states about it.
  if (Var.hasInit()) {
    const bool StillTypeSeeded =
        Window->Lo == TypeSeed.Lo || Window->Hi == TypeSeed.Hi;
    const bool PinnedToMembers =
        Window->Lo == Window->Hi ||
        (Window->Exact && !Window->Exact->empty());
    if (StillTypeSeeded && !PinnedToMembers)
      return std::nullopt;
  }
  return Window;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
