#include "DeclaredJudgment/Numeric/Integer.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts.h"
#include "DeclaredJudgment/Numeric/Float.h"
#include "DeclaredJudgment/Numeric/FloatToInt.h"
#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DeclaredJudgment/Numeric/Transfer.h"
#include "DeclaredJudgment/Numeric/TruncGuard.h"
#include "DeclaredRefinement.h"
#include "DerivationTrace.h"
#include "FloatPremise.h"
#include "IntegralCongruence.h"
#include "KernelSeam.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

bool judgeNumericSite(clang::ASTContext &Context, KernelSeam *Seam,
                      const ConstructionSite &Site, const ReportFn &Report) {
  // An rfl::EqualTo/NotEqualTo constraint states a window the same way a
  // Minimum/Maximum pair does (declaredNumericWindow folds all three
  // into one [Lo, Hi]), so a declared set built from them is judged by
  // this same window ladder — `TrueLiteral` is bool's [0, 1] pinned to
  // [1, 1].
  bool WindowOnly = true;
  for (const DeclaredConstraint &Constraint : Site.Declared.Constraints) {
    if (!std::holds_alternative<NumericBound>(Constraint) &&
        !std::holds_alternative<EqualityConstraint>(Constraint)) {
      WindowOnly = false;
      break;
    }
  }
  if (!WindowOnly || Site.Declared.Constraints.empty())
    return false;

  // The DISPATCH seam for the numeric declared-set judgment. The span
  // carries this site's own flowing sub-expression; every reader below
  // records into it without managing spans of its own.
  SpanScope Span("declared-numeric-judgment", Site.Value);

  clang::SourceLocation Loc = Site.Value->getBeginLoc();
  if (Site.Declared.UnderlyingType.isNull()) {
    Report(Loc, "undetermined: " +
                    declineSpan(Context, "declared-set-underlying-sort-not-integer", Site.Value,
                                Site.Value, Site.TargetName +
                                    "'s declared set, whose underlying type "
                                    "is unresolved"));
    return true;
  }
  if (!Site.Declared.UnderlyingType->isIntegerType()) {
    if (isBinaryFloatType(Site.Declared.UnderlyingType)) {
      if (judgeFloatWindowSite(Context, Seam, Site, Report))
        return true;
      Report(Loc, "undetermined: " +
                      declineSpan(Context, "float-flowing-window-not-derived", Site.Value,
                                  Site.Value,
                                  "no finite float window — the value is not "
                                  "a recognized <cmath> or std::pow call, "
                                  "literal, guarded parameter, or "
                                  "straight-line local"));
      return true;
    }
    Report(Loc, "undetermined: " +
                    declineSpan(Context, "declared-set-underlying-sort-not-integer", Site.Value,
                                Site.Value,
                                Site.TargetName + "'s declared set over " +
                                    Site.Declared.UnderlyingType.getAsString()));
    return true;
  }
  std::optional<SignedWindow> DeclaredWindow = declaredNumericWindow(
      Context, Site.Declared.UnderlyingType, Site.Declared.Constraints);
  if (!DeclaredWindow) {
    Report(Loc, "undetermined: " +
                    declineSpan(Context, "declared-set-states-no-window", Site.Value, Site.Value,
                                Site.TargetName +
                                    "'s declared set, carrying no bound or "
                                    "equality constraint"));
    return true;
  }

  // The local the flowing value names, read THROUGH a written cast as
  // well as an implicit one. `static_cast<int32_t>(length)` over a
  // `size_t length = a.size();` is a CXXStaticCastExpr, which
  // IgnoreParenImpCasts leaves in place — so this found no local, no
  // shape in the gate below matched, and a position whose value the
  // local's own initializer states was refused before any derivation ran
  // (A7.xfer.concat's own concat_length_sum row).
  //
  // The cast is not crossed for free: whatever window the local carries
  // is converted through [conv.integral] at the point it is read, which
  // the transfer ladder's own bare-name arm already does. This only
  // decides WHICH local the position is about.
  const clang::VarDecl *FlowingLocal = nullptr;
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Site.Value->IgnoreParenCasts()))
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
      if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var)) {
        FlowingLocal = Var;
        // The flowing value IS a bare name. Note the range that spells
        // it so the binding ledger can resolve a leaf landing here back
        // to this decl — the read side of the ledger, paired with
        // localVarWindowAtUse's recording side.
        noteNameRangeOf(Site.Value, Var);
      }

  TransferredImage FirstPass =
      computeTransferred(Context, Site, Site.Value);
  std::optional<SignedWindow> Transferred = FirstPass.Window;

  // `*opt` / `opt.value()` on a std::optional<T> is a flowing shape this
  // unit reads, the same way a raw pointer's `*p` already is: the
  // contained object's own type bounds it ([basic.fundamental]) and any
  // `*opt <op> literal` guard conjunct narrows it further. Whether the
  // optional is PRESENT at this read is a separate question, owned by
  // OptionalNarrowing.cpp, which reports at this same position when no
  // guard proves has_value() — so admitting the shape here does not
  // weaken the presence claim, it only stops a fully-determined value
  // from going undetermined for want of a window.
  // The shapes below are exactly the ones flowingWindow has a reader
  // for. `*u` on a smart pointer and `*it` on an iterator are an
  // OVERLOADED operator*, a CXXOperatorCallExpr — not the UnaryOperator
  // a raw pointer's `*p` is — and `d->value` / `it->second` is a
  // MemberExpr over the receiver's own operator->(). Each was already
  // read by flowingWindow and each was refused HERE, before that reader
  // ran, so a fully-guarded value went undetermined for want of an
  // entry in this list. Whether the receiver may be read at all stays a
  // separate question: NullDereference.cpp reports at this same
  // position when nothing proves it non-null.
  //
  // A SEQUENCE read is a flowing shape on the same footing. `v[0]` is
  // one element of a named container and `v.size()` is its length —
  // together the two halves of a sequence's own set — and flowingWindow
  // derives both. Neither was listed here, so a construction whose
  // whole flowing value was a sequence read went undetermined at this
  // gate before any window derivation ran. Whether index K is in bounds
  // stays a separate question, GuardedIndex.cpp's, reported at this
  // same position.
  if (!isLiteralExpr(Site.Value) && !signedParam(Site.Value) &&
      !(FlowingLocal && Site.Body) && !Transferred &&
      !isRawPointerDerefExpr(Site.Value) &&
      !optionalDerefTarget(Site.Value) &&
      !sequenceElementTarget(Site.Value).Container &&
      !sequenceLengthTarget(Site.Value) &&
      !slotReadTarget(Site.Value).Container &&
      // A STRUCTURED BINDING name is a flowing shape on the same footing:
      // [dcl.struct.bind] binds the i-th name to the i-th element, so the
      // construction that built the decomposed value states what the name
      // holds. A BindingDecl is not a VarDecl, so the flowing-local test
      // above never sees one, and without an entry here a binding name
      // was refused at this gate before any derivation ran.
      !isStructuredBindingName(Site.Value) &&
      // A REFINED MEMBER read — `p.a`, `p.a.value_` for `struct P { Age
      // a; }`. [class.mem] makes the member's declared type the statement
      // about what every well-formed object holds there, so the read
      // carries that refinement's set; flowingWindow derives it. Without
      // an entry here the read was refused at this gate before any
      // derivation ran, and A8.sink.dead's three `p.a` positions went
      // undetermined against a window the declaration already states.
      !isRefinedMemberRead(Context, Site.Value) &&
      !overloadedStarTarget(Site.Value) &&
      !optionalArrowTarget(Site.Value).Opt) {
    Report(Loc, "undetermined: " +
                    declineSpan(Context, "flowing-value-shape-not-read", Site.Value, Site.Value,
                                "neither a literal nor a single windowed "
                                "local — the two straight-line shapes this "
                                "judgment reads"));
    return true;
  }

  if (std::optional<int64_t> Literal = integerLiteralValue(Site.Value)) {
    if (*Literal < DeclaredWindow->Lo || *Literal > DeclaredWindow->Hi) {
      Report(Loc, "declared-refinement-value-out-of-range: " +
                      Site.TargetName + "'s value " + std::to_string(*Literal) +
                      " is outside its declared window " +
                      windowSpelling(*DeclaredWindow) +
                      " (a decided defect, not an open question — both the "
                      "value and the declared window are compile-time "
                      "constants)");
    } else {
      Span.answered("{" + std::to_string(*Literal) + "}");
    }
    return true;
  }

  std::optional<SignedWindow> Flowing;
  if (Transferred) {
    Flowing = Transferred;
  } else if (FlowingLocal && Site.Body && !isLiteralExpr(Site.Value) &&
             !signedParam(Site.Value)) {
    Flowing = localVarWindowAtUse(Context, *Site.Body, *FlowingLocal,
                                  Site.Value->getBeginLoc());
    if (!Flowing)
      Flowing = loopCounterWindowAt(Context, *Site.Body, *FlowingLocal,
                                    Site.Value->getBeginLoc(),
                                    Site.EnclosingConditions,
                                    Site.EnclosingCaseArms);
    if (!Flowing)
      Flowing = loopAccumulatorWindowAfter(Context, *Site.Body, *FlowingLocal,
                                           Site.Value->getBeginLoc(),
                                           Site.EnclosingConditions,
                                           Site.EnclosingCaseArms);
    if (!Flowing && FlowingLocal->hasInit() &&
        isSingleAssignmentLocal(*FlowingLocal, *Site.Body) &&
        !localNamedInAnyCondition(*FlowingLocal, Site.EnclosingConditions)) {
      // The single-assignment SECOND PASS: this derives the local's
      // value from its own initializer, so it is a binding derivation
      // and the ledger records it. The span computeTransferred opens is
      // the one that holds the walk, so the note is made from inside it.
      TransferredImage SecondPass = computeTransferredForBinding(
          Context, Site, FlowingLocal->getInit()->IgnoreParenImpCasts(),
          FlowingLocal);
      Flowing = SecondPass.Window;
    }
    // Nothing above read where the local's value came FROM. The guards
    // enclosing the use still say what it is HERE — `if (decoded >= 0
    // && decoded <= 150)` proves [0, 150] for `decoded` inside the arm
    // whether the value arrived from a call, a join of two branch
    // assignments, or anywhere else, and an unguarded local still
    // carries its declared type's own range ([basic.fundamental]).
    // Last, so every tighter derivation above wins when it answers.
    //
    // Skipped when the two arms below (a trunc-equality-guarded cast
    // from an unbounded double, a float-to-integer conversion) name the
    // flowing set: each states the operand's OWN set — 'ℤ within
    // double's range', the destination type by name — which is the
    // truer sentence for that value than the destination type's own
    // numeric range this fallback would spell.
    if (!Flowing &&
        !truncEqualityGuardedUnboundedCast(Context, Site.Value, *FlowingLocal,
                                           Site.EnclosingConditions) &&
        !floatToIntOutcome(Context, Site, Site.Value))
      Flowing = guardedLocalWindow(Context, *FlowingLocal,
                                   Site.EnclosingConditions,
                                   Site.EnclosingCaseArms, Site.Body,
                                   Site.Value->getBeginLoc());
    // An enclosing `if` GUARD on this local states a fact the derivation
    // readers do not read, exactly as a switch arm does. Only
    // guardedLocalWindow folds those guards, and it runs LAST — so a
    // local whose value a tighter reader DID derive reached the sink with
    // the guard's bound missing: `int32_t v = m.at("k"); if (v >= 0 && v
    // <= 150) return Age{v};` (A8.guard.lt, A8.guard.truthy,
    // A8.seed.conversion, A8.seed.library) had the map arm answer
    // int32_t's own range and the guard's [0, 150] dropped on the floor.
    //
    // [expr.log.and] makes every conjunct of a held condition true, and
    // narrowWindowByCondition applies whichever leaves name this local —
    // so folding here only REMOVES values the guard proves absent. That
    // is sound over any window, however it was derived, and it is the
    // same fold guardedLocalWindow performs over its type seed.
    if (Flowing) {
      for (const GuardFact &Fact : Site.EnclosingConditions) {
        if (Fact.Truth)
          narrowWindowByCondition(Fact.Cond, FlowingLocal, *Flowing);
        else
          narrowWindowByConditionFalse(Fact.Cond, FlowingLocal, *Flowing);
      }
      if (Flowing->Lo > Flowing->Hi)
        return true;
      // An Exact scatter the guards narrowed must drop the members the
      // narrowing excluded, or the set names values the guard disproved.
      if (Flowing->Exact) {
        std::vector<int64_t> Kept;
        for (int64_t Member : *Flowing->Exact)
          if (Member >= Flowing->Lo && Member <= Flowing->Hi)
            Kept.push_back(Member);
        if (Kept.empty())
          return true;
        Flowing->Exact = std::move(Kept);
      }
    }
    // Whichever reader above answered, an enclosing switch ARM on this
    // local still states a fact none of them read. Only guardedLocalWindow
    // folded the arms, and it runs LAST — so a local whose value a
    // tighter reader DID derive reached the sink with the arm's fact
    // missing. [stmt.switch] pins the scrutinee to the arm's own labels
    // inside the arm, and that holds however the value was derived.
    if (Flowing)
      Flowing = windowNarrowedByCaseArms(*Flowing, *FlowingLocal,
                                         Site.EnclosingCaseArms);
    // Every reader in this branch answered about the LOCAL, not about the
    // expression at this position. When the position spells a WRITTEN
    // cast around that local, [conv.integral] p3 decides what crosses it —
    // "the unique value of the destination type that is congruent to the
    // source integer modulo 2^N" — so the local's window is read THROUGH
    // the conversion rather than carried past it. The identity where the
    // window already fits, a reduction where it does not. Applied
    // innermost-first, since a two-cast spelling converts in that order.
    if (Flowing) {
      std::vector<clang::QualType> Destinations;
      for (const clang::Expr *Layer = Site.Value->IgnoreParens();
           const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(Layer);
           Layer = Cast->getSubExpr()->IgnoreParens())
        Destinations.push_back(Cast->getType());
      for (auto Dest = Destinations.rbegin(); Dest != Destinations.rend();
           ++Dest) {
        if (!(*Dest)->isIntegerType() || (*Dest)->isBooleanType())
          continue;
        Flowing = integralConversionWindow(Context, *Flowing, *Dest);
        if (!Flowing)
          break;
      }
    }
  } else {
    Flowing = flowingWindow(Context, Site.Value, Site.EnclosingConditions,
                            Site.EnclosingCaseArms, Site.Body);
  }
  if (!Flowing) {
    if (FlowingLocal && Site.Body &&
        truncEqualityGuardedUnboundedCast(Context, Site.Value, *FlowingLocal,
                                          Site.EnclosingConditions)) {
      Report(Loc, "declared-refinement-containment-refuted: a value of type "
                  "'ℤ within double's range' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      windowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }
    // A float-to-integer conversion the truncated-window arm did not
    // answer ([conv.fpint]). Two outcomes it can still name: the
    // truncated value provably cannot be represented, so no value set
    // exists at all; or the operand is an unbounded double, so nothing
    // narrower than the destination type's own range is claimable and
    // that range escapes every declared window narrower than it.
    if (std::optional<FloatToIntOutcome> Conversion =
            floatToIntOutcome(Context, Site, Site.Value)) {
      if (Conversion->Undefined) {
        Report(Loc, "the conversion of " + Conversion->OperandText + " to " +
                        Conversion->DestinationName +
                        " is undefined behavior ([conv.fpint]) — no value set "
                        "exists");
        return true;
      }
      Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                      Conversion->DestinationName +
                      "' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      windowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }

    // The flowing local named a value no reader could window. The
    // operand the derivation stopped on is the flowing expression
    // itself; what it held is its declared type's own sort, which is
    // everything narrower than it that was NOT proved.
    // Through projectedSentence: a reader below this dispatcher — the
    // transfer ladder, and the instant difference below that — may have
    // named the gate that actually blocked, on the operand that blocked
    // it. The specification makes the deepest declined span's projection
    // the printed sentence. Untraced, the projection is empty and this
    // site's own sentence stands byte-identical.
    std::string Sentence = projectedSentence(declineSpan(
        Context, "flowing-window-not-derived", Site.Value, Site.Value,
        "no window — " + Site.Value->getType().getAsString() +
            " unnarrowed by any reader"));
    // THE BINDING LEDGER's read side. The sentence above is already
    // fixed — the projection reads the MAIN root and the chain never
    // changes it. What the chain adds is the derivation this read never
    // walked: when the leaf stopped at the bare name this judgment is
    // flowing, the name's own binding statement holds the construct that
    // actually blocked, and reclaiming it is what makes ONE explain run
    // name the true blocker instead of "the name held nothing".
    if (FlowingLocal)
      reclaimBindingChainFor(FlowingLocal, Site.Value);
    else
      reclaimBindingChain();
    Report(Loc, "undetermined: " + Sentence);
    return true;
  }
  if (Flowing->Lo > Flowing->Hi)
    return true;
  if (Flowing->Exact) {
    bool AllAdmitted = true;
    for (int64_t Member : *Flowing->Exact) {
      if (Member < DeclaredWindow->Lo || Member > DeclaredWindow->Hi) {
        AllAdmitted = false;
        break;
      }
    }
    if (!AllAdmitted) {
      // A SINGLETON is a decided defect, not a containment question. The
      // derivation named ONE value and the declared window is two
      // compile-time constants, so nothing about the answer is open —
      // which is the same standing the integer-literal arm above has, and
      // it speaks the value-out-of-range sentence. A derived singleton
      // reaching here spoke the containment sentence instead ("a value of
      // type '{200}' is not assignable to…"), describing a decided fact
      // as an unresolved subset question and naming the set where the
      // corpus names the POSITION: every A8.xfer row's marker reads
      // `m.at("a") is 200; Age admits [0, 150]`.
      //
      // A MULTI-member set keeps the containment sentence: more than one
      // value flows, some admitted and some not, and which one arrives is
      // exactly the open question that sentence states.
      if (Flowing->Exact->size() == 1) {
        Report(Loc, valueOutOfRangeSentence(
                        Context, Site.Value, Site.Declared,
                        std::to_string(Flowing->Exact->front()),
                        windowSpelling(*DeclaredWindow)));
        return true;
      }
      Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                      exactSetSpelling(*Flowing->Exact) +
                      "' is not assignable to type '" +
                      declaredTypeName(Site.Declared) + "' (" +
                      windowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
    } else {
      Span.answered(exactSetSpelling(*Flowing->Exact));
    }
    return true;
  }
  if (!Seam || !Seam->IsLive()) {
    Report(Loc, "undetermined: " +
                    declineSpan(Context, "kernel-seam-not-live", Site.Value, Site.Value,
                                windowSpelling(*Flowing) +
                                    ", unasked against " + Site.TargetName +
                                    "'s declared window " +
                                    windowSpelling(*DeclaredWindow)));
    return true;
  }
  // The flowing set is the hull MINUS whatever an inequality guard
  // excluded from its interior. The kernel already holds that shape —
  // encodeForm's `.Difference` — so the exclusion is asked rather than
  // dropped: asking the bare hull would put values in the question that
  // the derivation proved absent, and could refute an assignment no
  // value witnesses.
  std::string FlowingWire =
      Flowing->Excluded.empty()
          ? windowWire(Flowing->Lo, Flowing->Hi)
          : windowMinusOneOfWire(Flowing->Lo, Flowing->Hi, Flowing->Excluded);
  std::string DeclaredWire =
      windowWire(DeclaredWindow->Lo, DeclaredWindow->Hi);
  std::optional<std::string> Answer =
      Seam->Ask2("kernel_scalar_subset", FlowingWire, DeclaredWire);
  if (!Answer) {
    Report(Loc, "undetermined: " +
                    declineSpan(Context, "kernel-subset-question-unanswered", Site.Value, Site.Value,
                                windowSpelling(*Flowing) +
                                    ", asked against " +
                                    windowSpelling(*DeclaredWindow)));
    return true;
  }
  if (Answer->find(R"("subset":true)") == std::string::npos) {
    // The same singleton routing the Exact arm above takes. A window
    // whose two endpoints coincide names ONE value just as an Exact set
    // of one member does — windowSpelling already prints it `{N}` — so it
    // is the same decided defect and speaks the same sentence. Reached
    // when the derivation pinned the value through the hull rather than
    // through a scatter (a guard equality, a conversion image).
    if (Flowing->Lo == Flowing->Hi && Flowing->Excluded.empty()) {
      Report(Loc, valueOutOfRangeSentence(Context, Site.Value, Site.Declared,
                                          std::to_string(Flowing->Lo),
                                          windowSpelling(*DeclaredWindow)));
      return true;
    }
    Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                    windowSpelling(*Flowing) + "' is not assignable to type '" +
                    declaredTypeName(Site.Declared) + "' (" +
                    windowSpelling(*DeclaredWindow) +
                    ") — the flowing set admits values outside the declared "
                    "set");
    return true;
  }
  Span.answered(windowSpelling(*Flowing));
  return true;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
