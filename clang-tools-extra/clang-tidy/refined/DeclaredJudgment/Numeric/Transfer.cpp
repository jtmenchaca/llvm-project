#include "DeclaredJudgment/Numeric/Transfer.h"
#include "DeclaredJudgment/Numeric/Boolean.h"
#include "DeclaredJudgment/Numeric/SequenceWrites.h"
#include "DeclaredJudgment/Numeric/TransferArms.h"
#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "DeclaredJudgment/FlowFacts/GuardNaming.h"
#include "DeclaredJudgment/FlowFacts/LoopWindows.h"
#include "DeclaredJudgment/FlowFacts/MapRead.h"
#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DeclaredJudgment/FlowFacts/SingleAssignment.h"
#include "DeclNames.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
#include "IntegralCongruence.h"
#include "StringMethodWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// The same-TU function whose returned CONTAINER an expression reads
/// through, or nullptr.
///
/// `helper(x).size()` and `helper(x)["k"]` both ask about a container
/// the CALLEE built. No reader carries a callee's container contents
/// back to its call site — the callee walk substitutes call-site
/// argument windows into a returned scalar expression and has nothing to
/// say about a returned map or vector — so the read declines, and the
/// construct that owes the derivation is the callee rather than the read
/// asking for it. Naming it puts the right construct at the head of the
/// queue.
///
/// Only for a callee with a body in THIS translation unit: a library
/// function's own internals are not this unit's construct, the same
/// system-header boundary CallResultWindow.cpp draws.
static const clang::FunctionDecl *
containerCalleeBehind(clang::ASTContext &Context, const clang::Expr *Root) {
  if (!Root)
    return nullptr;
  // Walk down through the reads a container result is asked about — the
  // member call (`size()`, `at(k)`), the subscript, and the casts and
  // parentheses around either — to the call underneath.
  const clang::Expr *Cursor = Root->IgnoreParenCasts();
  for (int Steps = 0; Steps < 6; ++Steps) {
    if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(Cursor)) {
      Cursor = Member->getImplicitObjectArgument()->IgnoreParenCasts();
      continue;
    }
    if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(Cursor);
        Op && Op->getOperator() == clang::OO_Subscript &&
        Op->getNumArgs() == 2) {
      Cursor = Op->getArg(0)->IgnoreParenCasts();
      continue;
    }
    if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Cursor)) {
      Cursor = Member->getBase()->IgnoreParenCasts();
      continue;
    }
    // A LOCAL holding the call's result — `auto result = helper(x);` then
    // `result.size()`. The container is still the callee's; the name only
    // moved it.
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Cursor)) {
      const auto *Local = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
      if (Local && Local->isLocalVarDecl() && Local->hasInit()) {
        Cursor = Local->getInit()->IgnoreParenCasts();
        continue;
      }
      break;
    }
    // The construction and materialization wrappers a returned class
    // value arrives under on its way into a name.
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Cursor)) {
      Cursor = Cleanups->getSubExpr()->IgnoreParenCasts();
      continue;
    }
    if (const auto *Bound = clang::dyn_cast<clang::CXXBindTemporaryExpr>(Cursor)) {
      Cursor = Bound->getSubExpr()->IgnoreParenCasts();
      continue;
    }
    if (const auto *Materialize =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Cursor)) {
      Cursor = Materialize->getSubExpr()->IgnoreParenCasts();
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor);
        Construct && Construct->getNumArgs() == 1) {
      Cursor = Construct->getArg(0)->IgnoreParenCasts();
      continue;
    }
    break;
  }
  const auto *Call = clang::dyn_cast<clang::CallExpr>(Cursor);
  if (!Call)
    return nullptr;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || !Callee->hasBody())
    return nullptr;
  if (Context.getSourceManager().isInSystemHeader(
          Callee->getBody()->getBeginLoc()))
    return nullptr;
  // A SCALAR return is what the callee walk already reads; the gap this
  // names is a returned container.
  clang::QualType Returned = Callee->getReturnType().getNonReferenceType();
  if (!Returned->getAsCXXRecordDecl())
    return nullptr;
  return Callee;
}

/// The one ladder body. BindingVar is the local whose initializer this
/// run is deriving, when the run IS a binding derivation — the ledger
/// note is the only thing it changes; every derived value is identical
/// either way.
static TransferredImage computeTransferredImpl(clang::ASTContext &Context,
                                               const ConstructionSite &Site,
                                               const clang::Expr *Root,
                                               const clang::VarDecl *BindingVar) {
  std::function<TransferredImage(const clang::Expr *)> compute;
  // Declared ahead of readMap and operandWindow both: the map arm hands
  // a stored value's own expression back to the full ladder, and the
  // boolean arm hands its integer-operand sub-question back the same
  // way, neither of which can name operandWindow before it exists.
  OperandWindowFn operandWindow;
  // An ASSOCIATIVE-container read — `m.at(k)`, `m[k]`, `it->second`,
  // `m.size()`, `m.count(k)`. The one reader both the operand ladder and
  // the root ladder consult, so a map read carries the same set whether
  // it stands alone (`return Age{m.at("a")}`) or under an operator
  // (`m.at("a") + 1`). Without it every A8 row's own map lookup reached
  // the wide fallbacks below, which answer nothing for a shape none of
  // them reads.
  auto readMap = [&](const clang::Expr *E) -> std::optional<SignedWindow> {
    if (!E)
      return std::nullopt;
    if (MapValueRead Read = mapValueTarget(E, Site.Body); Read.Container) {
      // What a `m[k] = expr` before this read STORED at this key is a
      // tighter and truer statement than the mapped type's own range —
      // [map.access] plus [expr.ass] make the stored value exactly that
      // expression's. Read first, so a fully-known write answers its own
      // value rather than the type's whole set.
      if (Site.Body && Read.KeyIsLiteral) {
        // A COPY-CONSTRUCTED map has no write of its own; what it holds
        // at this key is what the SOURCE holds, since
        // [container.requirements.general] leaves `u == v` after a copy
        // and that equality means the same elements. The write to read
        // is therefore the source's.
        const clang::ValueDecl *Holder = Read.Container;
        if (const clang::ValueDecl *Copied = mapCopySource(Holder))
          Holder = Copied;
        if (const clang::Expr *Written = lastWriteToKey(
                *Site.Body, *Holder, Read.KeyLiteral,
                E->getBeginLoc(), Context.getSourceManager())) {
          if (std::optional<SignedWindow> Stored =
                  operandWindow(Written->IgnoreParenImpCasts()))
            return Stored;
        }
      }
      if (std::optional<SignedWindow> Mapped = mapValueWindow(
              Context, Read, Site.EnclosingConditions, Site.Body,
              E->getBeginLoc()))
        return Mapped;
    }
    if (SetElementRead Element = setElementTarget(E); Element.Container) {
      if (std::optional<SignedWindow> Read = setElementWindow(
              Context, Element, Site.EnclosingConditions, Site.Body,
              E->getBeginLoc()))
        return Read;
    }
    if (const clang::ValueDecl *Counted = mapCountTarget(E)) {
      // A `std::set` a SET OPERATION wrote holds the members [set.union]
      // / [set.intersection] / [set.difference] each state outright over
      // the two input ranges, and its count is how many members that
      // list has. The count reader below reads no such statement — it
      // counts `m[k] = v` writes, of which a set filled through
      // `std::inserter(out, out.begin())` has none — so it reached its
      // own untouched seed and declined, and A8.xfer.setalgebra's
      // `Age{static_cast<int32_t>(out.size())}` derived nothing although
      // both input constructions name every member.
      //
      // Asked BEFORE the count reader so the clauses answer where they
      // apply, and only for a LOCAL: no statement here wrote a parameter
      // set, and the count reader's own guard folding answers for it.
      if (Site.Body)
        if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Counted);
            Local && Local->isLocalVarDecl())
          if (std::optional<SequenceElements> Algebra =
                  setAlgebraElementWindow(
                      *Site.Body, *Local, operandWindow,
                      Site.EnclosingConditions, Site.Body, E->getBeginLoc(),
                      Context.getSourceManager()))
            return SignedWindow{Algebra->Length, Algebra->Length,
                                std::vector<int64_t>{Algebra->Length}};
      return mapCountWindow(Context, E, Counted, Site.EnclosingConditions,
                            Site.Body, E->getBeginLoc());
    }
    return std::nullopt;
  };
  OperandWindowFn readOperand = [&](const clang::Expr *Operand)
      -> std::optional<SignedWindow> {
    Operand = Operand->IgnoreParenImpCasts();
    if (std::optional<int64_t> Literal = integerLiteralValue(Operand))
      return SignedWindow{*Literal, *Literal, std::vector<int64_t>{*Literal}};
    // A BOOL operand carries the {0} / {1} / {0, 1} set [conv.prom]/6
    // gives it. Read before the local/parameter arms below: those key on
    // signedIntegerWindow, which declines bool by name, so a bool local
    // and a bool parameter both answered nothing here and every operator
    // over them went undetermined.
    if (isBooleanValued(Operand))
      if (std::optional<SignedWindow> Boolean =
              booleanWindow(Context, Site, Operand, operandWindow))
        return Boolean;
    // A sequence element read standing as an OPERAND — `v.back() + 1`,
    // `v[0] > 5`. The same reader the root arm consults, so a nested
    // element read is not left to the wide fallbacks below.
    if (std::optional<SignedWindow> Sequence = transferSequenceOperation(
            Operand, operandWindow, Site.EnclosingConditions, Site.Body))
      return Sequence;
    if (std::optional<SignedWindow> Bound =
            bindingElementWindow(Operand, operandWindow, Site.Body))
      return Bound;
    // A map read standing as an OPERAND — `m.at("a") + 1`,
    // `m.count(k) > 0`, `static_cast<int32_t>(m.size()) - 1`. The same
    // reader the root arm consults, so a nested map read is not left to
    // the wide fallbacks below.
    if (std::optional<SignedWindow> Mapped = readMap(Operand))
      return Mapped;
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Operand))
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var) &&
            Site.Body) {
          // Whatever derives this local's value, an enclosing switch ARM
          // on it still pins the scrutinee to that arm's own labels
          // ([stmt.switch]) — a fact none of the derivations below reads,
          // and one that is lost if the derived window leaves here
          // unnarrowed. A6.guard.arm's own `unsigned day =
          // w.c_encoding();` derives the return type's full range and is
          // read inside `case 6:`, where the program proves {6}.
          auto underArms =
              [&](std::optional<SignedWindow> Derived)
              -> std::optional<SignedWindow> {
            if (!Derived)
              return std::nullopt;
            return windowNarrowedByCaseArms(*Derived, *Var,
                                            Site.EnclosingCaseArms);
          };
          if (std::optional<SignedWindow> Direct = localVarWindowAtUse(
                  Context, *Site.Body, *Var, Operand->getBeginLoc()))
            return underArms(Direct);
          if (Var->hasInit() && isSingleAssignmentLocal(*Var, *Site.Body) &&
              !localNamedInAnyCondition(*Var, Site.EnclosingConditions) &&
              compute)
            return underArms(
                compute(Var->getInit()->IgnoreParenImpCasts()).Window);
          return std::nullopt;
        }
    return flowingWindow(Context, Operand, Site.EnclosingConditions,
                         Site.EnclosingCaseArms, Site.Body);
  };
  operandWindow = readOperand;

  compute = [&](const clang::Expr *R) -> TransferredImage {
    TransferredImage Out;
    // A BOOL-VALUED root — `!b`, `a && b`, `true != f`, a bare bool
    // name — carries the two-point set [conv.prom]/6 names, before any
    // integer arm below is consulted. The integer arms peel implicit
    // casts, so a bool under an IntegralCast would otherwise reach them
    // as a shape none of them reads.
    //
    // Read through the WRITTEN casts as well as the implicit ones:
    // `static_cast<int>(!b)` is a CXXStaticCastExpr whose own type is
    // int, which IgnoreParenImpCasts leaves in place, so the bool
    // underneath is invisible to every arm that peels implicit casts
    // only. The cast itself needs no reduction here — a bool's two
    // values, 0 and 1, are representable in every integer destination
    // and in binary64 alike, so the set crosses unchanged.
    if (isBooleanValued(R->IgnoreParenCasts())) {
      Out.Window =
          booleanWindow(Context, Site, R->IgnoreParenCasts(), operandWindow);
      if (Out.Window)
        return Out;
    }
    // A STRUCTURED BINDING name over a sequence — `auto [a, b, c] =
    // std::array<int32_t, 3>{1, 2, 3}` binds `a` to the first element
    // ([dcl.struct.bind]). Read before the bare-name arm far below,
    // which reads a VarDecl and a BindingDecl is not one, so a binding
    // name reached that arm as a shape it does not read.
    if (std::optional<SignedWindow> Bound =
            bindingElementWindow(R, operandWindow, Site.Body)) {
      Out.Window = Bound;
      return Out;
    }
    // An element read under an enclosing `all_of` guard: [alg.all.of]
    // makes the guard true exactly when the predicate holds for EVERY
    // element, so any element read inside the then-branch carries the
    // predicate's own window. Read before the construction-reading arm
    // below, which answers nothing for a container built from
    // unwindowed values — precisely the case the guard states.
    if (std::optional<SignedWindow> Guarded = allOfElementWindow(
            elementReadContainer(R), Site.EnclosingConditions)) {
      Out.Window = Guarded;
      return Out;
    }
    // A SEQUENCE operation — `v.back()`, `v.front()`, `v.at(i)`,
    // `std::accumulate` over a whole container, `std::max({a, b, c})`.
    // Read BEFORE transferCall: that arm's bodiless-callee fallback
    // answers the callee's own return TYPE for a std:: template it has no
    // model for, which for an int32_t-returning element read is the whole
    // int32_t sort — a set the construction does not prove, standing in
    // for a value the braced initializer states exactly. That wide answer
    // is what refused `Age{v.back()}` over elements guarded to [0, 9].
    if (std::optional<SignedWindow> Sequence = transferSequenceOperation(
            R, operandWindow, Site.EnclosingConditions, Site.Body)) {
      Out.Window = Sequence;
      return Out;
    }
    // An ASSOCIATIVE-container read — `m.at(k)`, `m[k]`, `it->second`
    // through an iterator bound from `find`/`try_emplace`, `m.size()`,
    // `m.count(k)`. Read BEFORE transferCall for exactly the reason the
    // sequence arm above is: that arm's bodiless-callee fallback answers
    // the callee's own return TYPE for a std:: template it has no model
    // for, which for `std::map<std::string, Age>::at` is the bare
    // `rfl::Validator<...>` reference rather than Age's own declared
    // window, and for `size()` is the whole size_type range rather than
    // the count the guards state.
    if (std::optional<SignedWindow> Mapped = readMap(R)) {
      Out.Window = Mapped;
      return Out;
    }
    // `std::get<0>(t)` / `std::get<0>(t).value_` — one SLOT of a named
    // tuple, pair, or variant. Read BEFORE transferCall for the same
    // reason the sequence arm is: that arm's bodiless-callee fallback
    // answers `std::get`'s own declared return type, which for a
    // refined slot is the whole underlying integer sort rather than the
    // refinement's own window. [tuple.elem] gives the read a reference
    // to the I-th element, so the SLOT's type is what it carries.
    if (SlotRead Slot = slotReadTarget(R); Slot.Container) {
      Out.Window =
          slotReadWindow(Context, Slot, Site.EnclosingConditions);
      if (Out.Window)
        return Out;
    }
    if (const auto *Call =
            clang::dyn_cast<clang::CallExpr>(R->IgnoreParenImpCasts())) {
      Out = transferCall(Context, Site, Call, operandWindow);
      if (Out.Window)
        return Out;
    }
    if (const auto *Ternary = clang::dyn_cast<clang::ConditionalOperator>(
            R->IgnoreParenImpCasts())) {
      Out.Window = transferTernary(Context, Site, Ternary, operandWindow);
      if (Out.Window)
        return Out;
    }
    if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(
            R->IgnoreParenImpCasts())) {
      Out.Window = transferValueOr(Context, Site, Member);
      if (Out.Window)
        return Out;
    }
    if (const auto *Neg =
            clang::dyn_cast<clang::UnaryOperator>(R->IgnoreParens())) {
      Out.Window = transferUnaryMinus(Neg, operandWindow);
      if (Out.Window)
        return Out;
    }
    if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
            R->IgnoreParenImpCasts())) {
      Out.Window = transferBinary(Context, Site, Bin, operandWindow);
      if (Out.Window)
        return Out;
    }
    Out.Window = transferSubscript(R, operandWindow, Site.Body,
                                   Site.EnclosingConditions);
    if (Out.Window)
      return Out;
    // `s.size()` / the find family on a std::string receiver
    // ([string.capacity], [string.find]): StringMethodWindows.h's own
    // stringMethodResultWindow, which already answers both the
    // literal-receiver case (an exact length or an exact found index)
    // and the unknown-receiver case (size_type's own non-negative
    // range; a find's own position-or-npos range).
    //
    // Read through IgnoreParenCasts rather than IgnoreParenImpCasts:
    // a size_type result reaches an int32_t/double declared position
    // through a written `static_cast`, which is a CXXStaticCastExpr —
    // an EXPLICIT cast IgnoreParenImpCasts leaves in place, so the
    // arms above never see the member call underneath it. This is the
    // same read transferStringByte takes just below, for the same
    // reason its own comment states. The explicit cast's own value is
    // the operand's value here: every recognized result is a
    // size_type, and both destinations (int32_t via [conv.integral],
    // double via [conv.fpint]'s inverse) carry these magnitudes
    // unchanged, so the window crosses the cast as it stands.
    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
            R->IgnoreParenCasts())) {
      // A `.size()` receiver a counted loop appended one literal to is
      // fully known: the loop's own trip count times the literal's byte
      // count, enumerated to the exact scatter. Read BEFORE
      // stringMethodResultWindow, whose non-literal-receiver arm answers
      // size_type's whole non-negative range for exactly this receiver —
      // a true statement, but a hull where the construction owes its
      // set, so it would swallow the tighter answer if consulted first.
      if (Site.Body) {
        const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
        if (Method && simpleName(Method) == "size" &&
            MemberCall->getNumArgs() == 0) {
          if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                  MemberCall->getImplicitObjectArgument()
                      ->IgnoreParenImpCasts())) {
            if (const auto *Receiver =
                    clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
              if (Receiver->isLocalVarDecl()) {
                Out.Window = appendLoopStringLengthAt(
                    Context, *Site.Body, *Receiver,
                    MemberCall->getBeginLoc(), Site.EnclosingConditions,
                    Site.EnclosingCaseArms);
                if (Out.Window)
                  return Out;
              }
            }
          }
        }
      }
      Out.Window = stringMethodResultWindow(MemberCall);
      if (Out.Window)
        return Out;
    }
    Out.Window = transferStringByte(Context, Site, R, operandWindow);
    if (Out.Window)
      return Out;

    // A bare NAME as the whole flowing value, read through any written
    // cast. Measured (`pnpm cpp:ast:dump ... A3.xfer.length.cpp`,
    // size_outside and emoji_size_outside): `static_cast<int32_t>(n)`
    // and `static_cast<double>(n)` arrive as CXXStaticCastExpr over a
    // DeclRefExpr naming a local, and an EXPLICIT cast is left in place
    // by IgnoreParenImpCasts — so every arm above, each of which peels
    // only implicit casts, looks straight past the name underneath and
    // this ladder answered nothing for a value that is simply a local.
    // operandWindow already reads exactly this shape (a local's window
    // at the use, then its single-assignment initializer through this
    // same ladder); it was reachable only as an OPERAND of one of the
    // arms above, never as the root.
    //
    // The written cast is not crossed for free. An explicit cast to an
    // INTEGER type applies [conv.integral] p3 — "the result is the
    // unique value of the destination type that is congruent to the
    // source integer modulo 2^N" (specifications/cpp/source/
    // expressions.tex lines 1013-1018) — so the name's own window is
    // read THROUGH that conversion, not carried past it. When the
    // window already fits the destination the conversion is the
    // identity and the window crosses unchanged, which is the shape
    // every widening `static_cast<int32_t>(n)` in the corpus takes; a
    // narrowing one (`static_cast<uint8_t>(300)`) reduces, giving the
    // clause's own unique value {44}. A cast to a NON-integer
    // destination (the `static_cast<double>(n)` this arm also serves)
    // carries the operand's magnitudes unchanged, [conv.fpint]'s
    // inverse, and needs no reduction.
    if (const auto *Ref =
            clang::dyn_cast<clang::DeclRefExpr>(R->IgnoreParenCasts())) {
      if (clang::isa<clang::VarDecl>(Ref->getDecl())) {
        Out.Window = operandWindow(Ref);
        if (Out.Window) {
          // The written casts, collected outermost-first while peeling
          // and then applied in reverse — the INNERMOST conversion
          // happens first, and a two-cast spelling like
          // `static_cast<int32_t>(static_cast<unsigned>(d))` reduces in
          // that order or reports a different set than the program
          // computes.
          std::vector<clang::QualType> Destinations;
          for (const clang::Expr *Layer = R->IgnoreParens();
               const auto *Cast =
                   clang::dyn_cast<clang::ExplicitCastExpr>(Layer);
               Layer = Cast->getSubExpr()->IgnoreParens())
            Destinations.push_back(Cast->getType());
          for (auto Dest = Destinations.rbegin(); Dest != Destinations.rend();
               ++Dest) {
            if (!(*Dest)->isIntegerType() || (*Dest)->isBooleanType())
              continue;
            std::optional<SignedWindow> Converted =
                integralConversionWindow(Context, *Out.Window, *Dest);
            if (!Converted)
              return TransferredImage{};
            Out.Window = Converted;
          }
        }
      }
      return Out;
    }

    // Every arm above reads ONE syntactic shape. A root that is none of
    // them — `*opt`, `opt.value()`, `*p` on a raw pointer — still has a
    // window flowingWindow already derives, and readOperand already
    // consults it for exactly these shapes when they appear as an
    // OPERAND. As the ROOT they were unreachable: this ladder ended at
    // the bare-DeclRefExpr arm, so a construction whose whole flowing
    // value is a presence-guarded optional read answered no window at
    // all, and Integer.cpp's own literal-or-windowed-local gate then
    // reported "neither a literal nor a single windowed local" for a
    // value whose set the guards fully state. Hand the root to the same
    // reader the operands get.
    Out.Window = flowingWindow(Context, R, Site.EnclosingConditions,
                               Site.EnclosingCaseArms, Site.Body);
    return Out;
  };

  // The DISPATCH seam for the transfer ladder. The span carries Root's
  // own spelling; the arms above record into it without spans of their
  // own.
  SpanScope Span("numeric-transfer", Root);
  // When this run derives a local's own initializer, the span it just
  // opened IS that binding's derivation — recorded before the walk so
  // the ledger holds the whole subtree the walk is about to fill in.
  Span.recordsBindingFor(BindingVar);
  TransferredImage Out = compute(Root);
  if (Out.Window)
    Span.answered(windowSpelling(*Out.Window));
  else if (Out.TypeName)
    Span.answered(*Out.TypeName);
  else {
    // Every arm of the ladder declined. Without a gate the span carried
    // only the construct, so a position blocked here named nothing to
    // fix. The gate says which premise failed: no arm of the transfer
    // ladder recognized this expression's shape.
    //
    // A CONTAINER read over a same-TU call's result — `helper(x).size()`
    // — names the CALLEE instead. The shape blocking it is not this
    // expression's: the container the callee built is what states the
    // count, and no reader carries a callee's container facts back to
    // its call site. Naming the callee puts the construct that owes the
    // derivation at the head of the queue rather than the read that
    // asked for it.
    if (const clang::FunctionDecl *Callee =
            containerCalleeBehind(Context, Root)) {
      const std::string Held =
          "no window — the container this reads is built by " +
          Callee->getNameAsString() +
          ", and the callee walk carries only scalar returns, so nothing the "
          "callee put in it reaches this read";
      declineSpan(Context, "callee-container-contents-not-derived", Root, Root,
                  Held);
    } else
      declineSpan(Context, "numeric-transfer-expression-not-recognized", Root,
                  Root,
                  "no window — none of the transfer arms reads this "
                  "expression's shape, so the value it computes carries "
                  "nothing to the sink");
  }
  return Out;
}

TransferredImage computeTransferred(clang::ASTContext &Context,
                                    const ConstructionSite &Site,
                                    const clang::Expr *Root) {
  return computeTransferredImpl(Context, Site, Root, nullptr);
}

TransferredImage computeTransferredForBinding(clang::ASTContext &Context,
                                              const ConstructionSite &Site,
                                              const clang::Expr *Root,
                                              const clang::VarDecl *Var) {
  return computeTransferredImpl(Context, Site, Root, Var);
}

bool isStructuredBindingName(const clang::Expr *E) {
  if (!E)
    return false;
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenCasts());
  return Ref && clang::isa<clang::BindingDecl>(Ref->getDecl());
}

std::optional<SignedWindow>
elementReadWindow(const clang::Expr *Read, const OperandWindowFn &operandWindow,
                  const std::vector<GuardFact> &EnclosingConditions,
                  const clang::CompoundStmt *Body) {
  if (!Read)
    return std::nullopt;
  // A universal guard states its predicate of EVERY element, so it bounds
  // this one whatever the container was built from — read first, since it
  // holds even where the construction states nothing (a container of
  // unwindowed parameters inside `if (all_of(v, ...))`).
  if (std::optional<SignedWindow> Guarded = allOfElementWindow(
          elementReadContainer(Read), EnclosingConditions))
    return Guarded;
  // `v.front()`, `v.back()`, `v.at(K)` and the whole-container folds.
  if (std::optional<SignedWindow> Sequence = transferSequenceOperation(
          Read, operandWindow, EnclosingConditions, Body))
    return Sequence;
  // `v[K]` — the construction's own position, a later same-position
  // write, or the set a whole-range write left behind.
  if (std::optional<SignedWindow> Position =
          transferSubscript(Read, operandWindow, Body, EnclosingConditions))
    return Position;

  // No construction in this body states the contents — the container came
  // from a call, or from a parameter. What every element can hold is then
  // its DECLARED ELEMENT TYPE ([basic.types]: an object of type T holds a
  // value of type T; a refined element type states its own narrower set),
  // narrowed by every enclosing guard that names this very read. That is
  // the honest flowing set for such a container, and the reader for it
  // already exists on the FlowFacts side — it was simply never asked from
  // here, so `std::vector<int32_t> bytes = restore_bytes(wire);
  // bytes[0]` derived nothing at all rather than the element type the
  // declaration states.
  //
  // The same reader refuses over a container a statement in THIS body
  // wrote, since the element type is not what such a write proved — so
  // reading it last, after every construction- and write-derived answer
  // above, never widens a set one of them already stated.
  SequenceElementRead Element = sequenceElementTarget(Read);
  if (!Element.Container)
    return std::nullopt;

  // `entries[I].second` — the MAPPED half of one entry in a sequence of
  // pairs a range-for filled from a map. The element reader below
  // correctly declines over such a container (a loop wrote it, so its
  // element type states nothing about the contents), and the map's own
  // writes are what state the value. Asked before that decline so the
  // statements that DO prove the value are read.
  if (Body && Element.Field && Element.Field->getIdentifier() &&
      Element.Field->getName() == "second")
    if (const auto *Local =
            clang::dyn_cast<clang::VarDecl>(Element.Container);
        Local && Local->isLocalVarDecl())
      if (std::optional<SignedWindow> Entry = entriesPairSecondWindow(
              *Body, *Local, Element.Index, operandWindow,
              Read->getBeginLoc(),
              Local->getASTContext().getSourceManager()))
        return Entry;

  return sequenceElementWindow(Element.Container->getASTContext(), Element,
                               EnclosingConditions, Body,
                               Read->getBeginLoc());
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
