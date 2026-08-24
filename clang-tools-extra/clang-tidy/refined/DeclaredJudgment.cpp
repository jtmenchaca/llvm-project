//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "DeclaredJudgment.h"
#include "CallResultWindow.h"
#include "DeclaredRefinement.h"
#include "KernelSeam.h"
#include "StringSets.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {

namespace {

// ── shared window/wire helpers (declare.1's own machinery) ───────────────

/// The [Lo, Hi] window a Validator's own NumericBound constraints
/// (never SizeWindow — a length bound, not the field's own value
/// window) declare, folding every Minimum/Maximum/ExclusiveMinimum/
/// ExclusiveMaximum into one hull the same way
/// DeclaredRefinement.cpp's declinesFloatWindowSeed already folds them
/// for its own seeding path — restated here since that function is
/// file-local to DeclaredRefinement.cpp and this unit needs the same
/// fold on the judgment path. A ONE-SIDED declared set (declare.6's own
/// `rfl::Minimum<0>`-only row, no Maximum) is a genuine, valid declared
/// window, not a decline — the missing side widens to
/// UnderlyingType's own representable extreme (signedIntegerWindow),
/// the same "the type IS the seed" widening every other unit in this
/// codebase already applies to a bare, unconstrained parameter.
/// Returns std::nullopt only when Constraints carries no NumericBound
/// at all, or UnderlyingType is not itself a fixed-width signed integer
/// type signedIntegerWindow accepts (the caller already confirms
/// isIntegerType() before calling this, but signedIntegerWindow's own
/// width/signedness floor is still the authority here).
std::optional<SignedWindow>
declaredNumericWindow(clang::ASTContext &Context, clang::QualType UnderlyingType,
                       const std::vector<DeclaredConstraint> &Constraints) {
  std::optional<int64_t> Lo;
  std::optional<int64_t> Hi;
  bool Found = false;
  for (const DeclaredConstraint &Constraint : Constraints) {
    const NumericBound *Bound = std::get_if<NumericBound>(&Constraint);
    if (!Bound)
      continue;
    Found = true;
    int64_t Threshold = Bound->Open
                             ? (Bound->BoundSide == NumericBound::Side::Lower
                                    ? Bound->Threshold + 1
                                    : Bound->Threshold - 1)
                             : Bound->Threshold;
    if (Bound->BoundSide == NumericBound::Side::Lower)
      Lo = Lo ? std::max(*Lo, Threshold) : Threshold;
    else
      Hi = Hi ? std::min(*Hi, Threshold) : Threshold;
  }
  if (!Found)
    return std::nullopt;
  if (Lo && Hi)
    return SignedWindow{*Lo, *Hi};
  std::optional<SignedWindow> TypeWindow = signedIntegerWindow(Context, UnderlyingType);
  if (!TypeWindow)
    return std::nullopt;
  return SignedWindow{Lo.value_or(TypeWindow->Lo), Hi.value_or(TypeWindow->Hi)};
}

/// The [Lo, Hi] length window a Validator's own SizeWindow constraint
/// declares (Size wraps exactly one NumericBound, DeclaredRefinement.h's
/// own SizeWindow comment) — an absent side (no Minimum, or no Maximum)
/// stays std::nullopt on that side, since a length window may be
/// one-sided (declare.5's `rfl::Size<rfl::Minimum<1>>` row, no declared
/// ceiling). Returns std::nullopt entirely when Constraints carries no
/// SizeWindow.
struct LengthWindow {
  std::optional<int64_t> Lo;
  std::optional<int64_t> Hi;
};
std::optional<LengthWindow>
declaredLengthWindow(const std::vector<DeclaredConstraint> &Constraints) {
  for (const DeclaredConstraint &Constraint : Constraints) {
    const SizeWindow *Size = std::get_if<SizeWindow>(&Constraint);
    if (!Size)
      continue;
    LengthWindow Result;
    int64_t Threshold = Size->Bound.Open
                             ? (Size->Bound.BoundSide == NumericBound::Side::Lower
                                    ? Size->Bound.Threshold + 1
                                    : Size->Bound.Threshold - 1)
                             : Size->Bound.Threshold;
    if (Size->Bound.BoundSide == NumericBound::Side::Lower)
      Result.Lo = Threshold;
    else
      Result.Hi = Threshold;
    return Result;
  }
  return std::nullopt;
}

/// The plain "[Lo, Hi]" spelling a diagnostic states a window as —
/// matching the interval notation the Python adapter's own
/// format_for_diagnostics/required_words sentences use for a bounded
/// numeric set, so this unit's own fire reads the same shape a reader
/// of the Python twin's diagnostics already recognizes.
std::string windowSpelling(const SignedWindow &Window) {
  return "[" + std::to_string(Window.Lo) + ", " + std::to_string(Window.Hi) +
         "]";
}

/// True when Init is itself a plain integer literal (IgnoreParenImpCasts
/// already applied) — judged outright with no kernel ask, mirroring
/// SignedOverflow.cpp's own no-seam-needed posture for a two-int64-
/// comparison fact.
bool isLiteralExpr(const clang::Expr *Init) {
  return integerLiteralValue(Init).has_value();
}

/// One enclosing guard fact at a construction site: the condition
/// expression and the SIDE the site sits on — true for a then-branch,
/// false for an else-branch or for the statements after an early-exit
/// `if (C) <terminating>;` (they run only when C was false).
struct GuardFact {
  const clang::Expr *Cond;
  bool Truth;
};

/// One enclosing switch-arm context at a construction site
/// ([stmt.switch]: control jumps to the matched label, so inside a
/// case arm the switch condition holds one of exactly that arm's
/// label values; inside the default arm it holds none of the listed
/// values). LabelValues carries every stacked label's value for a
/// case arm and stays empty for the default arm (IsDefault). Valid is
/// cleared when the narrowing is unsound for this arm: it is
/// reachable by falling through from a preceding arm whose segment
/// does not end in a control transfer, a label is a GNU range or not
/// an int64-representable constant, or a default label stacks with a
/// case label (the union "this value, or any unlisted one" is not one
/// window).
struct CaseArmContext {
  const clang::Expr *SwitchCond;
  const clang::SwitchStmt *Switch;
  std::vector<int64_t> LabelValues;
  bool IsDefault;
  bool Valid;
};

/// A case label's integer value ([stmt.switch]: a converted constant
/// expression), evaluated through whatever ConstantExpr/cast wrapping
/// the AST records. std::nullopt for a value outside int64 — not a
/// window this unit's arithmetic reads.
std::optional<int64_t> caseLabelValue(clang::ASTContext &Context,
                                      const clang::Expr *Label) {
  // A dependent label (an uninstantiated template body) is outside the
  // constant evaluator's own precondition — it asserts, not returns.
  if (!Label || Label->isValueDependent())
    return std::nullopt;
  clang::Expr::EvalResult Result;
  if (!Label->EvaluateAsInt(Result, Context))
    return std::nullopt;
  const llvm::APSInt &Value = Result.Val.getInt();
  if (Value.isSigned() ? !Value.isSignedIntN(64) : !Value.isIntN(63))
    return std::nullopt;
  return Value.getExtValue();
}

/// True when E is `*Opt` — std::optional's own operator* on exactly
/// this declaration ([optional.observe]).
bool isDerefOfOptional(const clang::Expr *E, const clang::ValueDecl *Opt) {
  E = E->IgnoreParenImpCasts();
  const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(E);
  if (!Call || Call->getOperator() != clang::OO_Star ||
      Call->getNumArgs() != 1)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getArg(0)->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == Opt;
}

/// Narrows Window by one held `*Opt <op> <literal>` comparison
/// (mirrored spellings included); false when Cond is not that leaf.
bool applyDerefComparisonBound(const clang::Expr *Cond,
                               const clang::ValueDecl *Opt,
                               SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<int64_t> Literal;
  bool DerefOnLeft = false;
  if (isDerefOfOptional(Bin->getLHS(), Opt)) {
    Literal = integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    DerefOnLeft = true;
  } else if (isDerefOfOptional(Bin->getRHS(), Opt)) {
    Literal = integerLiteralValue(Bin->getLHS()->IgnoreParenImpCasts());
  }
  if (!Literal)
    return false;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  if (!DerefOnLeft) {
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  switch (Op) {
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Literal);
    return true;
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Literal + 1);
    return true;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Literal);
    return true;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Literal - 1);
    return true;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Literal);
    Window.Hi = std::min(Window.Hi, *Literal);
    return true;
  default:
    return false;
  }
}

/// The content window a held `!Opt.has_value() || <conjunction of
/// *Opt comparisons>` guard proves for the NON-EMPTY case: on any run
/// entering the branch with Opt non-empty, the disjunct's left arm was
/// false, so the right arm held ([expr.log.or]'s short-circuit) — the
/// declared value_type window narrowed by every conjunct. std::nullopt
/// when Cond is not that shape or no conjunct reads.
std::optional<SignedWindow>
optionalContentWindowOf(const clang::Expr *Cond, const clang::ValueDecl *Opt,
                        SignedWindow Base) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_LOr)
    return std::nullopt;
  const auto *Not = clang::dyn_cast<clang::UnaryOperator>(
      Bin->getLHS()->IgnoreParenImpCasts());
  if (!Not || Not->getOpcode() != clang::UO_LNot)
    return std::nullopt;
  const auto *HasCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Not->getSubExpr()->IgnoreParenImpCasts());
  if (!HasCall || !HasCall->getMethodDecl() ||
      HasCall->getMethodDecl()->getNameAsString() != "has_value")
    return std::nullopt;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      HasCall->getImplicitObjectArgument()->IgnoreParenImpCasts());
  if (!Ref || Ref->getDecl() != Opt)
    return std::nullopt;
  bool AnyRead = false;
  std::function<void(const clang::Expr *)> Fold =
      [&](const clang::Expr *E) {
        const auto *B =
            clang::dyn_cast<clang::BinaryOperator>(E->IgnoreParenImpCasts());
        if (B && B->getOpcode() == clang::BO_LAnd) {
          Fold(B->getLHS());
          Fold(B->getRHS());
          return;
        }
        if (applyDerefComparisonBound(E, Opt, Base))
          AnyRead = true;
      };
  Fold(Bin->getRHS());
  if (!AnyRead)
    return std::nullopt;
  return Base;
}

/// Whether S provably transfers control out of its switch arm — it is
/// (or, for a compound, ends in) a return/break/continue/throw.
/// Anything else can fall through into the next arm.
bool armStatementTerminates(const clang::Stmt *S) {
  if (!S)
    return false;
  if (clang::isa<clang::ReturnStmt>(S) || clang::isa<clang::BreakStmt>(S) ||
      clang::isa<clang::ContinueStmt>(S))
    return true;
  if (const auto *E = clang::dyn_cast<clang::Expr>(S))
    return clang::isa<clang::CXXThrowExpr>(E->IgnoreParenImpCasts());
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(S))
    return !Compound->body_empty() &&
           armStatementTerminates(Compound->body_back());
  return false;
}

/// Per arm of Switch's own body: whether label narrowing may apply —
/// true only when every preceding arm's segment (the label's own
/// substatement plus following sibling statements up to the next
/// label) ends in a control transfer. A preceding segment that can
/// fall through makes every label narrowing below it unsound: control
/// arrives carrying the preceding labels' values too.
std::map<const clang::SwitchCase *, bool>
armNarrowingApplicable(const clang::SwitchStmt *Switch) {
  std::map<const clang::SwitchCase *, bool> Applicable;
  const auto *Body =
      clang::dyn_cast_or_null<clang::CompoundStmt>(Switch->getBody());
  if (!Body)
    return Applicable;
  bool AllPrecedingTerminate = true;
  const clang::Stmt *SegmentLast = nullptr;
  bool InSegment = false;
  for (const clang::Stmt *Child : Body->body()) {
    if (const auto *Label = clang::dyn_cast<clang::SwitchCase>(Child)) {
      if (InSegment)
        AllPrecedingTerminate =
            AllPrecedingTerminate && armStatementTerminates(SegmentLast);
      Applicable[Label] = AllPrecedingTerminate;
      // Stacked labels peel to the arm's one substatement; each label
      // shares the arm's own applicability.
      const clang::Stmt *Sub = Label->getSubStmt();
      while (const auto *Inner =
                 clang::dyn_cast_or_null<clang::SwitchCase>(Sub)) {
        Applicable[Inner] = AllPrecedingTerminate;
        Sub = Inner->getSubStmt();
      }
      SegmentLast = Sub;
      InSegment = true;
      continue;
    }
    SegmentLast = Child;
  }
  return Applicable;
}

/// Reads Init (already stripped of parens/implicit casts) as either an
/// integer LITERAL or a WINDOWED LOCAL — a ParmVarDecl
/// signedIntegerWindow accepts, narrowed by narrowWindowByCondition
/// against every condition in EnclosingConditions and by every
/// enclosing switch arm whose condition is this same parameter (a
/// case arm meets the window with its labels' hull; the default arm
/// trims listed labels off the window's edges — an interior exclusion
/// is a hole one window cannot state and is left unnarrowed, the
/// over-approximating sound side). Returns the resolved window either
/// way (a literal's own window is the singleton [V, V]), or
/// std::nullopt for a shape this unit does not read (a call result,
/// another Validator-typed local, a compound expression) — including
/// an arm whose narrowing empties the window outright (the arm is
/// unreachable for this parameter; no window claim is owed there).
std::optional<SignedWindow>
flowingWindow(clang::ASTContext &Context, const clang::Expr *Init,
              const std::vector<GuardFact> &EnclosingConditions,
              const std::vector<CaseArmContext> &EnclosingCaseArms) {
  if (std::optional<int64_t> Literal = integerLiteralValue(Init))
    return SignedWindow{*Literal, *Literal};

  const clang::ParmVarDecl *Param = signedParam(Init);
  if (!Param)
    return std::nullopt;
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, Param->getType());
  if (!Window) {
    // A VALIDATOR-typed parameter's own declared set IS its window —
    // an `Age n` parameter admits exactly [0, 150] by construction
    // ([expr.call]: every argument already crossed this declaration's
    // own judgment).
    if (std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
            Context, Param->getType(), Param->getSourceRange()))
      if (!Declared->UnderlyingType.isNull() &&
          Declared->UnderlyingType->isIntegerType())
        Window = declaredNumericWindow(Context, Declared->UnderlyingType,
                                       Declared->Constraints);
  }
  if (!Window)
    return std::nullopt;
  for (const GuardFact &Fact : EnclosingConditions) {
    if (Fact.Truth)
      narrowWindowByCondition(Fact.Cond, Param, *Window);
    else
      narrowWindowByConditionFalse(Fact.Cond, Param, *Window);
  }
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

/// The canonical counted loop's own induction variable at a site
/// inside its body ([stmt.for]): `for (T i = <literal>; i < <bound>;
/// ++i)` puts i in [<literal>, boundHi − 1] wherever the body runs
/// (`<=` keeps boundHi). The bound's window derives the same way any
/// flowing value's does. std::nullopt for any other loop shape.
std::optional<SignedWindow>
loopCounterWindowAt(clang::ASTContext &Context, const clang::Stmt &Scope,
                    const clang::VarDecl &Var, clang::SourceLocation UseLoc,
                    const std::vector<GuardFact> &EnclosingConditions,
                    const std::vector<CaseArmContext> &EnclosingCaseArms) {
  for (const clang::Stmt *Child : Scope.children()) {
    if (!Child)
      continue;
    if (const auto *For = clang::dyn_cast<clang::ForStmt>(Child)) {
      const bool UseInBody =
          For->getBody() &&
          For->getBody()->getSourceRange().fullyContains(
              clang::SourceRange(UseLoc));
      if (UseInBody) {
        const auto *InitDecl = clang::dyn_cast_or_null<clang::DeclStmt>(For->getInit());
        const clang::VarDecl *Counter =
            InitDecl && InitDecl->isSingleDecl()
                ? clang::dyn_cast<clang::VarDecl>(InitDecl->getSingleDecl())
                : nullptr;
        if (Counter == &Var && Counter->hasInit()) {
          std::optional<int64_t> Start =
              integerLiteralValue(Counter->getInit()->IgnoreParenImpCasts());
          const auto *Cond = clang::dyn_cast_or_null<clang::BinaryOperator>(
              For->getCond());
          const auto *Inc = clang::dyn_cast_or_null<clang::UnaryOperator>(
              For->getInc());
          const bool IncIsPlusPlus =
              Inc && (Inc->getOpcode() == clang::UO_PreInc ||
                      Inc->getOpcode() == clang::UO_PostInc);
          if (Start && Cond && IncIsPlusPlus &&
              (Cond->getOpcode() == clang::BO_LT ||
               Cond->getOpcode() == clang::BO_LE)) {
            const auto *Lhs = clang::dyn_cast<clang::DeclRefExpr>(
                Cond->getLHS()->IgnoreParenImpCasts());
            if (Lhs && Lhs->getDecl() == &Var) {
              if (std::optional<SignedWindow> Bound =
                      flowingWindow(Context, Cond->getRHS(),
                                    EnclosingConditions, EnclosingCaseArms)) {
                int64_t Hi = Cond->getOpcode() == clang::BO_LT
                                 ? Bound->Hi - 1
                                 : Bound->Hi;
                if (*Start <= Hi)
                  return SignedWindow{*Start, Hi};
              }
            }
          }
        }
        // the use sits in THIS loop's body either way; a shape the
        // reader above declined has no other loop to consult
        return loopCounterWindowAt(Context, *For->getBody(), Var, UseLoc,
                                   EnclosingConditions, EnclosingCaseArms);
      }
      continue;
    }
    if (Child->getSourceRange().fullyContains(clang::SourceRange(UseLoc)))
      return loopCounterWindowAt(Context, *Child, Var, UseLoc,
                                 EnclosingConditions, EnclosingCaseArms);
  }
  return std::nullopt;
}

/// Peels a construction-site Init down to the plain value expression a
/// Validator's own converting constructor was called with. Measured
/// directly (pnpm cpp:ast:dump, not inferred) against three of
/// o-declare.cpp's own rows, each dumped in full below because each
/// showed a DIFFERENT subset of node kinds:
///
/// literal_outside_window (`Person{.age = 200}` — int, by-value ctor):
///   InitListExpr
///   `-ImplicitCastExpr <ConstructorConversion>
///     `-CXXConstructExpr 'void (int)'
///       `-IntegerLiteral 200
///
/// unguarded_local_outside_window (`Person{.age = raw_years}` — int
/// ParmVarDecl):
///   InitListExpr
///   `-ImplicitCastExpr <ConstructorConversion>
///     `-CXXConstructExpr 'void (int)'
///       `-ImplicitCastExpr <LValueToRValue>
///         `-DeclRefExpr ParmVar raw_years
///
/// literal_not_member_of_closed_set (`Ticket{.status =
/// std::string("unknown")}` — Literal's ctor takes `const std::string&`,
/// so a temporary is materialized; the DEEPEST chain measured):
///   InitListExpr
///   `-ImplicitCastExpr <ConstructorConversion>
///     `-CXXConstructExpr 'void (const std::string &)'
///       `-MaterializeTemporaryExpr
///         `-ImplicitCastExpr <NoOp>
///           `-CXXFunctionalCastExpr functional cast to std::string
///             `-CXXBindTemporaryExpr
///               `-CXXConstructExpr 'void (const char *)'
///                 `-ImplicitCastExpr <ArrayToPointerDecay>
///                   `-StringLiteral "unknown"
///
/// pattern_literal_does_not_match / literal_length_outside_size_window
/// (`Handle{.tag = std::string("ABC")}` — Validator's ctor takes
/// `std::string` BY VALUE, so no MaterializeTemporaryExpr — the same
/// CXXFunctionalCastExpr/CXXBindTemporaryExpr pair still appears):
///   CXXConstructExpr 'void (std::string)'
///     `-CXXFunctionalCastExpr functional cast to std::string
///       `-CXXBindTemporaryExpr
///         `-CXXConstructExpr 'void (const char *)'
///           `-ImplicitCastExpr <ArrayToPointerDecay>
///             `-StringLiteral "ABC"
///
/// Every node kind measured across these four dumps: ImplicitCastExpr,
/// CXXFunctionalCastExpr (an explicit ExplicitCastExpr, not implicit —
/// std::string's own functional-cast spelling `std::string(...)` clang
/// inserts for the converting-constructor call), MaterializeTemporaryExpr,
/// CXXBindTemporaryExpr, InitListExpr (one element), CXXConstructExpr
/// (one arg). Each is peeled by its OWN explicit dyn_cast branch below —
/// no reliance on IgnoreParenCasts/IgnoreImplicit's own composed
/// fixpoint behavior, which the prior attempt trusted and which
/// measured no change at all. Anything else is left as-is — out of this
/// unit's straight-line scope; the literal/ParmVarDecl checks decline
/// it the same way they decline any other unread shape.
const clang::Expr *peelConvertingConstruction(const clang::Expr *Init) {
  while (true) {
    if (const auto *Paren = clang::dyn_cast<clang::ParenExpr>(Init)) {
      Init = Paren->getSubExpr();
      continue;
    }
    // `{.age = 200}`: the collector walks the InitListExpr's SYNTACTIC
    // form, whose member position is a DesignatedInitExpr wrapping the
    // initializer — measured by instrumenting the decline sentence with
    // the node class (every o-declare.cpp site reported
    // DesignatedInitExpr); the AST dump prints only the semantic form.
    if (const auto *Designated =
            clang::dyn_cast<clang::DesignatedInitExpr>(Init)) {
      Init = Designated->getInit();
      continue;
    }
    if (const auto *Cast = clang::dyn_cast<clang::ImplicitCastExpr>(Init)) {
      Init = Cast->getSubExpr();
      continue;
    }
    if (const auto *FnCast = clang::dyn_cast<clang::CXXFunctionalCastExpr>(Init)) {
      Init = FnCast->getSubExpr();
      continue;
    }
    if (const auto *Materialized =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Init)) {
      Init = Materialized->getSubExpr();
      continue;
    }
    if (const auto *Bound = clang::dyn_cast<clang::CXXBindTemporaryExpr>(Init)) {
      Init = Bound->getSubExpr();
      continue;
    }
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Init)) {
      Init = Cleanups->getSubExpr();
      continue;
    }
    if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Init)) {
      if (List->getNumInits() != 1)
        return Init;
      Init = List->getInit(0);
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init)) {
      if (Construct->getNumArgs() != 1)
        return Init;
      Init = Construct->getArg(0);
      continue;
    }
    return Init;
  }
}

// ── string-literal reading (declare.2/declare.4/declare.5/declare.8) ─────

/// Peels Init (already peelConvertingConstruction'd once by the
/// collector as Site.Value) down to the StringLiteral it flows.
/// Measured: for an rfl::Literal-typed position (Ticket::status), the
/// collector's ONE peelConvertingConstruction call already resolves all
/// the way to the StringLiteral (Literal is the field's OWN type, so
/// there is only one converting-constructor layer to peel). For a
/// Validator-wrapped position (Handle::tag, an rfl::Pattern), the SAME
/// one call also reaches the StringLiteral, since std::string's own
/// nested constructor chain (CXXFunctionalCastExpr/
/// CXXBindTemporaryExpr/CXXConstructExpr) is just more of the same node
/// kinds peelConvertingConstruction's loop already walks through in one
/// pass. Calling peelConvertingConstruction again here is therefore a
/// no-op in every case measured so far, but kept as a defensive second
/// pass (idempotent on an already-bare literal) rather than assuming a
/// future declared shape never needs it. Returns nullptr for any other
/// flowing shape (a std::string variable read, a call result, ...).
const clang::StringLiteral *literalStringArgument(const clang::Expr *Init) {
  return clang::dyn_cast<clang::StringLiteral>(peelConvertingConstruction(Init));
}

/// The RefinedSet wire union(word(m0), union(word(m1), ...)) over
/// Members — wire_format.go's FormWord case (`{"form":"word","w":[...]}`)
/// per member, each member's own codepoints spelled as a byte tuple
/// (str.1's alphabet), unioned into one closed set the same way
/// rfl::Literal's own closed member list denotes: exactly these strings,
/// nothing else. General over any member length (unlike the single-
/// character oneOf-pun the TS adapter's own literal-union compile takes
/// for its OWN golden row, string-literal-union.json — that shape is
/// narrower than what a Literal's own multi-character members need, so
/// this unit's judgment path always uses the general word/union form;
/// declare.9's golden-identity claim is scoped to the ONE row whose
/// members are all single characters, where word([c]) and oneOf([c])
/// denote the identical set).
std::string wordUnionSetWire(const std::vector<std::string> &Members) {
  std::vector<std::string> WordForms;
  for (const std::string &Member : Members) {
    std::string W = R"({"form":"word","w":[)";
    for (size_t I = 0; I < Member.size(); ++I) {
      if (I != 0)
        W += ",";
      W += "{\"num\":" +
           std::to_string(static_cast<unsigned char>(Member[I])) +
           ",\"exp\":0}";
    }
    W += "]}";
    WordForms.push_back(W);
  }
  // fold into forms:[union(union(...))] the same right-fold
  // StringSets.cpp's RegexReader::alternation/sequence already takes for
  // its own union chains.
  std::string Set = R"({"forms":[)" + WordForms[0] + "]}";
  for (size_t I = 1; I < WordForms.size(); ++I)
    Set = R"({"forms":[{"form":"union","A":)" + Set + R"(,"B":{"forms":[)" +
          WordForms[I] + "]}}]}";
  return Set;
}

// declare.8 (ISO-8601 datetime grammars on strings) needs no separate
// code path here: an rfl::Pattern field whose regex TEXT happens to be
// the ISO datetime grammar (the same source
// refined-ts-go/internal/refinedts/refinementsets/iso_datetime_window.go's
// isoDateSource/isoTimeSource constants spell, transcribed from zod's
// vendored core/regexes.ts) is read and judged by judgePatternSite below
// exactly like any other rfl::Pattern — the regex TEXT is read off the
// AST (PatternConstraint::RegexText), not looked up by name, so "is this
// pattern the ISO grammar" is not a question this unit needs to ask at
// all. o-declare.cpp's own ISO row spells the identical source text as
// an ordinary rfl::Pattern<...> declaration.

// ── construction-site collection ──────────────────────────────────────────

/// One recognized construction site: the flowing value expression, the
/// target's own name (for the diagnostic), and the DeclaredRefinement
/// the target position declares — this unit's judge dispatches on
/// Declared.Constraints' own shape rather than pre-classifying at
/// collection time, so one target with BOTH a NumericBound and a
/// SizeWindow (not producible by reflect-cpp's own template vocabulary,
/// but not assumed impossible either) still gets every constraint it
/// carries judged, or named, in turn.
struct ConstructionSite {
  const clang::Expr *Value;
  std::string TargetName;
  DeclaredRefinement Declared;
  std::vector<GuardFact> EnclosingConditions;
  std::vector<CaseArmContext> EnclosingCaseArms;
  /// The enclosing function's own body, when the site sits inside one —
  /// what localVarWindowAtUse reads a flowing LOCAL's window against.
  const clang::CompoundStmt *Body;
};

/// True when QT (unqualified, desugared) names `std::nullopt_t` — read
/// off the type itself rather than the expression SHAPE, since the
/// exact node peelConvertingConstruction lands on for `std::nullopt`
/// varies with which AST form (syntactic vs. semantic) the traversal
/// reached this construction site through (RecursiveASTVisitor's
/// InitListExpr walk reaches the SYNTACTIC form — DesignatedInitExpr's
/// own getInit() is the AS-WRITTEN initializer, `std::nullopt` itself,
/// not the semantic form's elaborated nullopt_t-copy-construct-into-
/// optional's-own-converting-constructor chain an AST dump shows). The
/// TYPE is the one invariant across both forms: whatever node carries
/// it — a bare DeclRefExpr to the `nullopt` variable template, or a
/// copy-constructed nullopt_t temporary wrapping it — has type
/// nullopt_t either way, so this is checked FIRST, ahead of (and
/// independent of) the DeclRefExpr-by-name check below.
bool namesNulloptType(clang::QualType QT) {
  if (const auto *Record = QT.getCanonicalType()->getAsCXXRecordDecl())
    return Record->getName() == "nullopt_t" &&
           Record->isInStdNamespace();
  return false;
}

/// True when Init (after peelConvertingConstruction) is `std::nullopt`,
/// or a default-constructed `std::optional<T>` (`std::optional<T>{}` /
/// `std::optional<T> x;` with no initializer at all, read at the
/// VisitVarDecl call site before this function ever runs since
/// Var->hasInit() gates it — so the only default-construction shape
/// THIS function itself reads is an explicit `std::optional<T>{}` or
/// `Validator... {}` empty-braced construction) — declare.6's absence
/// arm, worn out of band exactly as the TS/Python adapters' own
/// `.optional()`/`Optional[...]` cells describe.
bool isExplicitAbsence(const clang::Expr *Init) {
  if (namesNulloptType(Init->getType()))
    return true;
  if (const auto *DeclRef = clang::dyn_cast<clang::DeclRefExpr>(Init)) {
    // std::nullopt is a variable template instantiation
    // (std::nullopt_t inline constexpr nullopt{}) read as a plain
    // DeclRefExpr naming a VarDecl called "nullopt" in namespace std —
    // kept as a second, name-based check beside the type check above
    // in case a future peeled shape carries a qualified/sugared type
    // namesNulloptType's canonical-type read does not match.
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(DeclRef->getDecl())) {
      if (Var->getName() == "nullopt") {
        const clang::DeclContext *Ctx = Var->getDeclContext();
        const auto *NS = clang::dyn_cast_or_null<clang::NamespaceDecl>(Ctx);
        if (NS && NS->getName() == "std")
          return true;
      }
    }
  }
  if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Init))
    return List->getNumInits() == 0;
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init))
    return Construct->getNumArgs() == 0;
  return false;
}

/// One RecursiveASTVisitor collecting every construction site flowing a
/// value into a recognized Validator/Literal/Pattern (optionally
/// std::optional-wrapped) declared position: a local VarDecl with a
/// plain initializer, a plain assignment (`age = 200;`), and an
/// InitListExpr member position whose target FieldDecl is Validator-
/// typed (the same field-list walk AggregateMemberShape.cpp's own
/// InitListExpr reader takes, narrowed here to recognized declared
/// positions and the judgment this unit alone asks — declare.7's own
/// per-field routing).
class ConstructionCollector
    : public clang::RecursiveASTVisitor<ConstructionCollector> {
public:
  explicit ConstructionCollector(clang::ASTContext &Context) : Context(Context) {}

  /// Tracks the then-branch conditions on the way down, mirroring
  /// GuardedDivide.cpp's DivisionCollector::TraverseIfStmt exactly — a
  /// construction site inside a guarded branch may have its flowing
  /// local's window narrowed by that guard.
  bool TraverseIfStmt(clang::IfStmt *If) {
    if (If->getCond() && If->getThen()) {
      reportDeadGuard(If->getCond());
      ActiveConditions.push_back({If->getCond(), /*Truth=*/true});
      bool Continue = TraverseStmt(If->getThen());
      ActiveConditions.pop_back();
      if (!Continue)
        return false;
    }
    if (If->getElse()) {
      // The else-branch runs exactly when the condition was FALSE —
      // the same fact, other side.
      if (If->getCond()) {
        ActiveConditions.push_back({If->getCond(), /*Truth=*/false});
        bool Continue = TraverseStmt(If->getElse());
        ActiveConditions.pop_back();
        return Continue;
      }
      return TraverseStmt(If->getElse());
    }
    return true;
  }

  /// The EXIT-GUARD channel: inside a compound, a statement
  /// `if (C) <terminating>` with no else proves ¬C for every statement
  /// after it — the early-exit idiom the corpus guards spell
  /// (`if (!(x >= 150 && x <= 151)) return ...;`,
  /// `if (x < 100 || x > 200) return ...;`). The false-side reading
  /// itself (De Morgan over `||`, complemented comparisons, `!`
  /// unwrapping) is narrowWindowByConditionFalse's own vocabulary.
  bool TraverseCompoundStmt(clang::CompoundStmt *Compound) {
    size_t Pushed = 0;
    bool Continue = true;
    for (clang::Stmt *Child : Compound->body()) {
      if (!TraverseStmt(Child)) {
        Continue = false;
        break;
      }
      if (const auto *If = clang::dyn_cast<clang::IfStmt>(Child)) {
        if (If->getCond() && !If->getElse() &&
            armStatementTerminates(If->getThen())) {
          ActiveConditions.push_back({If->getCond(), /*Truth=*/false});
          ++Pushed;
        }
      }
    }
    for (; Pushed; --Pushed)
      ActiveConditions.pop_back();
    return Continue;
  }

  /// Tracks enclosing switch arms the same outside-in way the `if`
  /// conditions are tracked: the switch pushes itself (and computes
  /// each arm's fall-through applicability once), each label pushes —
  /// or, for a stacked label, MERGES into — its arm's own
  /// CaseArmContext around the substatement traversal. A default
  /// label stacking with a case label makes the context invalid (the
  /// union "this value, or any unlisted one" is not one window), as
  /// does any label armNarrowingApplicable ruled out or a label value
  /// caseLabelValue cannot read.
  bool TraverseSwitchStmt(clang::SwitchStmt *Switch) {
    ActiveSwitches.push_back(Switch);
    std::map<const clang::SwitchCase *, bool> Applicable =
        armNarrowingApplicable(Switch);
    ArmApplicability.insert(Applicable.begin(), Applicable.end());
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseSwitchStmt(
            Switch);
    ActiveSwitches.pop_back();
    return Continue;
  }

  bool TraverseCaseStmt(clang::CaseStmt *Case) {
    std::optional<int64_t> Value =
        Case->getRHS() ? std::nullopt : caseLabelValue(Context, Case->getLHS());
    return traverseSwitchArm(Case, Value, /*IsDefault=*/false);
  }

  bool TraverseDefaultStmt(clang::DefaultStmt *Default) {
    return traverseSwitchArm(Default, std::nullopt, /*IsDefault=*/true);
  }

  bool traverseSwitchArm(clang::SwitchCase *Arm, std::optional<int64_t> Value,
                         bool IsDefault) {
    using Base = clang::RecursiveASTVisitor<ConstructionCollector>;
    const clang::SwitchStmt *Switch =
        ActiveSwitches.empty() ? nullptr : ActiveSwitches.back();
    if (!Switch || !Switch->getCond()) {
      return IsDefault
                 ? Base::TraverseDefaultStmt(clang::cast<clang::DefaultStmt>(Arm))
                 : Base::TraverseCaseStmt(clang::cast<clang::CaseStmt>(Arm));
    }
    auto Ruled = ArmApplicability.find(Arm);
    bool Applicable = Ruled != ArmApplicability.end() && Ruled->second &&
                      (IsDefault || Value.has_value());
    bool Stacked =
        !ActiveCaseArms.empty() && ActiveCaseArms.back().Switch == Switch;
    if (Stacked) {
      CaseArmContext &Top = ActiveCaseArms.back();
      if (!Applicable || IsDefault || Top.IsDefault)
        Top.Valid = false;
      else if (Top.Valid)
        Top.LabelValues.push_back(*Value);
      bool Continue =
          IsDefault
              ? Base::TraverseDefaultStmt(clang::cast<clang::DefaultStmt>(Arm))
              : Base::TraverseCaseStmt(clang::cast<clang::CaseStmt>(Arm));
      return Continue; // the outermost label's own call pops the context
    }
    ActiveCaseArms.push_back(
        {Switch->getCond(), Switch,
         Value ? std::vector<int64_t>{*Value} : std::vector<int64_t>{},
         IsDefault, Applicable});
    bool Continue =
        IsDefault
            ? Base::TraverseDefaultStmt(clang::cast<clang::DefaultStmt>(Arm))
            : Base::TraverseCaseStmt(clang::cast<clang::CaseStmt>(Arm));
    ActiveCaseArms.pop_back();
    return Continue;
  }

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->hasInit())
      return true;
    visitTarget(Var->getType(), Var->getNameAsString(),
                Var->getInit()->IgnoreParenImpCasts());
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Assign)
      return true;
    const clang::Expr *LHS = BO->getLHS()->IgnoreParenImpCasts();
    visitTarget(LHS->getType(), assignmentTargetName(LHS),
                BO->getRHS()->IgnoreParenImpCasts());
    return true;
  }

  /// A CLASS-typed assignment (`age = x` where `age` is a Validator
  /// field) parses as an `operator=` call rather than a
  /// BinaryOperator — the same judged write, read off the call's two
  /// arguments.
  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Op) {
    if (Op->getOperator() != clang::OO_Equal || Op->getNumArgs() != 2)
      return true;
    const clang::Expr *LHS = Op->getArg(0)->IgnoreParenImpCasts();
    visitTarget(LHS->getType(), assignmentTargetName(LHS),
                Op->getArg(1)->IgnoreParenImpCasts());
    return true;
  }

  bool VisitInitListExpr(clang::InitListExpr *List) {
    const clang::CXXRecordDecl *RD =
        List->getType()->getAsCXXRecordDecl();
    if (!RD)
      return true;
    llvm::SmallVector<const clang::FieldDecl *, 8> Fields(RD->fields());
    for (unsigned Index = 0;
         Index < List->getNumInits() && Index < Fields.size(); ++Index) {
      const clang::FieldDecl *Field = Fields[Index];
      const clang::Expr *Init =
          List->getInit(Index)->IgnoreParenImpCasts();
      if (llvm::isa<clang::ImplicitValueInitExpr>(Init))
        continue;
      visitTarget(Field->getType(), Field->getNameAsString(), Init);
    }
    return true;
  }

  /// A VALIDATOR-typed TEMPORARY constructed in place — `Age{-1}` as a
  /// call argument or a return operand — is its own construction site:
  /// the constructor's one argument flows into the temporary's own
  /// declared set exactly as a field position's initializer does. A
  /// temporary that a field position also peels to is deduplicated by
  /// value location at judgment time.
  bool VisitCXXTemporaryObjectExpr(clang::CXXTemporaryObjectExpr *Temp) {
    if (Temp->getNumArgs() != 1)
      return true;
    std::string Spelled = Temp->getTypeSourceInfo()
                              ? Temp->getTypeSourceInfo()->getType().getAsString()
                              : Temp->getType().getAsString();
    visitTarget(Temp->getType(), Spelled,
                Temp->getArg(0)->IgnoreParenImpCasts());
    return true;
  }

  std::vector<ConstructionSite> Sites;
  /// Construction sites that flowed an explicit absence marker
  /// (std::nullopt / an empty-braced default construction) into a
  /// std::optional-wrapped declared position — declare.6's own
  /// determined-fit path, reported silent by checkDeclaredJudgments
  /// (an admitted absence is a fit, not a fire), but tracked here so a
  /// measuring run can still see the row was recognized and judged.
  std::vector<clang::SourceLocation> AbsenceFits;
  /// Construction sites this unit recognized a Validator/Literal/
  /// Pattern target for but could not judge — named per blocking
  /// construct.
  std::vector<std::pair<clang::SourceLocation, std::string>> Declines;

private:
  void visitTarget(clang::QualType TargetType, const std::string &TargetName,
                    const clang::Expr *RawInit) {
    // declare.6: an explicit absence marker is read AFTER the SAME
    // converting-construction peel every other construction site takes
    // — std::nullopt/an empty optional brace reaches std::optional's
    // OWN converting constructor from nullopt_t (or its own empty-list
    // constructor), wrapped in the identical
    // MaterializeTemporaryExpr/CXXBindTemporaryExpr/cast chain
    // peelConvertingConstruction's own header comment documents for
    // every other flowing value — reading RawInit directly here missed
    // that chain the same way the pre-fix numeric/string judges did.
    const clang::Expr *Init = peelConvertingConstruction(RawInit);
    std::optional<DeclaredRefinement> DeclaredForAbsence =
        readDeclaredValidator(Context, TargetType, RawInit->getSourceRange());
    if (DeclaredForAbsence && DeclaredForAbsence->Absent &&
        isExplicitAbsence(Init)) {
      AbsenceFits.push_back(RawInit->getBeginLoc());
      return;
    }

    std::optional<DeclaredRefinement> Declared =
        readDeclaredValidator(Context, TargetType, Init->getSourceRange());
    if (!Declared)
      return; // Not a recognized declared position — out of this unit's scope.

    if (Declared->Absent) {
      // A std::optional-wrapped position whose flowing value is NOT an
      // explicit absence marker: the inner Validator/Literal/Pattern
      // shape is still judged below exactly as the non-optional case
      // is — absence only widens what is ADMITTED, it never changes
      // what a PRESENT value must satisfy.
    }

    Sites.push_back({Init, TargetName, *Declared, ActiveConditions,
                     ActiveCaseArms, CurrentBody});
  }

  /// The written position's own name — a member write names its field,
  /// a plain binding write its declaration.
  static std::string assignmentTargetName(const clang::Expr *LHS) {
    if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(LHS)) {
      if (const auto *Field =
              clang::dyn_cast<clang::FieldDecl>(Member->getMemberDecl()))
        return Field->getNameAsString();
    }
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(LHS))
      return Ref->getDecl()->getNameAsString();
    return "<assignment target>";
  }

  /// Every distinct parameter a condition reads by name, for the
  /// dead-guard emptiness ask.
  void collectConditionParams(
      const clang::Expr *E,
      llvm::SmallVectorImpl<const clang::ParmVarDecl *> &Out) {
    if (!E)
      return;
    if (const auto *Ref =
            clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts())) {
      if (const auto *Param =
              clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl())) {
        for (const clang::ParmVarDecl *Held : Out)
          if (Held == Param)
            return;
        Out.push_back(Param);
        return;
      }
    }
    for (const clang::Stmt *Child : E->children())
      if (const auto *ChildExpr = clang::dyn_cast_or_null<clang::Expr>(Child))
        collectConditionParams(ChildExpr, Out);
  }

  /// A condition provably FALSE for every value its tested parameter
  /// admits: the window the enclosing guards leave, met with this
  /// condition's own true side, is empty — `x > 200` under an
  /// enclosing `x >= 0 && x <= 150` admits no member ([expr.rel]'s
  /// totality decides the comparison for every one), so the branch
  /// under it never runs. One fire per condition, at the condition,
  /// speaking the same sentence the TS and Python adapters speak. An
  /// enclosing context that is ITSELF already empty reports nothing —
  /// the outer condition's own fire is the story there.
  void reportDeadGuard(const clang::Expr *Cond) {
    llvm::SmallVector<const clang::ParmVarDecl *, 4> Params;
    collectConditionParams(Cond, Params);
    for (const clang::ParmVarDecl *Param : Params) {
      std::optional<SignedWindow> Window =
          signedIntegerWindow(Context, Param->getType());
      if (!Window)
        continue;
      for (const GuardFact &Fact : ActiveConditions) {
        if (Fact.Truth)
          narrowWindowByCondition(Fact.Cond, Param, *Window);
        else
          narrowWindowByConditionFalse(Fact.Cond, Param, *Window);
      }
      if (Window->Lo > Window->Hi)
        continue;
      SignedWindow TrueSide = *Window;
      narrowWindowByCondition(Cond, Param, TrueSide);
      if (TrueSide.Lo > TrueSide.Hi) {
        Declines.emplace_back(
            Cond->getBeginLoc(),
            "this condition is provably false on every run — the test can "
            "never pass, so the branch under it never runs");
        return;
      }
    }
  }

public:
  /// Tracks the enclosing function's own body on the way down, so a
  /// site can hand localVarWindowAtUse the statement list its flowing
  /// local's assignments live in.
  bool TraverseFunctionDecl(clang::FunctionDecl *Function) {
    const clang::CompoundStmt *Saved = CurrentBody;
    CurrentBody = Function->hasBody()
                      ? clang::dyn_cast<clang::CompoundStmt>(Function->getBody())
                      : nullptr;
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseFunctionDecl(
            Function);
    CurrentBody = Saved;
    return Continue;
  }

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt *CurrentBody = nullptr;
  std::vector<GuardFact> ActiveConditions;
  std::vector<const clang::SwitchStmt *> ActiveSwitches;
  std::vector<CaseArmContext> ActiveCaseArms;
  std::map<const clang::SwitchCase *, bool> ArmApplicability;
};

// ── declare.9: golden-wire byte-identity ──────────────────────────────────

/// The EXACT wire bytes packages/conformance-twins/testdata/
/// optional-scalar-base-set.json holds (read directly from that file,
/// never re-derived): `z.number().int().gte(0).optional()`'s own
/// compiled set — one atLeast(0) ray, then integer, absence true —
/// wire_format.go's own canonical scalar order (rays first, then
/// integer, per cross_adapter_twins.rs's file header). A
/// `std::optional<rfl::Validator<int32_t, rfl::Minimum<0>>>` declared
/// position denotes the IDENTICAL set (a lower-bound-only integer
/// window, absence admitted) — reflect-cpp's own construct closest to
/// this golden's TS/Python row, since reflect-cpp has no `.optional()`-
/// equivalent WITH an upper bound also present in this golden family.
/// json::equal is not needed: this string IS the golden file's own
/// contents, byte for byte (whitespace included), so a plain string
/// comparison against a wire this unit builds the SAME way IS the
/// byte-identity assertion.
const char *const OptionalScalarBaseSetGoldenWire =
    R"({"set":{"forms":[{"form":"atLeast","a":{"num":0,"exp":0}},{"form":"integer"}]},"absent":true})";

/// The wire this unit's OWN recognition builds for Declared, in the
/// SAME "{"set":{"forms":[...atLeast, integer...]},"absent":...}" shape
/// wire_format.go's canonical scalar order spells — built generically
/// from whatever Threshold the ONE recognized NumericBound carries, so
/// the caller's comparison against OptionalScalarBaseSetGoldenWire is a
/// genuine assertion (a Minimum other than 0, or a Maximum also present,
/// builds a DIFFERENT wire that correctly reports a mismatch) rather
/// than a tautology pinned to the golden's own threshold value. Returns
/// std::nullopt for any declared shape this is not built to spell at all
/// (not std::optional-wrapped, not integer-underlying, not exactly one
/// lower-bound-only NumericBound) — this is not a general set-to-wire
/// encoder, only the ONE shape family declare.9's golden-identity claim
/// concerns.
std::optional<std::string>
optionalLowerBoundWire(const DeclaredRefinement &Declared) {
  if (!Declared.Absent || Declared.UnderlyingType.isNull() ||
      !Declared.UnderlyingType->isIntegerType())
    return std::nullopt;
  if (Declared.Constraints.size() != 1)
    return std::nullopt;
  const NumericBound *Bound = std::get_if<NumericBound>(&Declared.Constraints[0]);
  if (!Bound || Bound->BoundSide != NumericBound::Side::Lower || Bound->Open)
    return std::nullopt;
  return R"({"set":{"forms":[{"form":"atLeast","a":{"num":)" +
         std::to_string(Bound->Threshold) +
         R"(,"exp":0}},{"form":"integer"}]},"absent":true})";
}

/// One RecursiveASTVisitor collecting every FieldDecl/ParmVarDecl/VarDecl
/// whose declared type reads (through readDeclaredValidator) as the
/// optional-scalar-base-set shape — declare.9's own golden-identity
/// claim is about the DECLARATION itself, independent of any
/// construction site, the same way optional-scalar-base-set.json's own
/// TS/Python rows are about a plain alias declaration, never a value
/// flowing anywhere.
class GoldenDeclarationCollector
    : public clang::RecursiveASTVisitor<GoldenDeclarationCollector> {
public:
  explicit GoldenDeclarationCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitFieldDecl(clang::FieldDecl *Field) {
    visitOne(Field->getType(), Field->getSourceRange());
    return true;
  }
  bool VisitParmVarDecl(clang::ParmVarDecl *Param) {
    visitOne(Param->getType(), Param->getSourceRange());
    return true;
  }
  bool VisitVarDecl(clang::VarDecl *Var) {
    if (clang::isa<clang::ParmVarDecl>(Var))
      return true; // Reached via VisitParmVarDecl already — see
                    // DeclaredRefinement.cpp's own ValidatorCollector for
                    // why RecursiveASTVisitor fires both.
    visitOne(Var->getType(), Var->getSourceRange());
    return true;
  }

  std::vector<std::pair<clang::SourceLocation, std::string>> Matches;

private:
  void visitOne(clang::QualType QT, clang::SourceRange Range) {
    std::optional<DeclaredRefinement> Declared =
        readDeclaredValidator(Context, QT, Range);
    if (!Declared)
      return;
    std::optional<std::string> Wire = optionalLowerBoundWire(*Declared);
    if (!Wire)
      return;
    Matches.emplace_back(Range.getBegin(), *Wire);
  }

  clang::ASTContext &Context;
};

// ── per-constraint judges ─────────────────────────────────────────────────

/// declare.1: judges Site against a NumericBound-only declared window.
/// Returns true when this judge applied (the site's declared set is
/// numeric-window-only over an integer underlying type) — false means
/// the caller should try a different judge (a Literal/Size/Pattern
/// shape instead), NOT that the site is undetermined.
bool judgeNumericSite(clang::ASTContext &Context, KernelSeam *Seam,
                       const ConstructionSite &Site,
                       const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report) {
  bool WindowOnly = true;
  for (const DeclaredConstraint &Constraint : Site.Declared.Constraints) {
    if (!std::holds_alternative<NumericBound>(Constraint)) {
      WindowOnly = false;
      break;
    }
  }
  if (!WindowOnly || Site.Declared.Constraints.empty())
    return false;

  clang::SourceLocation Loc = Site.Value->getBeginLoc();
  if (Site.Declared.UnderlyingType.isNull() ||
      !Site.Declared.UnderlyingType->isIntegerType()) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s underlying type is not an integer type — this "
                    "unit's window judgment is scoped to integer sorts, "
                    "the same floor DeclaredRefinement.cpp's own "
                    "window-seeding draws)");
    return true;
  }
  std::optional<SignedWindow> DeclaredWindow = declaredNumericWindow(
      Context, Site.Declared.UnderlyingType, Site.Declared.Constraints);
  if (!DeclaredWindow) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s declared set carries no NumericBound constraint to "
                    "judge against)");
    return true;
  }

  const clang::VarDecl *FlowingLocal = nullptr;
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Site.Value->IgnoreParenImpCasts()))
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
      if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var))
        FlowingLocal = Var;
  // One TRANSFER over a derivable operand window: `std::abs(x)` is the
  // magnitude window ([c.math.abs] — |x|, so a straddling window's
  // floor is 0 and its ceiling the larger magnitude), and unary `-x`
  // the mirrored window. The operand derives the same three ways the
  // site's own value would (a literal, a guarded parameter, a windowed
  // local).
  auto operandWindow =
      [&](const clang::Expr *Operand) -> std::optional<SignedWindow> {
    Operand = Operand->IgnoreParenImpCasts();
    if (std::optional<int64_t> Literal = integerLiteralValue(Operand))
      return SignedWindow{*Literal, *Literal};
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Operand))
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var) &&
            Site.Body)
          return localVarWindowAtUse(Context, *Site.Body, *Var,
                                     Operand->getBeginLoc());
    return flowingWindow(Context, Operand, Site.EnclosingConditions,
                         Site.EnclosingCaseArms);
  };
  std::optional<SignedWindow> Transferred;
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(
          Site.Value->IgnoreParenImpCasts())) {
    if (const clang::FunctionDecl *Callee = Call->getDirectCallee()) {
      std::string CalleeName = Callee->getQualifiedNameAsString();
      if ((CalleeName == "std::abs" || CalleeName == "abs" ||
           CalleeName == "std::labs") &&
          Call->getNumArgs() == 1) {
        if (std::optional<SignedWindow> Operand =
                operandWindow(Call->getArg(0))) {
          int64_t HiMagnitude =
              std::max(std::llabs(Operand->Lo), std::llabs(Operand->Hi));
          int64_t LoMagnitude =
              (Operand->Lo <= 0 && Operand->Hi >= 0)
                  ? 0
                  : std::min(std::llabs(Operand->Lo), std::llabs(Operand->Hi));
          Transferred = SignedWindow{LoMagnitude, HiMagnitude};
        }
      }
    }
    if (!Transferred) {
      // `std::max(a, b)` / `std::min(a, b)` over derivable operand
      // windows ([alg.min.max]: the greater/lesser of the two values),
      // and `std::clamp(v, lo, hi)` with literal bounds ([alg.clamp]:
      // the value clamped into [lo, hi]).
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      std::string CalleeName =
          Callee ? Callee->getQualifiedNameAsString() : "";
      if ((CalleeName == "std::max" || CalleeName == "std::min") &&
          Call->getNumArgs() == 2) {
        std::optional<SignedWindow> A = operandWindow(Call->getArg(0));
        std::optional<SignedWindow> B = operandWindow(Call->getArg(1));
        if (A && B) {
          if (CalleeName == "std::max")
            Transferred = SignedWindow{std::max(A->Lo, B->Lo),
                                       std::max(A->Hi, B->Hi)};
          else
            Transferred = SignedWindow{std::min(A->Lo, B->Lo),
                                       std::min(A->Hi, B->Hi)};
        }
      } else if (CalleeName == "std::clamp" && Call->getNumArgs() == 3) {
        std::optional<int64_t> Lo =
            integerLiteralValue(Call->getArg(1)->IgnoreParenImpCasts());
        std::optional<int64_t> Hi =
            integerLiteralValue(Call->getArg(2)->IgnoreParenImpCasts());
        if (Lo && Hi && *Lo <= *Hi) {
          SignedWindow Clamped{*Lo, *Hi};
          if (std::optional<SignedWindow> V =
                  operandWindow(Call->getArg(0))) {
            Clamped.Lo = std::clamp(V->Lo, *Lo, *Hi);
            Clamped.Hi = std::clamp(V->Hi, *Lo, *Hi);
          }
          Transferred = Clamped;
        }
      }
    }
    if (!Transferred)
      // an in-TU single-return callee summarized over this call site's
      // argument windows — CallResultWindow.h's own derivation half
      Transferred = callResultWindowOf(Context, Call, Site.Body);
  }
  if (const auto *Ternary = clang::dyn_cast<clang::ConditionalOperator>(
          Site.Value->IgnoreParenImpCasts())) {
    // `c ? a : b` is the union of its arm windows ([expr.cond]); the
    // window carrier answers the union as its hull. Each arm derives
    // the same three ways the site's own value would.
    std::optional<SignedWindow> Then = operandWindow(Ternary->getTrueExpr());
    std::optional<SignedWindow> Else = operandWindow(Ternary->getFalseExpr());
    if (Then && Else)
      Transferred = SignedWindow{std::min(Then->Lo, Else->Lo),
                                 std::max(Then->Hi, Else->Hi)};
  }
  if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(
          Site.Value->IgnoreParenImpCasts())) {
    const clang::CXXMethodDecl *Method = Member->getMethodDecl();
    if (Method && Method->getNameAsString() == "value_or" &&
        Member->getNumArgs() == 1) {
      // `opt.value_or(k)` is the optional's own content where present,
      // k where empty ([optional.observe]) — the union of the
      // guard-proved content window and {k}, answered as its hull.
      std::optional<int64_t> Default =
          integerLiteralValue(Member->getArg(0)->IgnoreParenImpCasts());
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Member->getImplicitObjectArgument()->IgnoreParenImpCasts());
      std::optional<SignedWindow> Base =
          signedIntegerWindow(Context, Method->getReturnType());
      if (Default && Ref && Base) {
        for (const GuardFact &Fact : Site.EnclosingConditions) {
          if (!Fact.Truth)
            continue;
          if (std::optional<SignedWindow> Content = optionalContentWindowOf(
                  Fact.Cond, Ref->getDecl(), *Base)) {
            Transferred = SignedWindow{std::min(Content->Lo, *Default),
                                       std::max(Content->Hi, *Default)};
            break;
          }
        }
      }
    }
  }
  if (const auto *Neg =
          clang::dyn_cast<clang::UnaryOperator>(Site.Value->IgnoreParens())) {
    if (Neg->getOpcode() == clang::UO_Minus &&
        !integerLiteralValue(Site.Value)) {
      if (std::optional<SignedWindow> Operand =
              operandWindow(Neg->getSubExpr()))
        Transferred = SignedWindow{-Operand->Hi, -Operand->Lo};
    }
  }
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
          Site.Value->IgnoreParenImpCasts())) {
    // [a, b] + [c, d] = [a+c, b+d]; [a, b] − [c, d] = [a−d, b−c]
    // ([expr.add]) — each operand derives the same three ways the
    // site's own value would. An int64 overflow in the bound fold
    // refuses the transfer rather than wrapping.
    if (Bin->getOpcode() == clang::BO_Add ||
        Bin->getOpcode() == clang::BO_Sub) {
      std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
      std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
      if (Left && Right) {
        int64_t Lo = 0;
        int64_t Hi = 0;
        bool Overflowed =
            Bin->getOpcode() == clang::BO_Add
                ? (llvm::AddOverflow(Left->Lo, Right->Lo, Lo) ||
                   llvm::AddOverflow(Left->Hi, Right->Hi, Hi))
                : (llvm::SubOverflow(Left->Lo, Right->Hi, Lo) ||
                   llvm::SubOverflow(Left->Hi, Right->Lo, Hi));
        if (!Overflowed)
          Transferred = SignedWindow{Lo, Hi};
      }
    } else if (Bin->getOpcode() == clang::BO_Mul) {
      // [a, b] × [c, d] lies between the least and greatest corner
      // product ([expr.mul]) — interval multiplication is exact at the
      // corners; an int64 overflow in any corner refuses the transfer.
      std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
      std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
      if (Left && Right) {
        int64_t Corners[4] = {0, 0, 0, 0};
        bool Overflowed =
            llvm::MulOverflow(Left->Lo, Right->Lo, Corners[0]) ||
            llvm::MulOverflow(Left->Lo, Right->Hi, Corners[1]) ||
            llvm::MulOverflow(Left->Hi, Right->Lo, Corners[2]) ||
            llvm::MulOverflow(Left->Hi, Right->Hi, Corners[3]);
        if (!Overflowed)
          Transferred =
              SignedWindow{*std::min_element(Corners, Corners + 4),
                           *std::max_element(Corners, Corners + 4)};
      }
    } else if (Bin->getOpcode() == clang::BO_And ||
               Bin->getOpcode() == clang::BO_Or) {
      // A nonnegative window under a nonnegative constant mask:
      // `x & m` clears bits — [0, min(m, hi)]; `x | m` sets them —
      // [max(lo, m), hi + m], since x|m <= x+m and x|m >= each operand
      // ([expr.bit.and], [expr.or]). Either operand order.
      const clang::Expr *Lhs = Bin->getLHS()->IgnoreParenImpCasts();
      const clang::Expr *Rhs = Bin->getRHS()->IgnoreParenImpCasts();
      std::optional<int64_t> Mask = integerLiteralValue(Rhs);
      const clang::Expr *Variable = Lhs;
      if (!Mask) {
        Mask = integerLiteralValue(Lhs);
        Variable = Rhs;
      }
      if (Mask && *Mask >= 0) {
        if (std::optional<SignedWindow> Operand = operandWindow(Variable)) {
          if (Operand->Lo >= 0) {
            if (Bin->getOpcode() == clang::BO_And) {
              Transferred = SignedWindow{0, std::min(*Mask, Operand->Hi)};
            } else {
              int64_t Hi = 0;
              if (!llvm::AddOverflow(Operand->Hi, *Mask, Hi))
                Transferred =
                    SignedWindow{std::max(Operand->Lo, *Mask), Hi};
            }
          }
        }
      }
    } else if (Bin->getOpcode() == clang::BO_Xor) {
      // `x ^ x` over one declaration is exactly {0} — any value XORed
      // with itself ([expr.xor]).
      const auto *L = clang::dyn_cast<clang::DeclRefExpr>(
          Bin->getLHS()->IgnoreParenImpCasts());
      const auto *R = clang::dyn_cast<clang::DeclRefExpr>(
          Bin->getRHS()->IgnoreParenImpCasts());
      if (L && R && L->getDecl() == R->getDecl())
        Transferred = SignedWindow{0, 0};
    } else if (Bin->getOpcode() == clang::BO_Div ||
               Bin->getOpcode() == clang::BO_Rem) {
      // Truncating division and remainder ([expr.mul]) over derivable
      // operand windows, the divisor window single-signed excluding 0
      // (a 0-admitting divisor window is the definedness premise's
      // business, never a value window). Division: within a fixed
      // divisor sign the quotient is corner-monotone, so the four
      // corner quotients bound it. Remainder: |x % y| < |y| and the
      // result follows the dividend's sign.
      std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
      std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
      if (Left && Right && (Right->Lo > 0 || Right->Hi < 0) &&
          Left->Lo != std::numeric_limits<int64_t>::min()) {
        if (Bin->getOpcode() == clang::BO_Div) {
          int64_t Corners[4] = {Left->Lo / Right->Lo, Left->Lo / Right->Hi,
                                Left->Hi / Right->Lo, Left->Hi / Right->Hi};
          Transferred =
              SignedWindow{*std::min_element(Corners, Corners + 4),
                           *std::max_element(Corners, Corners + 4)};
        } else {
          int64_t MaxAbsDivisor =
              std::max(std::llabs(Right->Lo), std::llabs(Right->Hi));
          int64_t Lo =
              Left->Lo < 0 ? std::max(Left->Lo, -(MaxAbsDivisor - 1)) : 0;
          int64_t Hi =
              Left->Hi > 0 ? std::min(Left->Hi, MaxAbsDivisor - 1) : 0;
          Transferred = SignedWindow{Lo, Hi};
        }
      }
    }
  }
  if (!Transferred) {
    // `v[i]` over a literal-initialized local sequence with the index
    // provably in bounds: the element is one of the initializer's own
    // members ([expr.sub]) — the window carrier answers the members'
    // hull; the exact oneOf set is the kernel vocabulary's, later.
    const clang::Expr *Bare = Site.Value->IgnoreParenImpCasts();
    const clang::Expr *SeqBase = nullptr;
    const clang::Expr *SeqIndex = nullptr;
    if (const auto *Sub = clang::dyn_cast<clang::ArraySubscriptExpr>(Bare)) {
      SeqBase = Sub->getBase();
      SeqIndex = Sub->getIdx();
    } else if (const auto *Op =
                   clang::dyn_cast<clang::CXXOperatorCallExpr>(Bare)) {
      if (Op->getOperator() == clang::OO_Subscript && Op->getNumArgs() == 2) {
        SeqBase = Op->getArg(0);
        SeqIndex = Op->getArg(1);
      }
    }
    if (SeqBase && SeqIndex) {
      if (std::optional<std::vector<int64_t>> Members =
              localArrayLiteralMembers(SeqBase)) {
        // the index reads through its explicit widening cast
        // (`static_cast<size_t>(i)`)
        if (std::optional<SignedWindow> IdxWindow =
                operandWindow(SeqIndex->IgnoreParenCasts())) {
          if (IdxWindow->Lo >= 0 &&
              IdxWindow->Hi < static_cast<int64_t>(Members->size())) {
            Transferred = SignedWindow{
                *std::min_element(Members->begin(), Members->end()),
                *std::max_element(Members->begin(), Members->end())};
          }
        }
      }
    }
  }
  if (!isLiteralExpr(Site.Value) && !signedParam(Site.Value) &&
      !(FlowingLocal && Site.Body) && !Transferred) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing value is neither a literal nor a single "
                    "windowed local — this unit reads only those two "
                    "straight-line shapes)");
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
    }
    return true; // Inside the window: determined fit, no diagnostic owed.
  }

  std::optional<SignedWindow> Flowing;
  if (Transferred) {
    Flowing = Transferred;
  } else if (FlowingLocal && Site.Body && !isLiteralExpr(Site.Value) &&
      !signedParam(Site.Value)) {
    // A flowing LOCAL reads its declaration initializer and reaching
    // assignments (localVarWindowAtUse's own dominating-guard
    // discipline) — the conversion-image arm of assignedValueWindow is
    // what lets `int n = std::stoi(...)` carry the conversion's own
    // full-int image here.
    Flowing = localVarWindowAtUse(Context, *Site.Body, *FlowingLocal,
                                  Site.Value->getBeginLoc());
    if (!Flowing) {
      // The canonical counted loop's OWN induction variable
      // ([stmt.for]): at a site inside the body of
      // `for (T i = <literal>; i < <bound>; ++i)`, i lies in
      // [<literal>, boundHi − 1] (or boundHi for `<=`) — the bound's
      // own window read the same way any flowing value's is.
      Flowing = loopCounterWindowAt(Context, *Site.Body, *FlowingLocal,
                                    Site.Value->getBeginLoc(),
                                    Site.EnclosingConditions,
                                    Site.EnclosingCaseArms);
    }
  } else {
    Flowing = flowingWindow(Context, Site.Value, Site.EnclosingConditions,
                            Site.EnclosingCaseArms);
  }
  if (!Flowing) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing local's window could not be derived)");
    return true;
  }
  if (Flowing->Lo > Flowing->Hi) {
    // The enclosing guards admit NO value at this site — the branch is
    // dead, its own condition already fired the dead-guard sentence,
    // and an unreachable construction owes no further judgment.
    return true;
  }
  if (!Seam || !Seam->IsLive()) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — containment in " +
                    Site.TargetName + "'s declared window " +
                    windowSpelling(*DeclaredWindow) + " could not be asked)");
    return true;
  }
  std::string FlowingWire = windowWire(Flowing->Lo, Flowing->Hi);
  std::string DeclaredWire = windowWire(DeclaredWindow->Lo, DeclaredWindow->Hi);
  std::optional<std::string> Answer =
      Seam->Ask2("kernel_scalar_subset", FlowingWire, DeclaredWire);
  if (!Answer) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — the subset question "
                "returned nothing)");
    return true;
  }
  if (Answer->find(R"("subset":true)") == std::string::npos) {
    Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                    windowSpelling(*Flowing) + "' is not assignable to type '" +
                    Site.TargetName + "' (" + windowSpelling(*DeclaredWindow) +
                    ") — the flowing set admits values outside the declared "
                    "set");
    return true;
  }
  return true; // subset:true — determined fit, silent.
}

/// declare.2: judges Site against a bare LiteralConstraint (rfl::Literal's
/// own closed string-member set — reflect-cpp's ONLY exact-value-set
/// construct; there is no numeric literal union, since Literal.hpp:45
/// fixes ReflectionType to std::string). A construction-site string
/// literal is checked by kernel_member against the union-of-words wire;
/// a non-literal flowing string (a std::string variable, a call result)
/// is named undetermined — this unit reads only a straight-line literal
/// for the exact-value-set shape, the same floor the numeric judge draws
/// for a non-windowed flowing expression. Returns true when applied.
bool judgeLiteralSite(KernelSeam *Seam, const ConstructionSite &Site,
                       const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report) {
  const LiteralConstraint *Literal = nullptr;
  for (const DeclaredConstraint &Constraint : Site.Declared.Constraints) {
    if (const auto *L = std::get_if<LiteralConstraint>(&Constraint)) {
      Literal = L;
      break;
    }
  }
  if (!Literal || Literal->Members.empty())
    return false;
  clang::SourceLocation Loc = Site.Value->getBeginLoc();

  const clang::StringLiteral *Flowing = literalStringArgument(Site.Value);
  if (!Flowing) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing value is not a straight-line string "
                    "literal — this unit judges rfl::Literal's closed set "
                    "only against a literal flowing value)");
    return true;
  }
  if (!Seam || !Seam->IsLive()) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — membership in " +
                    Site.TargetName + "'s declared literal set could not be "
                    "asked)");
    return true;
  }
  std::string SetWire = wordUnionSetWire(Literal->Members);
  std::string TupleWire = stringLiteralByteTupleWire(*Flowing);
  std::optional<std::string> Answer = Seam->Ask2("kernel_member", SetWire, TupleWire);
  if (!Answer) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — the membership question "
                "returned nothing)");
    return true;
  }
  if (Answer->find(R"("member":true)") != std::string::npos)
    return true; // determined fit, silent.
  Report(Loc, "declared-refinement-containment-refuted: a value of type '\"" +
                  Flowing->getString().str() + "\"' is not assignable to "
                  "type '" + Site.TargetName +
                  "' — the flowing value is not a member of the declared "
                  "literal set");
  return true;
}

/// declare.5/declare.7: judges Site against a SizeWindow constraint (a
/// std::string's own length bound). A string-literal flowing value's
/// length is a compile-time constant (getLength()), so this is decided
/// outright the same way declare.1's literal path is — no kernel ask
/// needed. A non-literal flowing string is undetermined-and-named: this
/// unit does not track a std::string variable's own length as a window
/// the way it tracks an integer parameter's value window, so there is no
/// flowing length to ask kernel_seq_subset about yet. Returns true when
/// applied.
bool judgeSizeSite(const ConstructionSite &Site,
                    const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report) {
  std::optional<LengthWindow> Length = declaredLengthWindow(Site.Declared.Constraints);
  if (!Length)
    return false;
  clang::SourceLocation Loc = Site.Value->getBeginLoc();

  const clang::StringLiteral *Flowing = literalStringArgument(Site.Value);
  if (!Flowing) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing value is not a straight-line string "
                    "literal — this unit judges a Size/length window only "
                    "against a literal's own compile-time length, not a "
                    "std::string variable's own (untracked) length)");
    return true;
  }
  int64_t Len = static_cast<int64_t>(Flowing->getLength());
  bool BelowFloor = Length->Lo && Len < *Length->Lo;
  bool AboveCeiling = Length->Hi && Len > *Length->Hi;
  if (BelowFloor || AboveCeiling) {
    std::string WindowText = "[" + (Length->Lo ? std::to_string(*Length->Lo) : "-inf") +
                              ", " + (Length->Hi ? std::to_string(*Length->Hi) : "+inf") + "]";
    Report(Loc, "declared-refinement-value-out-of-range: " + Site.TargetName +
                    "'s length " + std::to_string(Len) +
                    " is outside its declared length window " + WindowText +
                    " (a decided defect, not an open question — both the "
                    "literal's length and the declared window are "
                    "compile-time constants)");
  }
  return true; // Inside the window: determined fit, no diagnostic owed.
}

/// declare.4/declare.8: judges Site against a PatternConstraint (an
/// rfl::Pattern-declared field). declare.8's ISO-datetime grammar rows
/// reach this SAME judge — an rfl::Pattern whose regex text happens to
/// spell the ISO datetime source is read and compiled exactly like any
/// other Pattern, since the regex text is read off the AST rather than
/// matched by name. Returns true when applied.
bool judgePatternSite(KernelSeam *Seam, const ConstructionSite &Site,
                       const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report) {
  const PatternConstraint *Pattern = nullptr;
  for (const DeclaredConstraint &Constraint : Site.Declared.Constraints) {
    if (const auto *P = std::get_if<PatternConstraint>(&Constraint)) {
      Pattern = P;
      break;
    }
  }
  if (!Pattern)
    return false;
  clang::SourceLocation Loc = Site.Value->getBeginLoc();

  const clang::StringLiteral *Flowing = literalStringArgument(Site.Value);
  if (!Flowing) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing value is not a straight-line string "
                    "literal — this unit judges an rfl::Pattern only "
                    "against a literal flowing value)");
    return true;
  }

  std::string PatternText = Pattern->RegexText;
  if (PatternText.empty() || PatternText.front() != '^')
    PatternText = "^" + PatternText;
  if (PatternText.empty() || PatternText.back() != '$' ||
      (PatternText.size() >= 2 && PatternText[PatternText.size() - 2] == '\\'))
    PatternText += "$";

  StringGrammarResult Grammar = compileStringGrammar(PatternText);
  if (!Grammar.Ok) {
    Report(Loc, "undetermined: regex-pattern-not-modeled (" +
                    Grammar.DeclineMessage + ")");
    return true;
  }
  if (!Seam || !Seam->IsLive()) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — membership against " +
                    Site.TargetName + "'s declared pattern could not be "
                    "asked)");
    return true;
  }
  std::string TupleWire = stringLiteralByteTupleWire(*Flowing);
  std::optional<std::string> Answer =
      Seam->Ask2("kernel_member", Grammar.Wire, TupleWire);
  if (!Answer) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — the membership question "
                "returned nothing)");
    return true;
  }
  if (Answer->find(R"("member":true)") != std::string::npos)
    return true; // determined fit, silent.
  Report(Loc, "declared-refinement-containment-refuted: a value of type '\"" +
                  Flowing->getString().str() + "\"' is not assignable to "
                  "type '" + Site.TargetName +
                  "' — the flowing value is not a member of the declared "
                  "pattern's set");
  return true;
}

} // namespace

void checkDeclaredJudgments(
    const clang::TranslationUnitDecl *TU, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  clang::ASTContext &Context = TU->getASTContext();

  // declare.9: report every declaration whose wire matches
  // optional-scalar-base-set.json's own bytes exactly — the string
  // equality below IS the byte-identity assertion (see
  // OptionalScalarBaseSetGoldenWire's own comment).
  GoldenDeclarationCollector GoldenCollector(Context);
  GoldenCollector.TraverseDecl(const_cast<clang::TranslationUnitDecl *>(TU));
  for (const auto &Match : GoldenCollector.Matches) {
    bool ByteIdentical = Match.second == OptionalScalarBaseSetGoldenWire;
    std::string Message =
        ByteIdentical
            ? "golden-wire-byte-identical: matches packages/"
              "conformance-twins/testdata/optional-scalar-base-set.json's "
              "own declared set exactly (" +
                  Match.second + ")"
            : "undetermined: golden-wire-byte-mismatch (this declaration's "
              "own wire, " +
                  Match.second +
                  ", differs from packages/conformance-twins/testdata/"
                  "optional-scalar-base-set.json's own bytes, " +
                  std::string(OptionalScalarBaseSetGoldenWire) + ")";
    Report(Match.first, Message);
  }

  ConstructionCollector Collector(Context);
  Collector.TraverseDecl(const_cast<clang::TranslationUnitDecl *>(TU));

  for (const auto &Decline : Collector.Declines)
    Report(Decline.first, Decline.second);
  // AbsenceFits report nothing — an admitted std::nullopt/empty-optional
  // is a determined fit, the same silent-on-success shape every other
  // determined path in this unit already takes.

  // The same flowing expression can be collected twice — once as a
  // field position peeled through its converting construction, once as
  // the Validator temporary's own site — and one judgment per value
  // location is the honest count.
  std::set<unsigned> JudgedValueLocations;
  for (const ConstructionSite &Site : Collector.Sites) {
    if (!JudgedValueLocations
             .insert(Site.Value->getBeginLoc().getRawEncoding())
             .second)
      continue;
    if (judgeNumericSite(Context, Seam, Site, Report))
      continue;
    if (judgeLiteralSite(Seam, Site, Report))
      continue;
    if (judgeSizeSite(Site, Report))
      continue;
    if (judgePatternSite(Seam, Site, Report))
      continue;

    // No judge above recognized this site's own declared constraint
    // shape (an EqualityConstraint, or a composition constraint that
    // survived DeclaredRefinement.cpp's own recognition but has no
    // judge here) — named per the blocking construct rather than
    // silently skipped.
    Report(Site.Value->getBeginLoc(),
           "undetermined: declared-refinement-judgment-not-attempted (" +
               Site.TargetName +
               "'s declared set carries a constraint shape this unit has "
               "no judge for)");
  }
}

} // namespace clang::tidy::refined
