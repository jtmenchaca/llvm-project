//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "DeclaredJudgment.h"
#include "CallResultWindow.h"
#include "CompoundAssignmentWindow.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "MathSuite.h"
#include "RelationalFacts.h"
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
#include "clang/Basic/SourceManager.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <functional>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {

namespace {

// ── shared window/wire helpers (declare.1's own machinery) ───────────────

// declaredNumericWindow (the [Lo, Hi] fold over a Validator's own
// NumericBound constraints) moved to DeclaredRefinement.h/.cpp — shared
// with CallResultWindow.cpp's declaredValidatorReturnWindow, which needs
// the identical constraints-to-window fold for a call's own Validator-
// stated return type.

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
/// of the Python twin's diagnostics already recognizes. A SINGLETON
/// window (Lo == Hi) spells as "{V}" instead — the exact-value-set
/// notation A10.sink.arg's own marker ('{151}', bump(150)'s equality-
/// guarded result) and A13.xfer.convert's own marker ('{180}', a
/// duration_cast's exactly-known count) both state for a one-element
/// flowing set, distinguishing it from an interval that HAPPENS to
/// admit only one value from one that is DECLARED as one value — the
/// same distinction the kernel's own oneOf-vs-window set forms draw.
std::string windowSpelling(const SignedWindow &Window) {
  if (Window.Lo == Window.Hi)
    return "{" + std::to_string(Window.Lo) + "}";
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

/// One RecursiveASTVisitor answering whether Var is EVER the LHS of a
/// plain (`=`) or compound (`+=`, ...) assignment, an increment/
/// decrement operand, or has its address taken (`&Var`) anywhere inside
/// Body — the identical set of shapes WindowNarrowing.h's own
/// localVarWindowAtUse doc comment names as making its OWN assignment-
/// list read untrustworthy ("Var's address is ever taken ... an aliased
/// local's value may change through the alias between any two
/// statements this walk reads as sequential"; a plain reassignment is
/// likewise not this reader's construct — see below). Used only to gate
/// judgeNumericSite's own second-pass transfer-ladder read of a local's
/// OWN declaration initializer (`int y = 2 * x;`): that read is sound
/// ONLY when the declaration initializer is the local's one and only
/// value for its whole lifetime in Body, the same single-assignment
/// floor localVarWindowAtUse itself draws for the literal/bare-parameter
/// shapes it already reads — this walker states that same floor for the
/// WIDER shapes (arithmetic, calls, ...) the second pass adds.
class ReassignmentOrAddressTakenFinder
    : public clang::RecursiveASTVisitor<ReassignmentOrAddressTakenFinder> {
public:
  explicit ReassignmentOrAddressTakenFinder(const clang::VarDecl &Var)
      : Var(Var) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (!BO->isAssignmentOp())
      return true;
    if (names(BO->getLHS()))
      Found = true;
    return true;
  }
  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() == clang::UO_AddrOf && names(UO->getSubExpr())) {
      Found = true;
      return true;
    }
    if ((UO->getOpcode() == clang::UO_PreInc ||
         UO->getOpcode() == clang::UO_PostInc ||
         UO->getOpcode() == clang::UO_PreDec ||
         UO->getOpcode() == clang::UO_PostDec) &&
        names(UO->getSubExpr()))
      Found = true;
    return true;
  }

  bool Found = false;

private:
  bool names(const clang::Expr *E) const {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == &Var;
  }

  const clang::VarDecl &Var;
};

/// True when Var's own declaration initializer is provably its ONE AND
/// ONLY value for its whole lifetime inside Body — no reassignment
/// (plain or compound), no increment/decrement, and its address is
/// never taken anywhere in Body. See
/// ReassignmentOrAddressTakenFinder's own doc comment for why this
/// exact shape gates judgeNumericSite's second-pass transfer-ladder
/// read of Var's initializer.
bool isSingleAssignmentLocal(const clang::VarDecl &Var,
                             const clang::CompoundStmt &Body) {
  ReassignmentOrAddressTakenFinder Finder(Var);
  Finder.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return !Finder.Found;
}

/// One enclosing guard fact at a construction site: the condition
/// expression and the SIDE the site sits on — true for a then-branch,
/// false for an else-branch or for the statements after an early-exit
/// `if (C) <terminating>;` (they run only when C was false).
struct GuardFact {
  const clang::Expr *Cond;
  bool Truth;
};

/// True when Var is named (a plain DeclRefExpr naming it, anywhere in
/// the condition's own expression tree) by ANY of Conditions' own
/// Cond expressions — used to gate judgeNumericSite's second-pass
/// transfer-ladder read of a local's OWN declaration initializer
/// (D1.count's `int n = doubled(75);` with no further guard on n) OFF
/// for a local a guard also TESTS (D4.count's `int n =
/// declared_age_value(); if (n >= 0 && n <= 150) { ... }`):
/// localVarWindowAtUse's own guard reading narrows Var's window only
/// through an assignment INSIDE a dominating if's own branch ([its own
/// implementation walks If->getThen()/getElse() for an assignment to
/// Var, never narrows Var's own accumulated window by a guard that
/// merely TESTS Var without assigning it]) — so a guard testing Var
/// without reassigning it is invisible to that reader too, and reading
/// the initializer's own UNNARROWED window as if it were the whole
/// flowing image would silently drop that guard's own narrowing,
/// turning a determined FIT (once guard-on-tested-local narrowing is
/// added) into a false REFUTATION today. Declining outright here (this
/// unit does not itself apply the guard) keeps this second pass sound:
/// it fires only where no guard could have narrowed Var any further.
bool localNamedInAnyCondition(const clang::VarDecl &Var,
                              const std::vector<GuardFact> &Conditions) {
  std::function<bool(const clang::Expr *)> Mentions =
      [&](const clang::Expr *E) -> bool {
    if (!E)
      return false;
    if (const auto *Ref =
            clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts()))
      if (Ref->getDecl() == &Var)
        return true;
    for (const clang::Stmt *Child : E->children())
      if (const auto *ChildExpr = clang::dyn_cast_or_null<clang::Expr>(Child))
        if (Mentions(ChildExpr))
          return true;
    return false;
  };
  for (const GuardFact &Fact : Conditions)
    if (Mentions(Fact.Cond))
      return true;
  return false;
}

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

/// True when E is `*P` — a raw pointer's own unary dereference
/// ([expr.unary.op]) naming exactly this declaration, the SAME shape
/// isDerefOfOptional reads for std::optional's operator* above, restated
/// for a plain UnaryOperator(UO_Deref) instead of optional's own
/// overloaded CXXOperatorCallExpr.
bool isDerefOfRawPointer(const clang::Expr *E, const clang::ValueDecl *P) {
  E = E->IgnoreParenImpCasts();
  const auto *Deref = clang::dyn_cast<clang::UnaryOperator>(E);
  if (!Deref || Deref->getOpcode() != clang::UO_Deref)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Deref->getSubExpr()->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == P;
}

/// Shape-only test (no guard/nullability reading): true when E is `*p`
/// for ANY raw-pointer-typed DeclRefExpr p — judgeNumericSite's own
/// literal/signedParam/FlowingLocal/Transferred gate needs this to admit
/// a dereference on to flowingWindow's own rawPointerDerefWindow rung
/// rather than declining before ever reaching it; the actual null-
/// exclusion and pointee-window derivation happen there, not here.
bool isRawPointerDerefExpr(const clang::Expr *E) {
  const auto *Deref = clang::dyn_cast<clang::UnaryOperator>(
      E->IgnoreParenImpCasts());
  if (!Deref || Deref->getOpcode() != clang::UO_Deref)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Deref->getSubExpr()->IgnoreParenImpCasts());
  return Ref && Ref->getType()->isPointerType();
}

/// Narrows Window by one held `*P <op> <literal>` comparison (mirrored
/// spellings included) — applyDerefComparisonBound's own table, restated
/// over isDerefOfRawPointer's leaf test instead of isDerefOfOptional's.
bool applyRawDerefComparisonBound(const clang::Expr *Cond,
                                  const clang::ValueDecl *P,
                                  SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<int64_t> Literal;
  bool DerefOnLeft = false;
  if (isDerefOfRawPointer(Bin->getLHS(), P)) {
    Literal = integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    DerefOnLeft = true;
  } else if (isDerefOfRawPointer(Bin->getRHS(), P)) {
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

/// True when Cond (already the whole condition of a dominating `if`, one
/// GuardFact's own Cond) is `P` (a bare pointer read, true when non-null)
/// or `P != nullptr` (either operand order), OR either shape sitting as
/// one conjunct of a top-level `&&` chain — the SAME
/// isNonNullGuard/isNonNullGuardOrConjunct pair NullDereference.cpp reads
/// to exclude null on a dereference's own dominating guard, restated here
/// (that unit exposes no reusable query — checkNullDereferences is a
/// self-contained top-level pass with no per-site fact this reader could
/// consult across the translation unit boundary) so flowingWindow can
/// derive the SAME exclusion locally from Site.EnclosingConditions,
/// mirroring GuardFact's own already-collected dominance rather than
/// re-walking the function body a second time.
bool guardExcludesNullRawPointer(const clang::Expr *Cond,
                                 const clang::ValueDecl *P) {
  Cond = Cond->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Cond);
  if (Ref && Ref->getDecl() == P)
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_NE) {
    const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
    const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
    const auto *LRef = clang::dyn_cast<clang::DeclRefExpr>(LHS);
    const auto *RRef = clang::dyn_cast<clang::DeclRefExpr>(RHS);
    if (LRef && LRef->getDecl() == P &&
        clang::isa<clang::CXXNullPtrLiteralExpr>(RHS))
      return true;
    if (RRef && RRef->getDecl() == P &&
        clang::isa<clang::CXXNullPtrLiteralExpr>(LHS))
      return true;
  }
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return guardExcludesNullRawPointer(Bin->getLHS(), P) ||
           guardExcludesNullRawPointer(Bin->getRHS(), P);
  return false;
}

/// `*P`'s own flowing window at a construction site: P's pointee
/// declared type window (signedIntegerWindow), narrowed by every `*P
/// <op> literal` conjunct of a TRUE EnclosingConditions fact that also
/// (elsewhere in the SAME top-level `&&` chain) excludes null on P
/// (guardExcludesNullRawPointer) — A11.seed.boundary's own `if (p && *p
/// >= 0 && *p <= 150) { Person person{.age = *p}; }` shape: the first
/// conjunct proves p non-null for [expr.unary.op]'s own indirection
/// clause, the remaining two are ordinary applyRawDerefComparisonBound
/// leaves over the SAME dereference this function is deriving a window
/// for. std::nullopt when P's pointee is not a signed-integer type, or
/// no TRUE enclosing fact excludes null on P at all (an unguarded `*p`
/// is NullDereference.cpp's own construct to report, never a window this
/// reader approximates past).
std::optional<SignedWindow>
rawPointerDerefWindow(clang::ASTContext &Context, const clang::ValueDecl *P,
                      const std::vector<GuardFact> &EnclosingConditions) {
  clang::QualType PointeeType = P->getType()->getPointeeType();
  if (PointeeType.isNull())
    return std::nullopt;
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, PointeeType);
  if (!Window)
    return std::nullopt;
  bool NullExcluded = false;
  for (const GuardFact &Fact : EnclosingConditions) {
    if (!Fact.Truth)
      continue;
    if (!guardExcludesNullRawPointer(Fact.Cond, P))
      continue;
    NullExcluded = true;
    std::function<void(const clang::Expr *)> Fold =
        [&](const clang::Expr *E) {
          const auto *B =
              clang::dyn_cast<clang::BinaryOperator>(E->IgnoreParenImpCasts());
          if (B && B->getOpcode() == clang::BO_LAnd) {
            Fold(B->getLHS());
            Fold(B->getRHS());
            return;
          }
          applyRawDerefComparisonBound(E, P, *Window);
        };
    Fold(Fact.Cond);
  }
  if (!NullExcluded)
    return std::nullopt;
  return Window;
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

/// True when a DeclRefExpr E (already stripped of parens/implicit
/// casts) names Target — the same identity test a pointer-identity
/// guard's own two sides are each read against.
bool declRefNames(const clang::Expr *E, const clang::ValueDecl *Target) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  return Ref && Ref->getDecl() == Target;
}

/// One leaf read of Cond as `Callee == <function>` or `<function> ==
/// Callee` (either side order — equality is its own mirror): the
/// resolved FunctionDecl (with a body in this TU) the OTHER side names,
/// or nullptr for anything else (a non-equality leaf, a target with no
/// in-TU body, an Other side that is not a plain function DeclRefExpr).
const clang::FunctionDecl *
identityLeaf(const clang::Expr *Cond, const clang::ValueDecl *Callee) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_EQ)
    return nullptr;
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  const clang::Expr *Other = nullptr;
  if (declRefNames(LHS, Callee))
    Other = RHS;
  else if (declRefNames(RHS, Callee))
    Other = LHS;
  else
    return nullptr;
  const auto *FnRef = clang::dyn_cast<clang::DeclRefExpr>(Other);
  if (!FnRef)
    return nullptr;
  const auto *Fn = clang::dyn_cast<clang::FunctionDecl>(FnRef->getDecl());
  return (Fn && Fn->hasBody()) ? Fn : nullptr;
}

/// A CALLEE resolved through a pointer-IDENTITY guard: among
/// EnclosingConditions, a TRUE fact whose own condition PROVES `Callee
/// == <function>` (either side order — equality is its own mirror)
/// proves the function-pointer-typed Callee (a ParmVarDecl or local
/// VarDecl, read by reference identity) holds exactly that function's
/// address for the rest of the guarded scope ([expr.eq]: pointer
/// equality to a function's own address means "names that function"),
/// so a call through Callee reads as a call to the named FunctionDecl —
/// the same contract a direct call to it would carry. The identity
/// leaf may sit anywhere in a top-level `&&` conjunction (`f == known
/// && x >= 0 && x <= 150` — ActiveConditions pushes the WHOLE if-
/// condition as one GuardFact, the same shape narrowWindowByCondition
/// already descends for a bound leaf), so this recurses through BO_LAnd
/// exactly that reader's own shape, trying identityLeaf at each
/// conjunct. Anything else (an `||`, a `!=`, a guard proving the
/// OPPOSITE identity, a target with no body) answers nullptr — this is
/// a narrow identity read, not a general pointer-aliasing analysis.
const clang::FunctionDecl *
guardedFunctionIdentity(const clang::ValueDecl *Callee,
                        const std::vector<GuardFact> &EnclosingConditions) {
  std::function<const clang::FunctionDecl *(const clang::Expr *)> Search =
      [&](const clang::Expr *Cond) -> const clang::FunctionDecl * {
    const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
    if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
        Bin && Bin->getOpcode() == clang::BO_LAnd) {
      if (const clang::FunctionDecl *Left = Search(Bin->getLHS()))
        return Left;
      return Search(Bin->getRHS());
    }
    return identityLeaf(Stripped, Callee);
  };
  for (const GuardFact &Fact : EnclosingConditions) {
    if (!Fact.Truth)
      continue;
    if (const clang::FunctionDecl *Found = Search(Fact.Cond))
      return Found;
  }
  return nullptr;
}

/// Folds every straight-line CompoundAssignOperator (+=/-=/*=) or
/// increment/decrement (++/--) on Param sitting before UseLoc, in
/// statement order, into Window — the parameter-operand analogue of
/// CompoundAssignmentWindow.cpp's own walkCompoundAssignments, seeded
/// from the GUARD-narrowed window here instead of a literal declaration
/// initializer (a parameter has no declaration initializer to seed
/// from; its seed is whatever the dominating guards already narrowed it
/// to). Walks Stmts' own
/// statement list (Body's top level on the first call), and RECURSES
/// into an enclosing `if`'s own THEN- or ELSE-branch when it textually
/// contains UseLoc — the same "use sits inside this if's own branch"
/// enclosure guardedParamWindowAtUse's THEN-branch reading already
/// takes, so a compound assignment guarded by the SAME condition that
/// dominates the construction site (this file's own EnclosingConditions
/// shape) still composes, matching what guarded the site's own guard-
/// narrowed seed window in the first place. Reuses
/// CompoundAssignmentWindow.h's own foldCompoundStep for the arithmetic
/// — the same fold, not a second reading of [expr.assign]'s table.
/// Mirrors CompoundAssignmentWindow.cpp's own two carve-outs for any
/// OTHER (non-enclosing) branch found along the way: a LOOP (for/while/
/// do) containing a compound assignment on Param stops the fold
/// SILENTLY (returns true, Window left as accumulated so far —
/// LoopWalk's own construct, see CompoundAssignmentWindow.h's file
/// comment), while a sibling IF containing one empties Window's own
/// claim entirely by returning false (this reader has no Report channel
/// of its own to name the decline through, so it declines the whole
/// flowing-window read instead of silently keeping a stale pre-mutation
/// window — the same "never approximate" floor this file's own header
/// states). A compound assignment whose RHS is not an integer literal,
/// or whose folded step does not fit inside Param's own declared type
/// window (UB per [expr.assign]'s aliasing rule, SignedOverflow.cpp's
/// own UB citation), likewise declines outright rather than continuing
/// past it.
bool foldParamCompoundAssignmentsUpTo(const clang::VarDecl &Param,
                                      const clang::Stmt &Stmts,
                                      clang::SourceLocation UseLoc,
                                      clang::ASTContext &Context,
                                      SignedWindow &Window) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(&Stmts);
  if (!Compound)
    return true; // a single-statement branch with no compound assignment
                 // to fold reaches here only via the IfStmt arm below,
                 // which already tested mentionsCompoundAssignmentOn.
  clang::SourceManager &SM = Context.getSourceManager();
  // A parameter type with no signed-integer window (a float, a
  // pointer, a class type) gives this fold no declared window to
  // bound its steps by: with no compound assignment touching the
  // parameter there is nothing to fold and the window stands; with
  // one, the fold cannot bound the step and the whole read declines
  // rather than keeping a stale pre-mutation window.
  std::optional<SignedWindow> DeclaredOpt =
      signedIntegerWindow(Context, Param.getType());
  if (!DeclaredOpt)
    return !mentionsCompoundAssignmentOn(Param, Compound);
  SignedWindow DeclaredWindow = *DeclaredOpt;
  for (const clang::Stmt *S : Compound->body()) {
    if (!SM.isBeforeInTranslationUnit(S->getBeginLoc(), UseLoc))
      break;
    if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S)) {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          CAO->getLHS()->IgnoreParenImpCasts());
      if (!Ref || Ref->getDecl() != &Param)
        continue;
      std::optional<int64_t> Literal =
          integerLiteralValue(CAO->getRHS()->IgnoreParenImpCasts());
      if (!Literal)
        return false;
      std::optional<SignedWindow> Folded =
          foldCompoundStep(CAO->getOpcode(), Window, *Literal);
      if (!Folded)
        continue; // not one of +=/-=/*= — not read by this unit
      if (!(Folded->Lo >= DeclaredWindow.Lo && Folded->Hi <= DeclaredWindow.Hi))
        return false;
      Window = *Folded;
      continue;
    }
    if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(S)) {
      // `++Param`/`Param++`/`--Param`/`Param--` fold through the SAME
      // arithmetic as `Param += 1`/`Param -= 1` ([expr.pre.incr],
      // [expr.post.incr]: both read as exactly that compound
      // assignment for a scalar operand) — CompoundAssignmentWindow.cpp
      // reads `++`/`--` only as a DECLINE signal for a local's own
      // walk (localVarWindowAtUse's own header comment), never composes
      // it, so this fold is this reader's own addition, using the
      // identical foldCompoundStep table with a literal step of 1.
      clang::UnaryOperatorKind Op = UO->getOpcode();
      if (Op == clang::UO_PreInc || Op == clang::UO_PostInc ||
          Op == clang::UO_PreDec || Op == clang::UO_PostDec) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            UO->getSubExpr()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Param) {
          clang::BinaryOperatorKind Opcode =
              (Op == clang::UO_PreInc || Op == clang::UO_PostInc)
                  ? clang::BO_AddAssign
                  : clang::BO_SubAssign;
          std::optional<SignedWindow> Folded =
              foldCompoundStep(Opcode, Window, 1);
          if (!Folded ||
              !(Folded->Lo >= DeclaredWindow.Lo && Folded->Hi <= DeclaredWindow.Hi))
            return false;
          Window = *Folded;
        }
      }
      continue;
    }
    if (clang::isa<clang::ForStmt>(S) || clang::isa<clang::WhileStmt>(S) ||
        clang::isa<clang::DoStmt>(S)) {
      if (mentionsCompoundAssignmentOn(Param, S))
        return true; // silent: LoopWalk's own construct
      continue;
    }
    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      clang::SourceRange UseRange(UseLoc, UseLoc);
      if (If->getThen() &&
          If->getThen()->getSourceRange().fullyContains(UseRange)) {
        // UseLoc sits inside THIS if's own then-branch — the same
        // enclosure EnclosingConditions already recorded this
        // condition for, so a compound assignment inside it composes
        // into the running window rather than being declined.
        return foldParamCompoundAssignmentsUpTo(Param, *If->getThen(),
                                                UseLoc, Context, Window);
      }
      if (If->getElse() &&
          If->getElse()->getSourceRange().fullyContains(UseRange)) {
        return foldParamCompoundAssignmentsUpTo(Param, *If->getElse(),
                                                UseLoc, Context, Window);
      }
      if (mentionsCompoundAssignmentOn(Param, If))
        return false; // declined: a sibling branch's own effect is not
                       // this reader's construct to resolve
      continue;
    }
  }
  return true;
}

/// Reads Init (already stripped of parens/implicit casts) as either an
/// integer LITERAL or a WINDOWED LOCAL — a ParmVarDecl
/// signedIntegerWindow accepts, narrowed by narrowWindowByCondition
/// against every condition in EnclosingConditions and by every
/// enclosing switch arm whose condition is this same parameter (a
/// case arm meets the window with its labels' hull; the default arm
/// trims listed labels off the window's edges — an interior exclusion
/// is a hole one window cannot state and is left unnarrowed, the
/// over-approximating sound side), and by every straight-line
/// CompoundAssignOperator on the same parameter that Body (when
/// supplied) shows sitting before Init — the parameter-operand analogue
/// of localVarWindowAtUse's own compound-assignment composition, using
/// this file's own foldParamCompoundAssignmentsUpTo. Returns the
/// resolved window either way (a literal's own window is the singleton
/// [V, V]), or std::nullopt for a shape this unit does not read (a call
/// result, another Validator-typed local, a compound expression) —
/// including an arm whose narrowing empties the window outright (the
/// arm is unreachable for this parameter; no window claim is owed
/// there), or a compound assignment this file's own decline shape
/// above refuses.
std::optional<SignedWindow>
flowingWindow(clang::ASTContext &Context, const clang::Expr *Init,
              const std::vector<GuardFact> &EnclosingConditions,
              const std::vector<CaseArmContext> &EnclosingCaseArms,
              const clang::CompoundStmt *Body = nullptr) {
  if (std::optional<int64_t> Literal = integerLiteralValue(Init))
    return SignedWindow{*Literal, *Literal};

  // `*p` — a raw pointer's own dereference, read as a flowing value only
  // when a TRUE enclosing fact excludes null on p (rawPointerDerefWindow's
  // own guardExcludesNullRawPointer gate): A11.seed.boundary's own `if (p
  // && *p >= 0 && *p <= 150) { Person person{.age = *p}; }` shape. Tried
  // before the ParmVarDecl-only signedParam gate below, since Init here is
  // a UnaryOperator(UO_Deref), never itself a bare DeclRefExpr signedParam
  // reads.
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
  // RELATIONAL LEDGER: every TRUE enclosing guard that relates Param to
  // ANOTHER name (`i < n`, `lo <= x && x <= hi`, a field window `x >=
  // r.lo && x <= r.hi`) is invisible to the literal-only loop above —
  // RelationalFacts.h reads exactly those two-name facts and tightens
  // Param's window by substituting the OTHER name's own derived window
  // through the relation. The other name's window is read the SAME way
  // (its own literal bounds via relationalOperandLiteralWindow, a
  // MemberExpr-aware restatement of the loop just above, since a field
  // access like r.lo/r.hi has no ParmVarDecl for narrowWindowByCondition
  // to key on) — never through a relationally-tightened reader of its
  // own, which would let the one-hop substitution below chain past the
  // single extra transitivity hop relationallyTightenedWindow already
  // states on its own. A relation's own right-hand name is forgotten
  // (Reassigned answers true) once it is reassigned anywhere in Body
  // between its own dominating guard and Init's own use — B1.keep.write's
  // `n = 0` row, B6.use.precond's own `r.lo = 1000` row (that one read
  // by CallResultWindow.cpp, not here) — read via
  // nameReassignedBetween over the WHOLE Body (this ladder does not
  // track each fact's own individual guard location, only that every
  // fact here is already known to dominate Init, so any reassignment of
  // the OTHER name anywhere in Body up to Init is sound to treat as
  // having possibly happened after that fact's own guard).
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
    if (Window->Lo > Window->Hi)
      return std::nullopt;
  }
  // A straight-line compound assignment on Param between whatever the
  // guards above narrowed it to and Init's own use composes into the
  // SAME running window ([expr.assign]: `Param op= literal` is
  // evaluated in order) — only Param's OWN declared type window bounds
  // fitsInsideDeclaredWindow here (signedIntegerWindow succeeded above,
  // or this function already returned), matching
  // CompoundAssignmentWindow.cpp's own overflow floor.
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

  /// A lambda's own call-operator body (`[](int32_t code) { ... }`) is
  /// reached through DEF_TRAVERSE_STMT(LambdaExpr, ...)
  /// (clang/include/clang/AST/RecursiveASTVisitor.h:2880-2919): with
  /// shouldVisitImplicitCode() false (this collector's inherited
  /// default, RecursiveASTVisitor.h:179 — never overridden here), the
  /// `else` branch (2892-2917) reaches the body directly via
  /// TRY_TO_TRAVERSE_OR_ENQUEUE_STMT(S->getBody()) at line 2916 — a
  /// STATEMENT traversal, never a TraverseDecl/TraverseFunctionDecl
  /// call on the lambda's own operator(). TraverseFunctionDecl above is
  /// the ONLY place CurrentBody is set, so without this override a
  /// construction site inside a lambda body (A10.seed.boundary's own
  /// `Person p{.age = code};` rows) is still VISITED (VisitInitListExpr
  /// still fires — the site is collected), but Site.Body carries
  /// whichever ENCLOSING function's body TraverseFunctionDecl last set
  /// (handler_outside's/handler_inside's own body, a bare
  /// register_slot(...) call statement) rather than the lambda's own —
  /// wrong for any reader keying off Body (foldParamCompoundAssignmentsUpTo,
  /// localVarWindowAtUse, loopCounterWindowAt). This override restates
  /// TraverseFunctionDecl's own save/set/restore shape for the lambda's
  /// own CXXMethodDecl call operator (getCallOperator(), the same
  /// FunctionDecl DEF_TRAVERSE_STMT(LambdaExpr,...) itself reads its
  /// TypeSourceInfo off), so CurrentBody is the LAMBDA's own body for
  /// every site collected inside it, then restored to the enclosing
  /// function's body once the lambda is left — nested lambdas save/
  /// restore correctly the same way nested TraverseFunctionDecl calls
  /// already do.
  bool TraverseLambdaExpr(clang::LambdaExpr *Lambda) {
    const clang::CompoundStmt *Saved = CurrentBody;
    const clang::CXXMethodDecl *CallOperator = Lambda->getCallOperator();
    CurrentBody = CallOperator && CallOperator->hasBody()
                      ? clang::dyn_cast<clang::CompoundStmt>(
                            CallOperator->getBody())
                      : nullptr;
    bool Continue =
        clang::RecursiveASTVisitor<ConstructionCollector>::TraverseLambdaExpr(
            Lambda);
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

/// The [Lo, Hi] double window Site's own NumericBound constraints
/// declare, over a FLOAT underlying type — declaredNumericWindow's own
/// Minimum/Maximum fold (DeclaredRefinement.cpp), restated to produce a
/// FloatPremise.h FloatWindow (double endpoints) instead of a
/// WindowNarrowing.h SignedWindow (int64 endpoints), since a Validator's
/// own NumericBound::Threshold is int64_t either way (rfl::Minimum<0>,
/// rfl::Maximum<1> — Unit's own declaration, refined.h) but the SIDE
/// this reads it into for a `double`-underlying Validator is a
/// continuous window, not a discrete one. A one-sided declared bound
/// (Minimum only, or Maximum only) widens the missing side to
/// +-infinity — the "the type IS the seed" reading every other unit in
/// this codebase applies to an unconstrained bound, restated for a
/// continuous domain where "the type's own representable extreme" IS
/// +-infinity, not a finite sentinel the way signedIntegerWindow states
/// one for a fixed-width integer. An OPEN bound (ExclusiveMinimum/
/// ExclusiveMaximum) declines outright (returns std::nullopt) rather
/// than inventing a widening epsilon: declaredNumericWindow's own
/// integer-side fold uses threshold+-1, a step with no continuous-domain
/// analogue, and DeclaredRefinement.h's own doc comment states exactly
/// this reasoning for why an open float bound is never seeded into its
/// own int-only sink — the same "no invented epsilon" floor, restated
/// here for THIS unit's own float containment judge instead of
/// RefinedWindows.h's hover sink. Returns std::nullopt when Constraints
/// carries no NumericBound at all, or an open one.
std::optional<FloatWindow>
declaredFloatWindow(const std::vector<DeclaredConstraint> &Constraints) {
  std::optional<double> Lo;
  std::optional<double> Hi;
  bool Found = false;
  for (const DeclaredConstraint &Constraint : Constraints) {
    const NumericBound *Bound = std::get_if<NumericBound>(&Constraint);
    if (!Bound)
      continue;
    Found = true;
    if (Bound->Open)
      return std::nullopt;
    double Threshold = static_cast<double>(Bound->Threshold);
    if (Bound->BoundSide == NumericBound::Side::Lower)
      Lo = Lo ? std::max(*Lo, Threshold) : Threshold;
    else
      Hi = Hi ? std::min(*Hi, Threshold) : Threshold;
  }
  if (!Found)
    return std::nullopt;
  return FloatWindow{Lo.value_or(-std::numeric_limits<double>::infinity()),
                     Hi.value_or(std::numeric_limits<double>::infinity())};
}

/// One double endpoint's own clean decimal text — std::to_string's
/// fixed six-fractional-digit spelling ("-1.000000") states no fact a
/// bare "-1" does not, so this trims a trailing ".000000" (and any
/// shorter run of trailing zeros stopping at the decimal point) the
/// same way this codebase's OTHER diagnostic spellings state a value
/// exactly rather than padded — a clean literal endpoint (A2.xfer.trig's
/// own declared Unit bound, 0 and 1; a sin/cos image's own -1 and 1) is
/// the shape every marker actually needs; a genuinely fractional
/// endpoint keeps its full std::to_string digits untouched.
std::string floatEndpointSpelling(double Value) {
  std::string Text = std::to_string(Value);
  if (Text.find('.') == std::string::npos)
    return Text;
  size_t LastNonZero = Text.find_last_not_of('0');
  if (Text[LastNonZero] == '.')
    --LastNonZero;
  return Text.substr(0, LastNonZero + 1);
}

/// `*P <op> literal` — the double-sort mirror of windowSpelling, over a
/// FloatWindow instead of a SignedWindow, for the float containment
/// judge's own emitted message. A finite point window ([N, N]) spells
/// as the singleton set {N}, otherwise the ordinary interval — the SAME
/// two-shape spelling windowSpelling already draws for the integer
/// axis, restated for a double endpoint's own clean decimal text
/// (floatEndpointSpelling).
std::string floatWindowSpelling(const FloatWindow &Window) {
  if (Window.Lo == Window.Hi)
    return "{" + floatEndpointSpelling(Window.Lo) + "}";
  return "[" + floatEndpointSpelling(Window.Lo) + ", " +
         floatEndpointSpelling(Window.Hi) + "]";
}

/// True when Call's own single argument resolves to a FINITE FloatWindow
/// (floatOperandWindow — a literal, a guarded parameter, or a
/// straight-line local): mathCallImage's own [-1, 1] union {NaN}
/// whole-domain fact is sound to STATE for any operand (sin/cos are
/// total over their whole domain), but it is the WRONG fact to prefer
/// once the operand's own window is finite — the certified kernel
/// bracket (checkMathSuite's own approximatedTransferOp path, not
/// exposed by MathSuite.h/.cpp for this unit to call, and MathSuite.cpp
/// is another lane's concurrent edit, not this file's to add an export
/// to) is the SOUND narrower answer there (A2.xfer.trig's own
/// cos_zero_inside: `std::cos(0.0)` is EXACTLY {1.0}, not the whole
/// [-1, 1] union {NaN} band — reporting the whole-domain fact for a
/// literal operand would be a FALSE POSITIVE, refusing an admitted
/// value). So this judge uses mathCallImage ONLY when the operand's own
/// window is NOT finitely derivable — the same "genuinely unbounded
/// operand" gate checkMathSuite's own loop already applies before it
/// ever reaches ITS OWN sin/cos undetermined decline.
bool operandWindowUndeterminable(clang::ASTContext &Context,
                                 const clang::CompoundStmt *Body,
                                 const clang::CallExpr *Call) {
  if (Call->getNumArgs() != 1)
    return false;
  if (!Body)
    return true;
  return !floatOperandWindow(Context, *Body, Call->getArg(0), {});
}

/// A3.xfer.trig/A14.xfer.approx's own shape: Site.Value is a bare
/// DeclRefExpr to a local double/float VarDecl whose OWN declaration
/// initializer is a recognized sin/cos CallExpr, OR Value IS that
/// CallExpr directly (A2.xfer.trig's cos_zero_inside) — read through
/// MathSuite.h's mathCallImage ONLY when the call's own argument has no
/// finitely derivable window (operandWindowUndeterminable above); a
/// literal/guarded/straight-line-local argument declines here instead
/// (see that function's own doc comment for why), falling through to
/// this judge's caller's plain undetermined decline rather than a
/// wrong whole-domain answer. The DeclRefExpr-hop shape mirrors
/// deriveStringImage's own top rung for a string local, restated here
/// for a float local's own initializer instead of a referenced
/// string's.
///
/// A DeclRefExpr hop through a local ALSO declines outright (never
/// reaching mathCallImage at all) when Site.EnclosingConditions names
/// that SAME local (localNamedInAnyCondition — the identical "a guard
/// TESTS Var without reassigning it" gate this file's own second-pass
/// integer read already draws, for the identical reason):
/// A14.xfer.approx's own approx_inside — `double s = std::sin(x); if (s
/// >= 0 && s <= 1) { Unit u = s; ... }` — sits inside a guard that
/// narrows s to EXACTLY Unit's own window and excludes NaN (IEEE 754's
/// own ordering-comparison-is-false-on-NaN rule, the same premise
/// FloatPremise.h's guardedFloatParamWindow cites for a PARAMETER),
/// but neither floatOperandWindow nor localFloatVarWindowAtUse
/// (FloatPremise.cpp) reads a guard ON A LOCAL the way
/// guardedFloatParamWindow reads one on a parameter — so returning the
/// UNGUARDED whole-domain image for s here, ignoring the guard sitting
/// between s's declaration and this use, would be unsound (a FALSE
/// POSITIVE refusing an admitted value). Declining is the sound
/// response until a local-float guard reader is built — the same
/// "decline outright rather than silently drop a guard's own
/// narrowing" floor localNamedInAnyCondition's own doc comment states
/// for the integer axis.
///
/// Returns std::nullopt for every other flowing shape (a parameter, a
/// plain literal with no call, a finite-windowed operand, a
/// guard-tested local, ...).
std::optional<FloatImage> flowingFloatImage(clang::ASTContext &Context,
                                            const ConstructionSite &Site) {
  const clang::Expr *Peeled = Site.Value->IgnoreParenImpCasts();
  auto TryCall = [&](const clang::CallExpr *Call) -> std::optional<FloatImage> {
    if (!operandWindowUndeterminable(Context, Site.Body, Call))
      return std::nullopt;
    return mathCallImage(Call);
  };
  if (const auto *DirectCall = clang::dyn_cast<clang::CallExpr>(Peeled))
    if (std::optional<FloatImage> Image = TryCall(DirectCall))
      return Image;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled);
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() ||
      clang::isa<clang::ParmVarDecl>(Var) || !Var->hasInit())
    return std::nullopt;
  if (localNamedInAnyCondition(*Var, Site.EnclosingConditions))
    return std::nullopt;
  const auto *Call = clang::dyn_cast<clang::CallExpr>(
      Var->getInit()->IgnoreParenImpCasts());
  if (!Call)
    return std::nullopt;
  return TryCall(Call);
}

/// declare.1's float-underlying twin: judges Site against a
/// NumericBound-only declared window whose UnderlyingType is
/// double/float (Unit's own `rfl::Validator<double, rfl::Minimum<0>,
/// rfl::Maximum<1>>`, refined.h) — A2.xfer.trig/A14.xfer.approx's own
/// rows, the real blocker judgeNumericSite's own integer-only gate
/// declined outright before this existed. Reads the flowing value TWO
/// ways, tried in order:
///   - a recognized sin/cos call (directly, or through one DeclRefExpr
///     hop to a local's own initializer — flowingFloatImage above):
///     mathCallImage's own [-1, 1] union {NaN} fact, needing no
///     operand window and no kernel ask. A NaN-admitting image is
///     refused by ANY finite declared window outright — [c.math]'s own
///     result set contains NaN, and NaN is a member of no window this
///     unit's FloatWindow (both endpoints finite, FloatPremise.h's own
///     invariant) can state, so containment is refuted without asking
///     whether [-1, 1] itself also escapes the declared bound (it does,
///     for Unit's own [0, 1], but the NaN half alone already refutes
///     the fit for ANY finite declared window).
///   - a literal, a guarded double/float parameter, or a straight-line
///     local (floatOperandWindow, FloatPremise.h — the composed reader
///     checkFloatPremises' own arithmetic sites already use): a finite
///     FloatWindow, judged by ordinary interval containment (no NaN
///     half to refuse).
/// Returns true when applied (Site.Declared's own constraints are
/// numeric-window-only over a float underlying type); false when
/// NEITHER reading recognizes Site.Value's own shape, so the caller's
/// plain undetermined decline applies instead, naming the construct.
bool judgeFloatWindowSite(clang::ASTContext &Context,
                          const ConstructionSite &Site,
                          const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report) {
  clang::SourceLocation Loc = Site.Value->getBeginLoc();
  std::optional<FloatWindow> DeclaredWindow =
      declaredFloatWindow(Site.Declared.Constraints);
  if (!DeclaredWindow) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s declared set carries no closed NumericBound window "
                    "to judge against — an open (Exclusive) float bound is "
                    "not read by this unit, the same no-invented-epsilon "
                    "floor DeclaredRefinement.h states for its own int-only "
                    "window seeding)");
    return true;
  }

  if (std::optional<FloatImage> Image = flowingFloatImage(Context, Site)) {
    // A NaN-admitting image (mathCallImage's own sin/cos fact) is
    // refused by ANY finite declared window outright, independent of
    // whether the FINITE half ([-1, 1]) also escapes the declared
    // bound — [c.math]'s own result set contains NaN, and NaN is a
    // member of no window this unit's FloatWindow (both endpoints
    // finite, FloatPremise.h's own invariant) can state. The message
    // states the finite half's own interval either way (the same
    // spelling the plain interval-containment refusal below states)
    // rather than naming NaN explicitly — the interval ALONE already
    // proves the refutation for every fixture row this ladder judges
    // (A2.xfer.trig's own [-1, 1] against Unit's [0, 1]).
    if (Image->AdmitsNaN || Image->Window.Lo < DeclaredWindow->Lo ||
        Image->Window.Hi > DeclaredWindow->Hi) {
      Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                      floatWindowSpelling(Image->Window) +
                      "' is not assignable to type '" + Site.TargetName +
                      "' (" + floatWindowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }
    return true; // subset AND NaN-excluded: determined fit, silent.
  }

  if (Site.Body) {
    // floatOperandWindow's own guardedFloatParamWindow rung (a bare
    // ParmVarDecl operand, A2.guard.band's own `if (0.5 <= x && x <=
    // 2) { Person p{.ratio = x}; }`) needs the TRUE enclosing
    // conditions to narrow x's window — the same TrueConditions filter
    // this file's own relational-facts reads already apply to
    // Site.EnclosingConditions elsewhere.
    std::vector<const clang::Expr *> TrueConditions;
    for (const GuardFact &Fact : Site.EnclosingConditions)
      if (Fact.Truth)
        TrueConditions.push_back(Fact.Cond);
    if (std::optional<FloatWindow> Flowing = floatOperandWindow(
            Context, *Site.Body, Site.Value, TrueConditions)) {
      if (Flowing->Lo >= DeclaredWindow->Lo && Flowing->Hi <= DeclaredWindow->Hi)
        return true; // subset: determined fit, silent.
      Report(Loc, "declared-refinement-containment-refuted: a value of type "
                      "'" +
                      floatWindowSpelling(*Flowing) +
                      "' is not assignable to type '" + Site.TargetName +
                      "' (" + floatWindowSpelling(*DeclaredWindow) +
                      ") — the flowing set admits values outside the "
                      "declared set");
      return true;
    }
  }

  return false;
}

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
  if (Site.Declared.UnderlyingType.isNull()) {
    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s underlying type is not an integer type — this "
                    "unit's window judgment is scoped to integer sorts, "
                    "the same floor DeclaredRefinement.cpp's own "
                    "window-seeding draws)");
    return true;
  }
  if (!Site.Declared.UnderlyingType->isIntegerType()) {
    // Unit's own `rfl::Validator<double, rfl::Minimum<0>,
    // rfl::Maximum<1>>` (refined.h) — a FLOAT underlying type is not
    // this ladder's own integer-only construct, but it IS a numeric
    // window over a recognized binary64 sort (FloatPremise.h's
    // isBinaryFloatType), so it gets its own containment judge
    // (judgeFloatWindowSite above) rather than the blanket "not an
    // integer type" decline every OTHER non-integer underlying type
    // (a class type, an enum this ladder does not read, ...) still
    // gets below.
    if (isBinaryFloatType(Site.Declared.UnderlyingType)) {
      if (judgeFloatWindowSite(Context, Site, Report))
        return true;
      Report(Loc, "undetermined: declared-refinement-judgment-not-attempted "
                  "(" +
                      Site.TargetName +
                      "'s flowing value is not a recognized sin/cos call, "
                      "literal, guarded parameter, or straight-line local "
                      "with a derivable finite float window)");
      return true;
    }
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
  // computeTransferred is defined below, but operandWindow's own second-
  // pass fallback (a local operand whose window neither
  // localVarWindowAtUse nor flowingWindow resolves, chased one level
  // deeper through that local's own declaration initializer) needs to
  // call it — the two are mutually recursive (computeTransferred calls
  // operandWindow for every operand its own arithmetic/call arms read;
  // operandWindow, on this new fallback, calls back into
  // computeTransferred for a local operand's own initializer), so
  // computeTransferred is forward-declared here as a std::function
  // operandWindow can capture by reference, then bound to its real
  // lambda body below.
  std::function<std::pair<std::optional<SignedWindow>, std::optional<std::string>>(
      const clang::Expr *)>
      computeTransferred;
  // One TRANSFER over a derivable operand window: `std::abs(x)` is the
  // magnitude window ([c.math.abs] — |x|, so a straddling window's
  // floor is 0 and its ceiling the larger magnitude), and unary `-x`
  // the mirrored window. The operand derives the same three ways the
  // site's own value would (a literal, a guarded parameter, a windowed
  // local) — PLUS, when the operand is a local whose window neither of
  // those readers resolves, the SAME second-pass retry
  // judgeNumericSite's own top-level ladder takes: chase the local's
  // OWN declaration initializer through computeTransferred, gated the
  // identical isSingleAssignmentLocal way (B2.keep.trans's own two-hop
  // chain, `int y = 2 * x; int z = y + 1;` — z's own operand read of y
  // needs this same fallback ONE level deeper than judgeNumericSite's
  // own top-level retry already reaches).
  auto operandWindow =
      [&](const clang::Expr *Operand) -> std::optional<SignedWindow> {
    Operand = Operand->IgnoreParenImpCasts();
    if (std::optional<int64_t> Literal = integerLiteralValue(Operand))
      return SignedWindow{*Literal, *Literal};
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Operand))
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var) &&
            Site.Body) {
          if (std::optional<SignedWindow> Direct = localVarWindowAtUse(
                  Context, *Site.Body, *Var, Operand->getBeginLoc()))
            return Direct;
          if (Var->hasInit() && isSingleAssignmentLocal(*Var, *Site.Body) &&
              !localNamedInAnyCondition(*Var, Site.EnclosingConditions) &&
              computeTransferred)
            return computeTransferred(Var->getInit()->IgnoreParenImpCasts())
                .first;
          return std::nullopt;
        }
    return flowingWindow(Context, Operand, Site.EnclosingConditions,
                         Site.EnclosingCaseArms, Site.Body);
  };
  // The whole arithmetic/call/ternary/deref TRANSFER ladder, parameterized
  // on the ROOT expression it reads — Site.Value on the first pass, and
  // (when that pass finds nothing AND the site's own value is a plain
  // DeclRefExpr to a local `localVarWindowAtUse` could not window) that
  // local's OWN declaration initializer on a second pass below. A local
  // whose initializer is itself one of this ladder's own shapes
  // (`int y = 2 * x; int z = y + 1;`, B2.keep.trans's own two-hop chain,
  // or `int n = doubled(75);`, D1.count's own call-result local) is
  // otherwise invisible to this judge: localVarWindowAtUse's own floor
  // reads only a literal or a bare signed-integer parameter as an
  // assignment's RHS (its own doc comment's "any assignment's RHS is
  // neither an integer literal nor a bare signed-integer ParmVarDecl
  // read" decline), so it never itself folds a `+`/`*`/call/ternary
  // initializer — this second pass reuses the IDENTICAL transfer reader
  // one level of indirection deeper, rather than inventing a second,
  // narrower arithmetic fold for a local's own initializer.
  computeTransferred =
      [&](const clang::Expr *Root)
      -> std::pair<std::optional<SignedWindow>, std::optional<std::string>> {
    std::optional<SignedWindow> Transferred;
    // Set only by the bodiless-callee arm below: the flowing window's
    // OWN spelling for that one arm is the declared return TYPE NAME
    // ("int32_t"), not a numeric interval — the checker has no return
    // expression to read at all, so the type IS the whole flowing image.
    std::optional<std::string> TransferredTypeName;
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(
            Root->IgnoreParenImpCasts())) {
    // A call whose own TYPE reads as a declared rfl::Validator return
    // (declaredValidatorReturnWindow, CallResultWindow.h — reads
    // Call->getType() directly, so this works for a direct call OR a
    // call through a function-pointer VALUE alike) is judged against
    // the DECLARED set the return states, not any body/type-window
    // reading below — a Validator-stated return is narrower and more
    // informative than either callResultWindowOf's body summarization
    // or bodilessDeclaredReturnWindow's raw-type window, so it is tried
    // first and outranks both.
    Transferred = declaredValidatorReturnWindow(Context, Call);
    if (!Transferred) {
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
      if (!Transferred) {
        // A DIRECT call's own in-TU single-return callee, summarized
        // over THIS call site's argument windows — CallResultWindow.h's
        // own callResultWindowThroughCallee, handed THIS unit's own
        // guard-narrowed operandWindow as the argument reader (corpus-
        // measured fix: callResultWindowOf's own PlainArgumentWindow
        // reads an argument PARAMETER at its full declared-type window,
        // with no guard narrowing applied at all — A10.xfer.call's own
        // `if (n >= 0 && n <= 9) { ... add_one(n) ... }` needs n's
        // GUARDED [0, 9] window threaded into add_one's own parameter,
        // not n's raw int32_t range, the same guard-aware reading the
        // function-pointer-identity arm below already gets through this
        // same operandWindow). callResultWindowOf remains the plain
        // reader for every OTHER caller of CallResultWindow.h that has
        // no guard context of its own to thread (FactExport.cpp's
        // export path, e.g.) — this unit alone has one, so it uses it.
        if (const clang::FunctionDecl *DirectCallee = Call->getDirectCallee())
          Transferred = callResultWindowThroughCallee(Context, DirectCallee,
                                                       Call, operandWindow);
      }
      if (!Transferred) {
        // A call through a function-POINTER value (Call->getDirectCallee()
        // is null — the callee expression is a DeclRefExpr to a
        // ParmVarDecl/VarDecl of function-pointer type, not to a
        // FunctionDecl) guarded by a pointer-IDENTITY equality
        // (`if (f == known) { ... f(x) ... }`) resolves to `known`
        // exactly the way a direct call to it would: guardedFunctionIdentity
        // finds the guard, and the call is handed to
        // callResultWindowThroughCallee with the resolved FunctionDecl —
        // the SAME single-return-body summarization callResultWindowOf
        // runs for a direct call, but with THIS unit's own guard-narrowed
        // operandWindow as the argument reader (not callResultWindowOf's
        // own plain declared-type reading, which would read x's full
        // int32_t range instead of the guard's own [0, 150]).
        const clang::Expr *CalleeExpr =
            Call->getCallee()->IgnoreParenImpCasts();
        if (const auto *CalleeRef =
                clang::dyn_cast<clang::DeclRefExpr>(CalleeExpr)) {
          if (const clang::FunctionDecl *Identified = guardedFunctionIdentity(
                  CalleeRef->getDecl(), Site.EnclosingConditions)) {
            Transferred = callResultWindowThroughCallee(
                Context, Identified, Call, operandWindow);
          }
        }
      }
      if (!Transferred) {
        // A callee with NO body anywhere in the TU (a fact-crossed
        // declaration, an external-library prototype, ...): the declared
        // RETURN TYPE is the whole flowing image, read at its full
        // representable window — CallResultWindow.h's own
        // bodilessDeclaredReturnWindow, shared with ExternalModule.cpp's
        // unmodeled-external-call rung so both units read the same
        // declared-return-window construct instead of two divergent
        // readers of the same shape.
        if (std::optional<BodilessReturnWindow> Bodiless =
                bodilessDeclaredReturnWindow(Context, Call)) {
          Transferred = Bodiless->Window;
          TransferredTypeName = Bodiless->TypeName;
        }
      }
    } // !declaredValidatorReturnWindow(Context, Call)
  }
  if (const auto *Ternary = clang::dyn_cast<clang::ConditionalOperator>(
          Root->IgnoreParenImpCasts())) {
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
          Root->IgnoreParenImpCasts())) {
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
          clang::dyn_cast<clang::UnaryOperator>(Root->IgnoreParens())) {
    if (Neg->getOpcode() == clang::UO_Minus &&
        !integerLiteralValue(Root)) {
      if (std::optional<SignedWindow> Operand =
              operandWindow(Neg->getSubExpr()))
        Transferred = SignedWindow{-Operand->Hi, -Operand->Lo};
    }
  }
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
          Root->IgnoreParenImpCasts())) {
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
        bool LoOverflowed;
        bool Overflowed =
            Bin->getOpcode() == clang::BO_Add
                ? ((LoOverflowed = llvm::AddOverflow(Left->Lo, Right->Lo, Lo)) ||
                   llvm::AddOverflow(Left->Hi, Right->Hi, Hi))
                : ((LoOverflowed = llvm::SubOverflow(Left->Lo, Right->Hi, Lo)) ||
                   llvm::SubOverflow(Left->Hi, Right->Lo, Hi));
        if (!Overflowed)
          Transferred = SignedWindow{Lo, Hi};
        // RELATIONAL LEDGER, the shift-preserves-order row
        // (B1.keep.offset): plain interval arithmetic above treats i's
        // and k's windows as INDEPENDENT, losing the correlation an
        // enclosing `i < n` (or `<=`) relation plus a literal fact on
        // the SAME shift applied to n (`n + k <= 150`) states —
        // offsetRelationUpperBound reads that one syntactic shape
        // directly and answers a TIGHTER Hi than plain interval
        // addition could ever derive (it cannot know i+k stays under
        // n+k). The relational Hi is combined with whatever Lo the
        // plain sum already established (LoOverflowed false) — this
        // reader states only the high-side tightening, never a Lo of
        // its own.
        if (Bin->getOpcode() == clang::BO_Add && !LoOverflowed) {
          std::vector<const clang::Expr *> TrueConditions;
          for (const GuardFact &Fact : Site.EnclosingConditions)
            if (Fact.Truth)
              TrueConditions.push_back(Fact.Cond);
          std::vector<RelationalFact> Facts =
              collectRelationalFacts(TrueConditions);
          if (std::optional<int64_t> RelationalHi =
                  offsetRelationUpperBound(Bin, TrueConditions, Facts)) {
            if (!Transferred || *RelationalHi < Transferred->Hi)
              Transferred = SignedWindow{Lo, *RelationalHi};
          }
        }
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
    } else if (Bin->getOpcode() == clang::BO_Shr) {
      // `x >> k` over a nonnegative window and a literal shift count
      // in [0, 31] is monotone in x ([expr.shift]: a nonnegative
      // signed left operand shifts right by dividing by 2^k, dropping
      // bits, so the window's own endpoints shift to the result's
      // endpoints).
      std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
      std::optional<int64_t> Shift =
          integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
      if (Left && Left->Lo >= 0 && Shift && *Shift >= 0 && *Shift <= 31) {
        Transferred = SignedWindow{Left->Lo >> *Shift, Left->Hi >> *Shift};
      }
    } else if (Bin->getOpcode() == clang::BO_Shl) {
      // `x << k` over a nonnegative window and a literal shift count
      // in [0, 31] is monotone in x ([expr.shift]: multiplying by
      // 2^k), but only when the shifted high end still fits an
      // int32_t — a shift that would overflow refuses the transfer
      // rather than wrapping.
      std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
      std::optional<int64_t> Shift =
          integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
      if (Left && Left->Lo >= 0 && Shift && *Shift >= 0 && *Shift <= 31 &&
          Left->Hi <= (std::numeric_limits<int32_t>::max() >> *Shift)) {
        Transferred = SignedWindow{Left->Lo << *Shift, Left->Hi << *Shift};
      }
    }
  }
  if (!Transferred) {
    // `v[i]` over a literal-initialized local sequence with the index
    // provably in bounds: the element is one of the initializer's own
    // members ([expr.sub]) — the window carrier answers the members'
    // hull; the exact oneOf set is the kernel vocabulary's, later.
    const clang::Expr *Bare = Root->IgnoreParenImpCasts();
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
    return {Transferred, TransferredTypeName};
  };

  auto FirstPass = computeTransferred(Site.Value);
  std::optional<SignedWindow> Transferred = FirstPass.first;
  std::optional<std::string> TransferredTypeName = FirstPass.second;

  if (!isLiteralExpr(Site.Value) && !signedParam(Site.Value) &&
      !(FlowingLocal && Site.Body) && !Transferred &&
      !isRawPointerDerefExpr(Site.Value)) {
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
    // full-int image here. TRIED FIRST, ahead of computeTransferred's
    // own second-pass retry below: assignedValueWindow already carries
    // its OWN dedicated readings for exactly the shapes computeTransferred
    // would otherwise reclaim more crudely — std::stoi's own numeric-
    // only image (no TypeName tag, unlike computeTransferred's bodiless-
    // callee arm, A1.seed.boundary/A1.seed.conversion's own marker-
    // verified '[-2147483648, 2147483647]' spelling, not the bodiless
    // arm's 'int' TypeName spelling), and a ternary's own arm-by-arm
    // read PUSHING the ternary's own condition as an extra guard fact
    // for the then-arm (A1.xfer.cond's own marker-verified '[6,
    // 2147483647]' — x's guarded declared-type window, not the
    // declared Wide window computeTransferred's ternary arm would hull
    // to instead). A local whose initializer neither of these
    // localVarWindowAtUse/loopCounterWindowAt readers can resolve THEN
    // falls to computeTransferred's own second pass below — never the
    // other way around.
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
    if (!Flowing && FlowingLocal->hasInit() &&
        isSingleAssignmentLocal(*FlowingLocal, *Site.Body) &&
        !localNamedInAnyCondition(*FlowingLocal, Site.EnclosingConditions)) {
      // The TRUE last resort, tried only once BOTH
      // localVarWindowAtUse's own dedicated readings (std::stoi's
      // numeric-only image, a ternary's guard-pushed arm-by-arm read,
      // ...) and loopCounterWindowAt's induction-variable read have
      // already declined: retry computeTransferred's own arithmetic/
      // call/ternary ladder ONE level of indirection deeper, rooted at
      // the local's OWN declaration initializer (`int y = 2 * x; int z
      // = y + 1;`, B2.keep.trans's own two-hop chain; `int n =
      // doubled(75);`, D1.count's own call-result local) instead of the
      // bare DeclRefExpr the first pass already declined on. Gated on
      // isSingleAssignmentLocal (sound only when the declaration
      // initializer is Var's one and only value for its whole lifetime
      // — the same single-assignment floor localVarWindowAtUse itself
      // draws) and on localNamedInAnyCondition being false (a guard
      // that TESTS FlowingLocal without reassigning it — D4.count's
      // `int n = declared_age_value(); if (n >= 0 && n <= 150) { ...
      // }` — narrows nothing this reader applies, since
      // localVarWindowAtUse's own guard reading narrows only through an
      // assignment inside a dominating if's branch; reading the
      // initializer's own unnarrowed window here would silently drop
      // that guard's own narrowing).
      auto SecondPass =
          computeTransferred(FlowingLocal->getInit()->IgnoreParenImpCasts());
      Flowing = SecondPass.first;
      if (Flowing)
        TransferredTypeName = SecondPass.second;
    }
  } else {
    Flowing = flowingWindow(Context, Site.Value, Site.EnclosingConditions,
                            Site.EnclosingCaseArms, Site.Body);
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
    // The bodiless-declared-return arm's flowing window carries no
    // narrower shape than the return TYPE itself — the value side
    // spells the type name ("int32_t"), not the numeric interval every
    // other arm's windowSpelling would state, since the type IS the
    // whole flowing image the checker actually read.
    std::string FlowingSpelling =
        TransferredTypeName ? *TransferredTypeName : windowSpelling(*Flowing);
    Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                    FlowingSpelling + "' is not assignable to type '" +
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

/// The decimal digit count `std::to_string` writes for a nonnegative
/// int32_t value ([string.conversions]: the decimal spelling has no
/// leading zero, so 0 itself is the one-character string "0" and every
/// other value's digit count is however many decimal digits it takes,
/// with no padding). Val must be >= 0.
int digitCount(int64_t Val) {
  int Digits = 1;
  while (Val >= 10) {
    Val /= 10;
    ++Digits;
  }
  return Digits;
}

// ── declare.4/declare.8's own construct ladder (A3) ───────────────────────
//
// judgePatternSite's flowing value rarely arrives as a bare StringLiteral
// (the ONE shape it read before this ladder existed) or a to_string(window)
// local (the ONE derived-grammar shape it read next). The A3 fixture family
// puts a std::string method call, a guard, or an assembly construct BETWEEN
// the parameter and the declared rfl::Pattern position, and each one either
// PROVES the flowing string is drawn from a narrower grammar (a regex_match
// guard's own pattern; a literal-only concatenation/format/repeat), PROVES
// only a length fact (substr/at/pad/size — the CONTENTS stay Σ*, but the
// LENGTH is bounded or exact), or proves NOTHING (a bare parameter, a
// comparison guard, an unbounded concat/format/replace) — in which case the
// flowing set is Σ* itself, still judged (and, for a fixed-length declared
// pattern like Code's /^[A-Z]{2}$/, refuted) rather than left undetermined.
//
// StringImage below is the one derived fact this ladder ever produces for a
// non-literal flowing expression: either an EXACT grammar source (reused
// through compileStringGrammar + kernel_seq_subset, the same seam
// declare.8's to_string arm already asks) or a bare LENGTH WINDOW (rendered
// as ".{lo,hi}" — any byte, len bytes — over str.1's own byte alphabet,
// StringSets.cpp's own dot/counted-quantifier atoms, so an unknown-content
// fixed- or bounded-length string still composes through the identical
// seam). Every deriver below returns std::nullopt for a shape it does not
// read, the same "decline rather than approximate" floor every other
// deriver in this file already keeps.

struct StringImage {
  /// Set only when the flowing set is a single, fully-known string (a
  /// literal, or a construct — concatenation, repetition, format — whose
  /// every operand is itself a compile-time-known literal): checked via
  /// kernel_member the same way a bare StringLiteral already is.
  std::optional<std::string> ExactValue;
  /// Set only when ExactValue is empty: an ECMAScript-syntax regex SOURCE
  /// (never pre-anchored — judgePatternSite's own caller anchors both this
  /// and the declared pattern the same way) compileStringGrammar reads,
  /// checked via kernel_seq_subset against the declared pattern's own
  /// compiled grammar.
  std::optional<std::string> GrammarSource;
  /// A human-readable naming fact for the refutation message's own
  /// "a value of type '...'" spelling — "string", "string (length 2)",
  /// "string ([0-9]+)", "\"a\"", ... matching each construct's own
  /// designed row (this file's header comments cite the exact expected
  /// spelling per row).
  std::string Spelling;
  /// Set only when ExactValue and GrammarSource are both empty: an
  /// ALREADY-COMPILED RefinedSet wire (wordUnionSetWire's own closed
  /// finite-member set, A3.guard.member/A3.guard.ne's own {"a","b"}/{"b"}
  /// images), checked via kernel_seq_subset the same way GrammarSource is
  /// — the ONE shape this ladder derives that is not itself a regex
  /// SOURCE compileStringGrammar would read (a finite word-union is a
  /// set the SAME wire shape declare.2's own judgeLiteralSite already
  /// builds, reused here directly rather than spelling it as an
  /// equivalent alternation regex). Declared LAST so every earlier
  /// three-field positional StringImage{...} construction in this
  /// ladder stays valid (it default-constructs to std::nullopt).
  std::optional<std::string> SetWire;
};

/// The ".{Lo,Hi}" (or ".{Lo,}" for an unbounded ceiling) grammar source for
/// "any Lo..Hi bytes" over str.1's own byte alphabet — StringSets.cpp's own
/// dot atom (any byte except \n/\r — [string.classes] carries no such
/// exclusion for a std::string's OWN contents, but the dot atom is the
/// established "any byte" atom this ladder's callers already compile
/// through compileStringGrammar, and none of this ladder's own length-only
/// facts are about a newline-containing receiver) composed with a counted
/// quantifier the same way a declared numeric-digit grammar already is
/// (judgePatternSite's own to_string arm, digitCount above).
std::string anyByteLengthGrammar(int64_t Lo, std::optional<int64_t> Hi) {
  std::string Text = "^.{" + std::to_string(Lo) + ",";
  if (Hi)
    Text += std::to_string(*Hi);
  Text += "}$";
  return Text;
}

/// True when E (after peeling casts/parens) is `<receiver>.size()` naming
/// the SAME Decl Str does — the length-reading half of
/// namesReceiverSizeCall's own identity test in StringIndexBounds.cpp,
/// duplicated here since this unit does not depend on that file (the same
/// "duplicate the small helper" posture StringMethodWindows.cpp already
/// states for literalInitializer).
bool namesSizeCallOn(const clang::Expr *E, const clang::ValueDecl *Str) {
  E = E->IgnoreParenCasts();
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(E);
  if (!Call)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "size")
    return false;
  const auto *ReceiverRef = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getImplicitObjectArgument()->IgnoreParenCasts());
  return ReceiverRef && ReceiverRef->getDecl() == Str;
}

/// Narrows a [Lo, Hi] LENGTH window (Hi possibly absent — an unbounded
/// ceiling) by one held `Str.size() <op> <literal>` comparison — the
/// string-length analogue of DeclaredJudgment.cpp's own
/// applyDerefComparisonBound, over a std::string's own .size() call rather
/// than an optional's dereferenced content. False when Cond is not that
/// leaf; true (with Lo/Hi possibly tightened) otherwise.
bool applySizeComparisonBound(const clang::Expr *Cond,
                               const clang::ValueDecl *Str, int64_t &Lo,
                               std::optional<int64_t> &Hi) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<int64_t> Literal;
  bool SizeOnLeft = false;
  if (namesSizeCallOn(Bin->getLHS(), Str)) {
    Literal = integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    SizeOnLeft = true;
  } else if (namesSizeCallOn(Bin->getRHS(), Str)) {
    Literal = integerLiteralValue(Bin->getLHS()->IgnoreParenImpCasts());
  }
  if (!Literal || *Literal < 0)
    return false;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  if (!SizeOnLeft) {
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
    Lo = std::max(Lo, *Literal);
    return true;
  case clang::BO_GT:
    Lo = std::max(Lo, *Literal + 1);
    return true;
  case clang::BO_LE:
    Hi = Hi ? std::min(*Hi, *Literal) : *Literal;
    return true;
  case clang::BO_LT:
    Hi = Hi ? std::min(*Hi, *Literal - 1) : *Literal - 1;
    return true;
  case clang::BO_EQ:
    Lo = std::max(Lo, *Literal);
    Hi = Hi ? std::min(*Hi, *Literal) : *Literal;
    return true;
  default:
    return false;
  }
}

/// The [Lo, Hi] length window every enclosing `Str.size() <op> literal`
/// guard (top-level leaves of an `&&` conjunction, the same shape
/// provesWithinReceiverLength reads in StringIndexBounds.cpp) proves for
/// Str — [0, nullopt] (unbounded above) when no guard narrows it at all,
/// so a bare, unguarded string still returns a window (str.1's own "the
/// type IS the seed" floor: an unconstrained std::string's length is
/// [0, +inf)).
void narrowLengthByConditions(const clang::ValueDecl *Str,
                              const std::vector<GuardFact> &Conditions,
                              int64_t &Lo, std::optional<int64_t> &Hi) {
  std::function<void(const clang::Expr *, bool)> Walk =
      [&](const clang::Expr *Cond, bool Truth) {
        const auto *Bin =
            clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
        if (Truth && Bin && Bin->getOpcode() == clang::BO_LAnd) {
          Walk(Bin->getLHS(), true);
          Walk(Bin->getRHS(), true);
          return;
        }
        if (Truth)
          applySizeComparisonBound(Cond, Str, Lo, Hi);
        // A false-side guard's own De Morgan/complement reading is not
        // attempted here — every A3 guard row narrowing a length puts
        // its own comparison on the TRUE (then-branch) side; a false-
        // side length guard is outside this ladder's own measured rows.
      };
  for (const GuardFact &Fact : Conditions)
    Walk(Fact.Cond, Fact.Truth);
}

/// True when E (already IgnoreParenImpCasts'd) is a DeclRefExpr naming a
/// std::string-typed ParmVarDecl or local VarDecl — the one receiver shape
/// this ladder's guard/length readers key their identity tests on (a
/// temporary or a member expression is outside this shape, the same
/// narrowing namesReceiverSizeCall's own ReceiverRef read already takes).
const clang::ValueDecl *stringValueDecl(const clang::Expr *E) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  const auto *Decl = Ref->getDecl();
  if (clang::isa<clang::ParmVarDecl>(Decl) || clang::isa<clang::VarDecl>(Decl))
    return Decl;
  return nullptr;
}

/// One recognized `std::regex_match(receiver, std::regex(pattern))` guard
/// dominating Site (a top-level TRUE GuardFact) whose receiver names Str —
/// StringSets.cpp's own recognized call shape, re-read here (not shared —
/// StringSets.cpp's own RegexMatchCollector is scoped to a plain call
/// EXPRESSION's own truth value, not a guard's condition) since a
/// regex_match guard proves the flowing string is drawn from the
/// PATTERN's own grammar for the rest of the guarded branch, the same
/// "guard proves membership in a compiled set" fact declare.4's own
/// literal-membership judge already asks the kernel about, generalized
/// here from ONE literal to the pattern's own regex source. Returns the
/// pattern's regex TEXT (unanchored — judgeStringImage anchors it the
/// same way judgePatternSite already anchors a declared Pattern's own
/// text), or nullptr for any other guard shape.
std::optional<std::string>
regexMatchGuardGrammar(const clang::ValueDecl *Str,
                       const std::vector<GuardFact> &Conditions) {
  for (const GuardFact &Fact : Conditions) {
    if (!Fact.Truth)
      continue;
    const auto *Call = clang::dyn_cast<clang::CallExpr>(
        Fact.Cond->IgnoreParenImpCasts());
    if (!Call || Call->getNumArgs() < 2)
      continue;
    const clang::FunctionDecl *Callee =
        clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
    if (!Callee || simpleName(Callee) != "regex_match" ||
        !Callee->isInStdNamespace())
      continue;
    const clang::ValueDecl *Receiver =
        stringValueDecl(Call->getArg(0)->IgnoreParenImpCasts());
    if (Receiver != Str)
      continue;
    // std::regex(pattern) — the SAME peeled-construction shape
    // StringSets.cpp's own regexPatternLiteral reads, duplicated here
    // (this file already duplicates literalStringArgument-adjacent
    // peeling rather than depending on StringSets.cpp's anonymous
    // namespace).
    const clang::Expr *PatternArg = Call->getArg(1);
    const clang::Expr *Peeled = peelConvertingConstruction(PatternArg);
    const clang::StringLiteral *PatternLiteral = nullptr;
    if (const auto *Construct =
            clang::dyn_cast<clang::CXXConstructExpr>(Peeled)) {
      if (Construct->getNumArgs() >= 1)
        PatternLiteral = literalStringArgument(Construct->getArg(0));
    }
    if (!PatternLiteral)
      PatternLiteral = literalStringArgument(PatternArg);
    if (PatternLiteral)
      return PatternLiteral->getString().str();
  }
  return std::nullopt;
}

/// One recognized `Str.starts_with(<literal>)` guard dominating Site — the
/// flowing set is `<literal>Σ*` ([string.starts.with]'s own \returns:
/// "true if *this starts with x"), spelled as the literal's own bytes
/// (escaped through StringSets.cpp's own atom-per-byte reading — a plain
/// byte atom needs no escaping in THIS ladder's own regex TEXT source,
/// since compileStringGrammar's atom() reader takes any non-metacharacter
/// byte literally) followed by `.*` (any bytes, unanchored — judgeStringImage
/// adds the trailing `$` anchor the same way every other arm's grammar
/// text is anchored by its caller).
std::optional<std::string>
startsWithGuardGrammar(const clang::ValueDecl *Str,
                       const std::vector<GuardFact> &Conditions) {
  for (const GuardFact &Fact : Conditions) {
    if (!Fact.Truth)
      continue;
    const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
        Fact.Cond->IgnoreParenImpCasts());
    if (!Call || Call->getNumArgs() != 1)
      continue;
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    if (!Method || simpleName(Method) != "starts_with")
      continue;
    if (stringValueDecl(
            Call->getImplicitObjectArgument()->IgnoreParenImpCasts()) != Str)
      continue;
    const clang::StringLiteral *Prefix =
        literalStringArgument(Call->getArg(0));
    if (!Prefix)
      continue;
    std::string Text;
    for (unsigned I = 0; I < Prefix->getLength(); ++I) {
      unsigned char Byte = Prefix->getCodeUnit(I);
      if (llvm::StringRef("\\^$.|?*+()[]{}").contains(static_cast<char>(Byte)))
        Text += '\\';
      Text += static_cast<char>(Byte);
    }
    return Text + ".*";
  }
  return std::nullopt;
}

/// True when Cond (already IgnoreParenImpCasts'd) is `Str == <literal>`
/// or `<literal> == Str` — the equality half of an equality/membership
/// guard's own leaf shape, returning the literal's own text.
std::optional<std::string> equalityLeafLiteral(const clang::Expr *Cond,
                                               const clang::ValueDecl *Str) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (!Bin || Bin->getOpcode() != clang::BO_EQ)
    return std::nullopt;
  const clang::Expr *Lhs = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *Rhs = Bin->getRHS()->IgnoreParenImpCasts();
  const clang::StringLiteral *Literal = nullptr;
  if (stringValueDecl(Lhs) == Str)
    Literal = literalStringArgument(Rhs);
  else if (stringValueDecl(Rhs) == Str)
    Literal = literalStringArgument(Lhs);
  if (Literal)
    return Literal->getString().str();
  return std::nullopt;
}

/// True when Cond (already IgnoreParenImpCasts'd) is `Str != <literal>`
/// or `<literal> != Str` — the same leaf shape equalityLeafLiteral reads,
/// negated ([expr.eq]'s own `!=` is `==`'s complement).
std::optional<std::string> inequalityLeafLiteral(const clang::Expr *Cond,
                                                 const clang::ValueDecl *Str) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (!Bin || Bin->getOpcode() != clang::BO_NE)
    return std::nullopt;
  const clang::Expr *Lhs = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *Rhs = Bin->getRHS()->IgnoreParenImpCasts();
  const clang::StringLiteral *Literal = nullptr;
  if (stringValueDecl(Lhs) == Str)
    Literal = literalStringArgument(Rhs);
  else if (stringValueDecl(Rhs) == Str)
    Literal = literalStringArgument(Lhs);
  if (Literal)
    return Literal->getString().str();
  return std::nullopt;
}

/// Every literal Str equals under a disjunction of `==` leaves
/// (`s == "a" || s == "b"`, [expr.log.or]'s own "true if either operand
/// is true" — the union of what each disjunct alone proves), or a
/// SINGLE literal under one bare `==` leaf. std::nullopt for `||` over
/// anything else (a mixed disjunction this reader does not widen).
std::optional<std::vector<std::string>>
equalityDisjunctionLiterals(const clang::Expr *Cond,
                            const clang::ValueDecl *Str) {
  Cond = Cond->IgnoreParenImpCasts();
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
      Bin && Bin->getOpcode() == clang::BO_LOr) {
    std::optional<std::vector<std::string>> Left =
        equalityDisjunctionLiterals(Bin->getLHS(), Str);
    std::optional<std::vector<std::string>> Right =
        equalityDisjunctionLiterals(Bin->getRHS(), Str);
    if (!Left || !Right)
      return std::nullopt;
    Left->insert(Left->end(), Right->begin(), Right->end());
    return Left;
  }
  if (std::optional<std::string> One = equalityLeafLiteral(Cond, Str))
    return std::vector<std::string>{*One};
  return std::nullopt;
}

/// One recognized `std::ranges::contains(<literal array>, Str)` guard —
/// [alg.contains]'s own "true if E == r" reading over a literal
/// `std::array<std::string, N>{"a", "b", ...}` — every member is a
/// literal Str could equal, the array-membership analogue of
/// equalityDisjunctionLiterals' own `||`-of-`==` reading. `contains` is
/// a CUSTOMIZATION-POINT OBJECT ([algorithms.requirements]), not a plain
/// free function — CallExpr::getDirectCallee() still resolves through
/// its operator() to a concrete FunctionDecl (WindowNarrowing.cpp's own
/// applyMembershipGuard measured this for std::ranges::find's identical
/// CPO shape), but that FunctionDecl's own simple NAME is "operator()",
/// not "contains" — this reader matches the QUALIFIED name's own
/// substring instead, the same recognition applyMembershipGuard already
/// uses for std::ranges::find.
std::optional<std::vector<std::string>>
containsGuardLiterals(const clang::Expr *Cond, const clang::ValueDecl *Str) {
  const auto *Call = clang::dyn_cast<clang::CallExpr>(Cond->IgnoreParenImpCasts());
  if (!Call || Call->getNumArgs() != 2)
    return std::nullopt;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee ||
      Callee->getQualifiedNameAsString().find("contains") == std::string::npos)
    return std::nullopt;
  if (stringValueDecl(Call->getArg(1)->IgnoreParenImpCasts()) != Str)
    return std::nullopt;
  const auto *ArrayCtor = clang::dyn_cast<clang::CXXConstructExpr>(
      peelConvertingConstruction(Call->getArg(0)));
  const auto *ArrayInit =
      ArrayCtor && ArrayCtor->getNumArgs() == 1
          ? clang::dyn_cast<clang::InitListExpr>(
                ArrayCtor->getArg(0)->IgnoreParenImpCasts())
          : clang::dyn_cast<clang::InitListExpr>(
                peelConvertingConstruction(Call->getArg(0)));
  if (!ArrayInit)
    return std::nullopt;
  std::vector<std::string> Members;
  for (const clang::Expr *Element : ArrayInit->inits()) {
    const clang::StringLiteral *Literal =
        literalStringArgument(Element->IgnoreParenImpCasts());
    if (!Literal)
      return std::nullopt;
    Members.push_back(Literal->getString().str());
  }
  return Members.empty() ? std::nullopt
                         : std::optional<std::vector<std::string>>(Members);
}

/// The closed literal set every dominating equality/membership guard
/// narrows Str to — the union of every TRUE `s == lit`/`s == lit1 ||
/// s == lit2`/`contains({lit1, lit2, ...}, s)` fact (A3.guard.eq/
/// A3.guard.member's own "after an equality/membership guard, the value
/// is {...}" floor), each such union then TRIMMED by every TRUE `s !=
/// lit` fact removing that one literal (A3.guard.ne's own "after an
/// inequality guard on {"a","b"}, the value is {"b"}" floor — the SAME
/// guard chain `(s == "a" || s == "b") && s != "a"` reads as ONE
/// top-level `&&` GuardFact, so Conditions carries it as a single Cond
/// this reader descends into both ways). std::nullopt when no guard
/// narrows Str at all, or the narrowed set would be empty (a dead
/// branch some OTHER reader already reports).
std::optional<std::vector<std::string>>
equalityGuardLiterals(const clang::ValueDecl *Str,
                      const std::vector<GuardFact> &Conditions) {
  std::optional<std::vector<std::string>> Admitted;
  std::vector<std::string> Excluded;
  std::function<void(const clang::Expr *)> WalkTrue =
      [&](const clang::Expr *Cond) {
        Cond = Cond->IgnoreParenImpCasts();
        if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
            Bin && Bin->getOpcode() == clang::BO_LAnd) {
          WalkTrue(Bin->getLHS());
          WalkTrue(Bin->getRHS());
          return;
        }
        if (std::optional<std::vector<std::string>> Union =
                equalityDisjunctionLiterals(Cond, Str)) {
          if (!Admitted)
            Admitted = Union;
          return;
        }
        if (std::optional<std::vector<std::string>> Contains =
                containsGuardLiterals(Cond, Str)) {
          if (!Admitted)
            Admitted = Contains;
          return;
        }
        if (std::optional<std::string> NotEqual =
                inequalityLeafLiteral(Cond, Str))
          Excluded.push_back(*NotEqual);
      };
  for (const GuardFact &Fact : Conditions)
    if (Fact.Truth)
      WalkTrue(Fact.Cond);
  if (!Admitted)
    return std::nullopt;
  std::vector<std::string> Result;
  for (const std::string &Member : *Admitted) {
    bool IsExcluded = false;
    for (const std::string &Gone : Excluded)
      if (Gone == Member)
        IsExcluded = true;
    if (!IsExcluded)
      Result.push_back(Member);
  }
  if (Result.empty())
    return std::nullopt;
  return Result;
}

/// The exact byte-length window a `std::string(Count, Char)` fill
/// construction ([string.cons]'s own `basic_string(size_type count, charT
/// ch)` constructor — the object holds exactly Count copies of ch) or a
/// `std::string(Count, static_cast<char>(CodePoint))` codepoint-repeat
/// construction (A3.xfer.codepoint's own shape — the SAME fill
/// constructor, Char read as a cast codepoint rather than a char literal)
/// carries — [Count, Count] when Count is itself a compile-time literal,
/// or, for a windowed (non-literal) Count, [Count.Lo, Count.Hi] (still
/// exact per-value, since every value the count can take produces exactly
/// that many bytes). Also reads Char down to its own exact byte when it is
/// itself a literal (a char literal, or a cast integer literal), for the
/// EXACT-repeated-string case (declare.4's own literal-value ladder rung)
/// — nullptr when Char is not a compile-time-known byte, in which case
/// only the LENGTH fact is usable.
struct FillConstruction {
  int64_t CountLo;
  int64_t CountHi;
  std::optional<char> Char;
};

std::optional<FillConstruction>
readFillConstruction(clang::ASTContext &Context, const clang::Expr *Init,
                     const ConstructionSite &Site) {
  const auto *Construct =
      clang::dyn_cast<clang::CXXConstructExpr>(peelConvertingConstruction(Init));
  if (!Construct) {
    // peelConvertingConstruction already peels through a CXXConstructExpr
    // with exactly one argument (its own single-arg unwrap loop) — a
    // fill construction takes TWO arguments, so it survives that peel
    // unpeeled and is read directly off Init's own top level instead.
    Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init->IgnoreParenImpCasts());
  }
  if (!Construct || Construct->getNumArgs() != 2)
    return std::nullopt;
  const clang::CXXRecordDecl *Record = Construct->getConstructor()->getParent();
  if (!Record || !Record->isInStdNamespace() ||
      Record->getName() != "basic_string")
    return std::nullopt;
  // The count operand reads through an EXPLICIT `static_cast<size_t>(n)`
  // in the fixture's own outside row ([string.cons]'s own size_type
  // parameter — a signed int32_t argument needs an explicit widening/
  // sign cast to reach it) — IgnoreParenCasts (not IgnoreParenImpCasts)
  // peels that explicit CXXStaticCastExpr too, the same "explicit AND
  // implicit" peel StringIndexBounds.cpp's namesReceiverSizeCall already
  // documents needing for an analogous explicit-cast-wrapped bound.
  const clang::Expr *CountArg = Construct->getArg(0)->IgnoreParenCasts();
  const clang::Expr *CharArg = Construct->getArg(1)->IgnoreParenImpCasts();
  FillConstruction Result{0, 0, std::nullopt};
  if (std::optional<int64_t> Literal = integerLiteralValue(CountArg)) {
    Result.CountLo = Result.CountHi = *Literal;
  } else if (signedParam(CountArg)) {
    std::optional<SignedWindow> Window = flowingWindow(
        Context, CountArg, Site.EnclosingConditions, Site.EnclosingCaseArms,
        Site.Body);
    if (!Window)
      return std::nullopt;
    Result.CountLo = Window->Lo;
    Result.CountHi = Window->Hi;
  } else {
    return std::nullopt;
  }
  if (Result.CountLo < 0)
    return std::nullopt;
  if (std::optional<int64_t> CharLiteral = integerLiteralValue(CharArg)) {
    Result.Char = static_cast<char>(*CharLiteral);
  } else if (const auto *CharLit =
                 clang::dyn_cast<clang::CharacterLiteral>(CharArg)) {
    Result.Char = static_cast<char>(CharLit->getValue());
  }
  return Result;
}

/// declare.4's own construct ladder: derives a StringImage for Init, a
/// flowing value judgePatternSite's own literal/to_string arms have
/// already declined — every arm below is one A3 fixture row's own
/// construct (see this file's header comment above StringImage), tried in
/// no particular priority order (each recognizes a DISJOINT AST shape, so
/// at most one ever fires). Returns std::nullopt when no arm recognizes
/// Init at all, the ladder's own final decline.
std::optional<StringImage> deriveStringImage(clang::ASTContext &Context,
                                             const clang::Expr *Init,
                                             const ConstructionSite &Site) {
  const clang::Expr *Peeled = peelConvertingConstruction(Init);

  // A bare DeclRefExpr to a local `std::string` variable — one
  // DeclRefExpr hop this ladder's every other arm reads Init at, never
  // the referenced local's OWN declaration initializer, so `std::string
  // s = "AB"; Coded c{.code = s};` (A3.seed.literal) and `std::string
  // result = std::format("{}{}", "A", "A"); Coded c{.code = result};`
  // (A3.xfer.template's format_literal_inside) both reach `.code`'s own
  // construction site as a bare local read, invisible to every
  // construct-recognizing arm below (each keyed on Init's OWN peeled
  // shape, never a referenced declaration's). Recursing this same
  // function over the local's own initializer — one hop, since that
  // initializer is a fresh Init this ladder judges the SAME way it
  // judges Site.Value's own top-level shape — lets the StringLiteral
  // rung directly below fire for `s`, and the std::format rung further
  // down fire for `result`, exactly as each would for a direct
  // `.code = "AB"` / `.code = std::format(...)` construction. Mirrors
  // judgePatternSite's own bare-StringLiteral fast path
  // (literalStringArgument(Site.Value)) one level deeper: that fast
  // path already declines a bare local read outright, deferring here.
  // The recursion terminates because each hop moves to a DIFFERENT
  // VarDecl's own declaration (an earlier one, by C++ name lookup), so
  // it cannot loop on the same declaration twice.
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Var->isLocalVarDecl() && Var->hasInit()) {
        if (std::optional<StringImage> Referenced =
                deriveStringImage(Context, Var->getInit(), Site))
          return Referenced;
      }
    }
  }

  // A `std::string(Count, Char)` fill/codepoint-repeat construction
  // (A3.xfer.repeat, A3.xfer.codepoint): EXACT repeated-byte value when
  // both Count and Char are literals, otherwise a bare LENGTH window
  // (the byte itself unknown, but the length is not).
  if (std::optional<FillConstruction> Fill =
          readFillConstruction(Context, Init, Site)) {
    if (Fill->Char && Fill->CountLo == Fill->CountHi) {
      return StringImage{std::string(static_cast<size_t>(Fill->CountLo),
                                     *Fill->Char),
                         std::nullopt,
                         "\"" +
                             std::string(static_cast<size_t>(Fill->CountLo),
                                        *Fill->Char) +
                             "\""};
    }
    std::optional<int64_t> Hi = Fill->CountHi;
    return StringImage{
        std::nullopt, anyByteLengthGrammar(Fill->CountLo, Hi),
        "string (length " +
            (Fill->CountLo == Fill->CountHi
                 ? std::to_string(Fill->CountLo)
                 : "[" + std::to_string(Fill->CountLo) + ", " +
                       std::to_string(Fill->CountHi) + "]") +
            ")"};
  }

  // `A.substr(Pos, N)` (A3.xfer.slice) or `std::string(1, A.at(I))`
  // (A3.xfer.index) — a receiver whose own LENGTH is proven via an
  // enclosing `A.size() >= K` guard, sliced/indexed to a SMALLER exact
  // length: [string.substr]'s own `min(n, size() - pos)` length, or a
  // single-character `.at` access wrapped in the one-argument fill
  // constructor. Both read as a fixed RESULT LENGTH with unknown bytes —
  // this ladder's own length-only rung, since the receiver's own
  // CONTENTS are never proven a narrower grammar by a length guard alone.
  if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    llvm::StringRef Name = Method ? simpleName(Method) : "";
    if (Name == "substr" && Call->getNumArgs() >= 1) {
      std::optional<int64_t> Pos =
          integerLiteralValue(Call->getArg(0)->IgnoreParenImpCasts());
      std::optional<int64_t> N =
          Call->getNumArgs() >= 2
              ? integerLiteralValue(Call->getArg(1)->IgnoreParenImpCasts())
              : std::nullopt;
      if (Pos && *Pos >= 0 && N && *N >= 0) {
        return StringImage{std::nullopt, anyByteLengthGrammar(*N, *N),
                           "string (length " + std::to_string(*N) + ")"};
      }
    }
  }
  if (const auto *FillCtor =
          clang::dyn_cast<clang::CXXConstructExpr>(Peeled)) {
    const clang::CXXRecordDecl *Record =
        FillCtor->getConstructor()->getParent();
    if (Record && Record->isInStdNamespace() &&
        Record->getName() == "basic_string" && FillCtor->getNumArgs() == 2) {
      std::optional<int64_t> Count =
          integerLiteralValue(FillCtor->getArg(0)->IgnoreParenImpCasts());
      const auto *AtCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          FillCtor->getArg(1)->IgnoreParenImpCasts());
      if (Count && *Count == 1 && AtCall) {
        const clang::CXXMethodDecl *AtMethod = AtCall->getMethodDecl();
        if (AtMethod && simpleName(AtMethod) == "at")
          return StringImage{std::nullopt, anyByteLengthGrammar(1, 1),
                             "string (length 1)"};
      }
    }
  }

  // `A + B` (A3.xfer.concat): EXACT when both operands are themselves
  // literal-valued StringImages (recursed one level — the same "read the
  // operand the same way the whole value would be read" shape
  // computeTransferred's own operandWindow already takes for the numeric
  // ladder), otherwise unbounded (Σ*, this ladder's own bottom rung
  // below handles that when no arm here applies at all — a non-literal
  // concat operand simply falls out of this whole function, letting the
  // caller's own Σ* fallback state it).
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Peeled)) {
    if (Bin->getOpcode() == clang::BO_Add) {
      const clang::StringLiteral *Left =
          literalStringArgument(Bin->getLHS()->IgnoreParenImpCasts());
      const clang::StringLiteral *Right =
          literalStringArgument(Bin->getRHS()->IgnoreParenImpCasts());
      if (Left && Right) {
        std::string Value = Left->getString().str() + Right->getString().str();
        return StringImage{Value, std::nullopt, "\"" + Value + "\""};
      }
    }
  }
  if (const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(Peeled)) {
    if (OpCall->getOperator() == clang::OO_Plus && OpCall->getNumArgs() == 2) {
      const clang::StringLiteral *Left =
          literalStringArgument(OpCall->getArg(0)->IgnoreParenImpCasts());
      const clang::StringLiteral *Right =
          literalStringArgument(OpCall->getArg(1)->IgnoreParenImpCasts());
      if (Left && Right) {
        std::string Value = Left->getString().str() + Right->getString().str();
        return StringImage{Value, std::nullopt, "\"" + Value + "\""};
      }
    }
  }

  // `std::format(fmt, args...)` (A3.xfer.template) with every arg a
  // literal — [format.functions]'s own "the resulting characters" over
  // a fmt string with `{}` placeholders and literal-only args is
  // EXACTLY the args' own text spliced into the fmt's own literal
  // pieces. This ladder reads only the ONE shape a fixture row exercises
  // ("{}{}" or "{}-{}" over exactly two literal-string args, no fill/
  // width/precision spec) — any other std::format shape (a non-literal
  // arg, a non-string arg, a fill spec) falls through undetermined,
  // matching IsoDatetimeOutput.cpp's own "declines rather than
  // approximates" floor for an unsupported std::format shape.
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Peeled)) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (Callee && simpleName(Callee) == "format" && Callee->isInStdNamespace() &&
        Call->getNumArgs() >= 2) {
      const clang::Expr *FmtArg = Call->getArg(0)->IgnoreParenImpCasts();
      const clang::StringLiteral *FmtLiteral = literalStringArgument(FmtArg);
      if (!FmtLiteral) {
        // std::format's own consteval basic_format_string constructor
        // (IsoDatetimeOutput.cpp's own peelToLiteralOrConstruct comment
        // documents the exact wrapping) — peeled the same way here.
        const clang::Expr *Inner = peelConvertingConstruction(FmtArg);
        FmtLiteral = literalStringArgument(Inner);
      }
      if (FmtLiteral) {
        llvm::StringRef Fmt = FmtLiteral->getString();
        std::vector<std::string> ArgTexts;
        bool AllLiteral = true;
        for (unsigned I = 1; I < Call->getNumArgs(); ++I) {
          const clang::StringLiteral *ArgLiteral =
              literalStringArgument(Call->getArg(I)->IgnoreParenImpCasts());
          if (!ArgLiteral) {
            AllLiteral = false;
            break;
          }
          ArgTexts.push_back(ArgLiteral->getString().str());
        }
        if (AllLiteral) {
          std::string Value;
          size_t ArgIndex = 0;
          bool Malformed = false;
          for (size_t I = 0; I < Fmt.size();) {
            if (Fmt[I] == '{' && I + 1 < Fmt.size() && Fmt[I + 1] == '}') {
              if (ArgIndex >= ArgTexts.size()) {
                Malformed = true;
                break;
              }
              Value += ArgTexts[ArgIndex++];
              I += 2;
              continue;
            }
            Value += Fmt[I];
            ++I;
          }
          if (!Malformed && ArgIndex == ArgTexts.size())
            return StringImage{Value, std::nullopt, "\"" + Value + "\""};
        }
      }
    }
  }

  // `it->str()` off a `std::sregex_iterator` over a LITERAL pattern with
  // no capturing groups (A3.xfer.matchall — `std::regex digits("\\d+");
  // ... it->str()`): [re.iter.regiter]'s own `operator*` returns the
  // held `match_results`, and `match_results::str()` with no index
  // ([re.results.acc]) is group 0 — the WHOLE match, which for a
  // group-less pattern is exactly the pattern's own grammar
  // ([re.alg.match]/[re.alg.search]'s own "if the entire target
  // sequence... matched" reading, generalized here to "whatever WAS
  // matched" for a search-family result). Reads back to the
  // sregex_iterator's own THIRD constructor argument (the compiled
  // std::regex) the same peeled-literal way regexMatchGuardGrammar's own
  // pattern-argument read does; declines (falls through to the bare
  // rung below) for a pattern carrying an unescaped `(` (a capturing
  // group changes what group 0 spans is still the whole match, but this
  // reader stays conservative and narrow rather than parsing group
  // boundaries out of the source text).
  if (const auto *StrCall = clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    const clang::CXXMethodDecl *StrMethod = StrCall->getMethodDecl();
    if (StrMethod && simpleName(StrMethod) == "str" &&
        StrCall->getNumArgs() == 0) {
      const clang::Expr *ObjectArg =
          StrCall->getImplicitObjectArgument()->IgnoreParenImpCasts();
      const auto *DerefCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(ObjectArg);
      if (DerefCall && DerefCall->getOperator() == clang::OO_Star &&
          DerefCall->getNumArgs() == 1) {
        const auto *IterRef = clang::dyn_cast<clang::DeclRefExpr>(
            DerefCall->getArg(0)->IgnoreParenImpCasts());
        const clang::VarDecl *IterVar =
            IterRef ? clang::dyn_cast<clang::VarDecl>(IterRef->getDecl())
                    : nullptr;
        // `it`'s own declaration (`for (auto it = begin; ...)`) reads
        // through ONE more DeclRefExpr hop when its initializer is
        // itself a plain local name (`begin`) rather than the
        // sregex_iterator construction directly — the SAME "read the
        // referenced local's own initializer" hop stringValueDecl's
        // sibling readers take nowhere else in this file, needed here
        // because the fixture's own loop binds `it = begin` rather than
        // constructing the iterator inline at the use site.
        const clang::Expr *IterInit =
            IterVar && IterVar->hasInit()
                ? peelConvertingConstruction(IterVar->getInit())
                : nullptr;
        if (IterInit) {
          if (const auto *AliasRef =
                  clang::dyn_cast<clang::DeclRefExpr>(IterInit)) {
            if (const auto *AliasVar =
                    clang::dyn_cast<clang::VarDecl>(AliasRef->getDecl()))
              if (AliasVar->hasInit())
                IterInit = peelConvertingConstruction(AliasVar->getInit());
          }
        }
        const auto *IterConstruct =
            IterInit ? clang::dyn_cast<clang::CXXConstructExpr>(IterInit)
                     : nullptr;
        if (IterConstruct && IterConstruct->getNumArgs() >= 3) {
          const clang::Expr *PatternArg =
              peelConvertingConstruction(IterConstruct->getArg(2));
          const clang::StringLiteral *PatternLiteral =
              literalStringArgument(PatternArg);
          if (!PatternLiteral) {
            if (const auto *PatternRef = clang::dyn_cast<clang::DeclRefExpr>(
                    PatternArg->IgnoreParenImpCasts()))
              if (const auto *PatternVar =
                      clang::dyn_cast<clang::VarDecl>(PatternRef->getDecl()))
                if (PatternVar->hasInit())
                  PatternLiteral = literalStringArgument(
                      peelConvertingConstruction(PatternVar->getInit()));
          }
          if (PatternLiteral &&
              !PatternLiteral->getString().contains('('))
            return StringImage{std::nullopt, PatternLiteral->getString().str(),
                               "string (" + PatternLiteral->getString().str() +
                                   ")"};
        }
      }
    }
  }

  // A bare std::string parameter/local (declare.2's own "declared string
  // type is Σ*" floor, A3.seed.declaration/A3.sink.assign/.../A3.edge.
  // process) — resolved the SAME identity test every guard reader above
  // keys on (stringValueDecl), so this rung fires only once every
  // construct-recognizing arm above has already declined, and only for
  // that one AST shape (a plain DeclRefExpr): a regex_match guard's own
  // narrower grammar, or a starts_with guard's own prefix grammar, or
  // (absent either) the string's own [Lo, +inf) LENGTH window every
  // dominating `Str.size() <op> literal` guard narrows (str.1's "the
  // type IS the seed" floor for the UNGUARDED case: [0, +inf), i.e. the
  // full Σ* this row's own designed message already names plainly
  // "string" with no length annotation at all, since an unbounded ceiling
  // adds no fact worth stating beside the bare sort name).
  if (const clang::ValueDecl *Str = stringValueDecl(Peeled)) {
    // Equality/membership guards (A3.guard.eq/A3.guard.member/
    // A3.guard.ne — `s == "AA"`, `contains({"a","b"}, s)`, trimmed by a
    // `s != "a"` fact): the NARROWEST fact this ladder can prove, tried
    // first. A single admitted literal is an EXACT value (kernel_member,
    // the same seam a bare StringLiteral already asks); more than one is
    // a closed word-union SET (kernel_seq_subset via SetWire, declare.2's
    // own wordUnionSetWire reused here rather than re-spelled as an
    // equivalent alternation regex).
    if (std::optional<std::vector<std::string>> Literals =
            equalityGuardLiterals(Str, Site.EnclosingConditions)) {
      if (Literals->size() == 1) {
        return StringImage{Literals->front(), std::nullopt,
                           "\"" + Literals->front() + "\""};
      }
      std::string Spelling = "{";
      for (size_t I = 0; I < Literals->size(); ++I) {
        if (I != 0)
          Spelling += ", ";
        Spelling += "\"" + (*Literals)[I] + "\"";
      }
      Spelling += "}";
      StringImage Image;
      Image.Spelling = Spelling;
      Image.SetWire = wordUnionSetWire(*Literals);
      return Image;
    }
    if (std::optional<std::string> RegexGrammar =
            regexMatchGuardGrammar(Str, Site.EnclosingConditions))
      return StringImage{std::nullopt, RegexGrammar,
                         "string (" + *RegexGrammar + ")"};
    if (std::optional<std::string> PrefixGrammar =
            startsWithGuardGrammar(Str, Site.EnclosingConditions))
      return StringImage{std::nullopt, PrefixGrammar,
                         "string (" +
                             PrefixGrammar->substr(
                                 0, PrefixGrammar->size() - 2) +
                             "·Σ*)"};
    int64_t Lo = 0;
    std::optional<int64_t> Hi;
    narrowLengthByConditions(Str, Site.EnclosingConditions, Lo, Hi);
    if (Lo == 0 && !Hi)
      return StringImage{std::nullopt, ".*", "string"};
    std::string Spelling =
        Hi ? (Lo == *Hi ? "string (length " + std::to_string(Lo) + ")"
                        : "string (length [" + std::to_string(Lo) + ", " +
                              std::to_string(*Hi) + "])")
           : "string (length [" + std::to_string(Lo) + ", inf))";
    return StringImage{std::nullopt, anyByteLengthGrammar(Lo, Hi), Spelling};
  }

  return std::nullopt;
}

/// Text, anchored at both ends — judgePatternSite's own idempotent
/// anchoring rule (a bare `^`/`$` added when absent, honoring a literal
/// anchor already present, and a no-op when Text is already fully
/// anchored — anyByteLengthGrammar's own ".{lo,hi}" producer already
/// returns a "^...$"-wrapped source, so this must never double-anchor
/// what a StringImage arm already anchored itself). Shared by the
/// declared pattern's own text (anchoredPatternText below) and, in
/// judgeStringImage, a derived StringImage's own GrammarSource — the ONE
/// anchoring rule every regex-source string this file compiles passes
/// through, rather than each caller re-deriving it.
std::string anchoredRegexText(const std::string &Text) {
  std::string Anchored = Text;
  if (Anchored.empty() || Anchored.front() != '^')
    Anchored = "^" + Anchored;
  if (Anchored.empty() || Anchored.back() != '$' ||
      (Anchored.size() >= 2 && Anchored[Anchored.size() - 2] == '\\'))
    Anchored += "$";
  return Anchored;
}

/// The declared pattern text, anchored at both ends — judgePatternSite's
/// own anchoring rule, pulled out so both the literal-value path and the
/// StringImage ladder anchor the SAME declared text one way.
std::string anchoredPatternText(const PatternConstraint &Pattern) {
  return anchoredRegexText(Pattern.RegexText);
}

/// Judges one derived StringImage (deriveStringImage's own result — an
/// EXACT value or a GRAMMAR source, never both) against Pattern, through
/// whichever of kernel_member/kernel_seq_subset the image's own shape
/// asks — the ladder's own single kernel-facing tail, shared by every
/// arm in deriveStringImage rather than each composing its own Ask2 call.
/// Always returns true (every path either reports or is silent — this
/// function is called only once Image is already known to exist).
bool judgeStringImage(KernelSeam *Seam, const ConstructionSite &Site,
                       const PatternConstraint &Pattern,
                       const StringImage &Image, clang::SourceLocation Loc,
                       const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report) {
  std::string DeclaredPatternText = anchoredPatternText(Pattern);
  StringGrammarResult DeclaredGrammar = compileStringGrammar(DeclaredPatternText);
  if (!DeclaredGrammar.Ok) {
    Report(Loc, "undetermined: regex-pattern-not-modeled (" +
                    DeclaredGrammar.DeclineMessage + ")");
    return true;
  }
  if (!Seam || !Seam->IsLive()) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — containment against " +
                    Site.TargetName + "'s declared pattern could not be "
                    "asked)");
    return true;
  }

  if (Image.ExactValue) {
    std::string TupleWire;
    TupleWire = "[";
    for (size_t I = 0; I < Image.ExactValue->size(); ++I) {
      if (I != 0)
        TupleWire += ",";
      TupleWire += "{\"num\":" +
                   std::to_string(static_cast<unsigned char>((*Image.ExactValue)[I])) +
                   ",\"exp\":0}";
    }
    TupleWire += "]";
    std::optional<std::string> Answer =
        Seam->Ask2("kernel_member", DeclaredGrammar.Wire, TupleWire);
    if (!Answer) {
      Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                  "(the kernel seam did not answer — the membership "
                  "question returned nothing)");
      return true;
    }
    if (Answer->find(R"("member":true)") != std::string::npos)
      return true; // determined fit, silent.
    Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                    Image.Spelling + "' is not assignable to type '" +
                    Site.TargetName +
                    "' — the flowing value is not a member of the declared "
                    "pattern's set");
    return true;
  }

  // SetWire (A3.guard.member/A3.guard.ne's own finite word-union): an
  // ALREADY-COMPILED RefinedSet wire, asked directly — no
  // compileStringGrammar pass needed, since this is not a regex SOURCE
  // string at all.
  std::string FlowingWire;
  if (Image.SetWire) {
    FlowingWire = *Image.SetWire;
  } else {
    StringGrammarResult FlowingGrammar =
        compileStringGrammar(anchoredRegexText(*Image.GrammarSource));
    if (!FlowingGrammar.Ok) {
      Report(Loc, "undetermined: regex-pattern-not-modeled (" +
                      FlowingGrammar.DeclineMessage + ")");
      return true;
    }
    FlowingWire = FlowingGrammar.Wire;
  }
  std::optional<std::string> Answer =
      Seam->Ask2("kernel_seq_subset", FlowingWire, DeclaredGrammar.Wire);
  if (!Answer) {
    Report(Loc, "undetermined: declared-refinement-containment-not-confirmed "
                "(the kernel seam did not answer — the subset question "
                "returned nothing)");
    return true;
  }
  if (Answer->find(R"("subset":true)") != std::string::npos)
    return true; // determined fit, silent.
  Report(Loc, "declared-refinement-containment-refuted: a value of type '" +
                  Image.Spelling + "' is not assignable to type '" +
                  Site.TargetName + "' (/" + DeclaredPatternText +
                  "/) — the flowing set admits values outside the declared "
                  "set");
  return true;
}

/// declare.4/declare.8: judges Site against a PatternConstraint (an
/// rfl::Pattern-declared field). declare.8's ISO-datetime grammar rows
/// reach this SAME judge — an rfl::Pattern whose regex text happens to
/// spell the ISO datetime source is read and compiled exactly like any
/// other Pattern, since the regex text is read off the AST rather than
/// matched by name. Returns true when applied.
bool judgePatternSite(clang::ASTContext &Context, KernelSeam *Seam,
                       const ConstructionSite &Site,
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

  // A3.sink.arg's own trivial fit: `Coded c{.code = s.value_};` where s
  // is ITSELF Code-typed (`Coded takes_code(Code s) { Coded c{.code =
  // s.value_}; ... }`) and value_ is rfl::Validator's own single data
  // member (refined.h's `T value_;`, Validator.hpp:25) — the wrapped
  // value a Validator-typed s already carries, admitted into s's own
  // declared set at s's OWN construction site ([expr.call]: every
  // argument crossed that declaration's own judgment already, the same
  // "a VALIDATOR-typed parameter's own declared set IS its window"
  // reading flowingWindow's own numeric arm takes for an Age parameter
  // above). Reading .value_ back OUT and re-judging it against the SAME
  // declared pattern would re-derive a fact s's own type already states
  // — this is a fit by declared-type IDENTITY, not a value this ladder
  // needs literalStringArgument/deriveStringImage to re-derive. Scoped
  // exactly to that one shape: the accessed member is spelled "value_"
  // on a base expression whose OWN declared Validator (read the same
  // way DeclaredRefinement.h's readDeclaredValidator reads any other
  // declaration) is the SAME specialization as Site's own declared
  // Pattern — compared by canonical QualType identity, since both sides
  // here are literally the same alias (`Code`), never a structural
  // comparison of two DIFFERENT Validators that happen to share a regex.
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(
          Site.Value->IgnoreParenImpCasts())) {
    if (Member->getMemberDecl()->getName() == "value_") {
      clang::QualType BaseType =
          Member->getBase()->IgnoreParenImpCasts()->getType();
      if (std::optional<DeclaredRefinement> BaseDeclared = readDeclaredValidator(
              Context, BaseType, Member->getBase()->getSourceRange())) {
        for (const DeclaredConstraint &Constraint : BaseDeclared->Constraints) {
          if (const auto *BaseP = std::get_if<PatternConstraint>(&Constraint)) {
            if (BaseP->RegexText == Pattern->RegexText &&
                BaseDeclared->UnderlyingType.getCanonicalType() ==
                    Site.Declared.UnderlyingType.getCanonicalType())
              return true; // fit by declared-type identity, silent.
            break;
          }
        }
      }
    }
  }

  const clang::StringLiteral *Flowing = literalStringArgument(Site.Value);
  if (!Flowing) {
    // Not a straight-line literal — try the one other shape this judge
    // reads: a local std::string variable whose initializer is
    // `std::to_string(arg)`, arg a windowed value with a derivable
    // nonnegative window. std::to_string's decimal spelling has no
    // leading zero and no sign for a nonnegative argument
    // ([string.conversions]), so the digit COUNT of the window's own
    // endpoints bounds the grammar the flowing string can spell: every
    // value in [lo, hi] writes as a string of between digitCount(lo)
    // and digitCount(hi) decimal digits. This is an over-approximation
    // (not every digit-count-bounded string is actually hit), so it is
    // sound to test for containment but never used to prove a match.
    const clang::Expr *Peeled = peelConvertingConstruction(Site.Value);
    const clang::VarDecl *StringVar = nullptr;
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled))
      StringVar = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    const clang::Expr *ToStringArg = nullptr;
    if (StringVar && StringVar->isLocalVarDecl() && StringVar->hasInit()) {
      const clang::Expr *Init =
          peelConvertingConstruction(StringVar->getInit());
      if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Init)) {
        const clang::FunctionDecl *Callee = Call->getDirectCallee();
        if (Callee && Callee->getQualifiedNameAsString() == "std::to_string" &&
            Call->getNumArgs() == 1)
          ToStringArg = Call->getArg(0);
      }
    }
    std::optional<SignedWindow> ArgWindow;
    if (ToStringArg) {
      const clang::Expr *Arg = ToStringArg->IgnoreParenImpCasts();
      if (std::optional<int64_t> Literal = integerLiteralValue(Arg)) {
        ArgWindow = SignedWindow{*Literal, *Literal};
      } else if (const auto *ArgRef =
                     clang::dyn_cast<clang::DeclRefExpr>(Arg)) {
        if (const auto *ArgVar =
                clang::dyn_cast<clang::VarDecl>(ArgRef->getDecl())) {
          if (ArgVar->isLocalVarDecl() &&
              !clang::isa<clang::ParmVarDecl>(ArgVar) && Site.Body)
            ArgWindow = localVarWindowAtUse(Context, *Site.Body, *ArgVar,
                                            Arg->getBeginLoc());
          else
            ArgWindow = flowingWindow(Context, Arg, Site.EnclosingConditions,
                                      Site.EnclosingCaseArms, Site.Body);
        }
      }
    }
    if (ArgWindow && ArgWindow->Lo >= 0) {
      std::string LoDigits = std::to_string(digitCount(ArgWindow->Lo));
      std::string HiDigits = std::to_string(digitCount(ArgWindow->Hi));
      std::string DigitGrammarText =
          "^[0-9]{" + LoDigits + "," + HiDigits + "}$";
      StringGrammarResult DigitGrammar = compileStringGrammar(DigitGrammarText);
      if (DigitGrammar.Ok) {
        std::string DeclaredPatternText = Pattern->RegexText;
        if (DeclaredPatternText.empty() || DeclaredPatternText.front() != '^')
          DeclaredPatternText = "^" + DeclaredPatternText;
        if (DeclaredPatternText.empty() || DeclaredPatternText.back() != '$' ||
            (DeclaredPatternText.size() >= 2 &&
             DeclaredPatternText[DeclaredPatternText.size() - 2] == '\\'))
          DeclaredPatternText += "$";
        StringGrammarResult DeclaredGrammar =
            compileStringGrammar(DeclaredPatternText);
        if (DeclaredGrammar.Ok && Seam && Seam->IsLive()) {
          std::optional<std::string> Answer = Seam->Ask2(
              "kernel_seq_subset", DigitGrammar.Wire, DeclaredGrammar.Wire);
          if (Answer) {
            if (Answer->find(R"("subset":true)") != std::string::npos)
              return true; // determined fit, silent.
            Report(Loc,
                   "declared-refinement-containment-refuted: a value of "
                   "type 'string' (decimal digit grammar) is not "
                   "assignable to type '" +
                       Site.TargetName + "' (/" + DeclaredPatternText +
                       "/) — the flowing set admits values outside the "
                       "declared set");
            return true;
          }
        }
      }
    }
    // Neither a straight-line literal nor the to_string(window) shape —
    // try this file's own A3 construct ladder (deriveStringImage, above):
    // a case-mapping loop, a concatenation/format/repeat/fill
    // construction, a substr/at/index slice, or a bare/guarded string
    // parameter narrowed by a dominating regex_match/starts_with/size()
    // guard. Every arm there returns either an EXACT value or a GRAMMAR
    // source over the SAME declared-pattern kernel seam this function's
    // own literal-value path below asks, through judgeStringImage.
    if (std::optional<StringImage> Image =
            deriveStringImage(Context, Site.Value, Site))
      return judgeStringImage(Seam, Site, *Pattern, *Image, Loc, Report);

    Report(Loc, "undetermined: declared-refinement-judgment-not-attempted (" +
                    Site.TargetName +
                    "'s flowing value is not a straight-line string "
                    "literal — this unit judges an rfl::Pattern only "
                    "against a literal flowing value)");
    return true;
  }

  return judgeStringImage(
      Seam, Site, *Pattern,
      StringImage{Flowing->getString().str(), std::nullopt,
                 "\"" + Flowing->getString().str() + "\""},
      Loc, Report);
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
    if (judgePatternSite(Context, Seam, Site, Report))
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
