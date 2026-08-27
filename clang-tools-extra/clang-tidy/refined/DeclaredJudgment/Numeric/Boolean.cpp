#include "DeclaredJudgment/Numeric/Boolean.h"
#include "DeclaredJudgment/FlowFacts/SingleAssignment.h"
#include "DeclaredJudgment/FlowFacts/SwitchArms.h"
#include "DeclaredJudgment/Numeric/FloatTransfer.h"
#include "clang/AST/Stmt.h"
#include "WindowNarrowing.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "llvm/ADT/StringRef.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

namespace {

/// The two-point sort a bool carries when nothing narrows it
/// ([basic.fundamental]/10: values of type bool are either true or
/// false). A closed, exact answer — never a decline.
SignedWindow bothValues() {
  return SignedWindow{0, 1, std::vector<int64_t>{0, 1}};
}

SignedWindow onePoint(bool Value) {
  int64_t N = Value ? 1 : 0;
  return SignedWindow{N, N, std::vector<int64_t>{N}};
}

/// True when Set can hold the named truth value.
bool admits(const SignedWindow &Set, bool Truth) {
  int64_t N = Truth ? 1 : 0;
  if (Set.Exact)
    return std::find(Set.Exact->begin(), Set.Exact->end(), N) !=
           Set.Exact->end();
  return Set.Lo <= N && N <= Set.Hi;
}

/// Builds the set from which truth values it admits. Both admitted is
/// the whole sort; exactly one is that point. Neither is impossible for
/// a value that exists, so it answers the whole sort rather than an
/// inverted window.
SignedWindow fromAdmitted(bool CanBeFalse, bool CanBeTrue) {
  if (CanBeFalse && CanBeTrue)
    return bothValues();
  if (CanBeTrue)
    return onePoint(true);
  if (CanBeFalse)
    return onePoint(false);
  return bothValues();
}

/// Peels the implicit conversions a bool wears on its way to an integer
/// or bool position, down to the expression whose own type is bool.
const clang::Expr *peelToBool(const clang::Expr *E) {
  return E ? E->IgnoreParenImpCasts() : nullptr;
}

/// Does Cond, holding with truth CondTruth, prove Var itself true or
/// false? Reads the shapes a bool name is guarded by: the bare name
/// (`if (result)`), its negation (`if (!result)`), and an explicit
/// comparison against a bool literal (`if (b == true)`). Answers
/// nothing for every other condition, which leaves the name's own set
/// untouched.
std::optional<bool> guardProvesBool(const clang::Expr *Cond,
                                    const clang::ValueDecl *Var,
                                    bool CondTruth) {
  const clang::Expr *C = peelToBool(Cond);
  if (!C)
    return std::nullopt;
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(C))
    if (UO->getOpcode() == clang::UO_LNot)
      return guardProvesBool(UO->getSubExpr(), Var, !CondTruth);
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(C)) {
    if (Bin->getOpcode() == clang::BO_EQ || Bin->getOpcode() == clang::BO_NE) {
      const clang::Expr *L = peelToBool(Bin->getLHS());
      const clang::Expr *R = peelToBool(Bin->getRHS());
      const auto *LLit = clang::dyn_cast_or_null<clang::CXXBoolLiteralExpr>(L);
      const auto *RLit = clang::dyn_cast_or_null<clang::CXXBoolLiteralExpr>(R);
      const clang::Expr *Name = LLit ? R : L;
      const clang::CXXBoolLiteralExpr *Lit = LLit ? LLit : RLit;
      if (Lit && Name) {
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Name)) {
          if (Ref->getDecl() == Var) {
            // `b == true` holding proves b true; `b != true` holding
            // proves b false; and the guard's own falsity flips each.
            bool Proves = Lit->getValue();
            if (Bin->getOpcode() == clang::BO_NE)
              Proves = !Proves;
            return CondTruth ? Proves : !Proves;
          }
        }
      }
    }
    // A conjunction that HOLDS proves each conjunct; a disjunction that
    // FAILS proves each disjunct's complement ([expr.log.and],
    // [expr.log.or]). The other two sides prove nothing about a single
    // operand, since either operand alone could have decided the result.
    if ((Bin->getOpcode() == clang::BO_LAnd && CondTruth) ||
        (Bin->getOpcode() == clang::BO_LOr && !CondTruth)) {
      if (std::optional<bool> Left =
              guardProvesBool(Bin->getLHS(), Var, CondTruth))
        return Left;
      return guardProvesBool(Bin->getRHS(), Var, CondTruth);
    }
  }
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(C))
    if (Ref->getDecl() == Var)
      return CondTruth;
  return std::nullopt;
}

/// What the enclosing switch arms pin a bool NAME to. [stmt.switch]:
/// "If one of the case constants has the same value as the condition,
/// control is passed to the statement following the matched case
/// label. If no case constant matches the condition, and if there is a
/// default label, control passes to the statement labeled by the
/// default label" (specifications/cpp/source/statements.tex 486-493).
/// So inside a case arm on `switch (name)` the name holds one of
/// exactly that arm's label values, and inside the default arm it
/// holds none of the listed ones. Over bool's own
/// two points ([basic.fundamental]: "Values of type bool are either
/// true or false", promoted to 0 and 1 by [conv.prom],
/// specifications/cpp/source/expressions.tex 980-984) that leaves at
/// most those two members, so the answer
/// is an exact set — {1} inside `case true:`, {0} inside `case false:`,
/// and an empty set when the arms jointly exclude everything (a dead
/// arm, which owes no window claim).
std::optional<SignedWindow> caseArmWindow(clang::ASTContext &Context,
                                          const ConstructionSite &Site,
                                          const clang::ValueDecl *Var) {
  std::vector<int64_t> Members{0, 1};
  bool Pinned = false;
  for (const CaseArmContext &Arm : Site.EnclosingCaseArms) {
    if (!Arm.Valid || !Arm.SwitchCond || !Arm.Switch)
      continue;
    const auto *Ref = clang::dyn_cast_or_null<clang::DeclRefExpr>(
        peelToBool(Arm.SwitchCond));
    if (!Ref || Ref->getDecl() != Var)
      continue;
    std::vector<int64_t> Kept;
    if (!Arm.IsDefault) {
      for (int64_t Member : Members)
        if (std::find(Arm.LabelValues.begin(), Arm.LabelValues.end(), Member) !=
            Arm.LabelValues.end())
          Kept.push_back(Member);
    } else {
      // The default arm excludes every LISTED label of its own switch.
      for (int64_t Member : Members) {
        bool Listed = false;
        for (const clang::SwitchCase *Case = Arm.Switch->getSwitchCaseList();
             Case; Case = Case->getNextSwitchCase()) {
          const auto *Labeled = clang::dyn_cast<clang::CaseStmt>(Case);
          if (!Labeled || Labeled->getRHS())
            continue;
          if (std::optional<int64_t> Value =
                  caseLabelValue(Context, Labeled->getLHS()))
            if (*Value == Member) {
              Listed = true;
              break;
            }
        }
        if (!Listed)
          Kept.push_back(Member);
      }
    }
    Members = std::move(Kept);
    Pinned = true;
  }
  if (!Pinned)
    return std::nullopt;
  int64_t Lo = Members.empty() ? 1 : Members.front();
  int64_t Hi = Members.empty() ? 0 : Members.back();
  return SignedWindow{Lo, Hi, Members};
}

} // namespace

bool isBooleanValued(const clang::Expr *E) {
  const clang::Expr *Bare = peelToBool(E);
  return Bare && Bare->getType()->isBooleanType();
}

std::optional<SignedWindow>
booleanWindow(clang::ASTContext &Context, const ConstructionSite &Site,
              const clang::Expr *E, const OperandWindowFn &operandWindow) {
  const clang::Expr *Bare = peelToBool(E);
  if (!Bare || !Bare->getType()->isBooleanType())
    return std::nullopt;

  // `true` / `false` — the value itself.
  if (const auto *Lit = clang::dyn_cast<clang::CXXBoolLiteralExpr>(Bare))
    return onePoint(Lit->getValue());

  // Any bool-valued expression clang folds to a compile-time constant IS
  // that one value ([expr.const]) — `std::floor(5.0) == 5.0` is exactly
  // {true}, `std::isnan(0.5)` exactly {false}. Asked of clang rather
  // than re-derived, the same way LocalWindow.cpp's own integer constant
  // arm asks EvaluateAsInt. Without this, a predicate over literal
  // arguments fell through to the whole sort below and a provably
  // in-set value was refused.
  if (!Bare->isValueDependent()) {
    bool Folded = false;
    if (Bare->EvaluateAsBooleanCondition(Folded, Context))
      return onePoint(Folded);
  }

  // `!x` — [expr.unary.op]/9: the operand is contextually converted to
  // bool and the result is the complement. Complementing the operand's
  // own set is exactly that, pointwise.
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(Bare)) {
    if (UO->getOpcode() == clang::UO_LNot) {
      // The operand need not be bool: `!!1` negates an int, whose
      // contextual conversion to bool is [conv.bool] — a zero value
      // becomes false, any other value true. So an operand with a known
      // integer set maps through that clause first.
      std::optional<SignedWindow> Operand =
          booleanWindow(Context, Site, UO->getSubExpr(), operandWindow);
      if (!Operand && operandWindow)
        if (std::optional<SignedWindow> AsInt =
                operandWindow(UO->getSubExpr())) {
          // [conv.bool]: zero becomes false, everything else true.
          bool CanBeZero = AsInt->Exact
                               ? std::find(AsInt->Exact->begin(),
                                           AsInt->Exact->end(),
                                           int64_t{0}) != AsInt->Exact->end()
                               : (AsInt->Lo <= 0 && 0 <= AsInt->Hi);
          bool CanBeNonZero = AsInt->Exact
                                  ? std::any_of(AsInt->Exact->begin(),
                                                AsInt->Exact->end(),
                                                [](int64_t V) { return V != 0; })
                                  : (AsInt->Lo != 0 || AsInt->Hi != 0);
          Operand = fromAdmitted(CanBeZero, CanBeNonZero);
        }
      if (!Operand)
        return bothValues();
      return fromAdmitted(/*CanBeFalse=*/admits(*Operand, true),
                          /*CanBeTrue=*/admits(*Operand, false));
    }
  }

  // A FLOAT comparison whose two operand sets the float ladder derives
  // ([expr.rel]/[expr.eq]): `std::floor(5.0) == 5.0` is exactly {true},
  // `std::floor(0.5) == 0.5` exactly {false}. Decided over the two finite
  // windows the same way the integer arm below decides its own — each
  // operator is monotone in each argument over a contiguous window, so
  // the extreme corners name both possible outcomes. Read BEFORE the
  // bool-operand block below, whose `==`/`!=` arm answers the whole sort
  // the moment either operand is not itself bool-valued. A set carrying
  // any non-finite member stays the whole sort: NaN makes every ordering
  // and every equality false, a case this corner reading does not state.
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Bare)) {
    clang::BinaryOperatorKind Op = Bin->getOpcode();
    bool IsComparison = Op == clang::BO_EQ || Op == clang::BO_NE ||
                        Op == clang::BO_LT || Op == clang::BO_GT ||
                        Op == clang::BO_LE || Op == clang::BO_GE;
    if (IsComparison && Bin->getLHS()->getType()->isFloatingType() &&
        Bin->getRHS()->getType()->isFloatingType()) {
      std::optional<FloatSet> Left =
          transferFloat(Context, Site, Bin->getLHS());
      std::optional<FloatSet> Right =
          transferFloat(Context, Site, Bin->getRHS());
      if (Left && Right && Left->onlyFinite() && Right->onlyFinite()) {
        bool CanBeTrue = false;
        bool CanBeFalse = false;
        for (double A : {Left->Window.Lo, Left->Window.Hi}) {
          for (double B : {Right->Window.Lo, Right->Window.Hi}) {
            bool Result = false;
            switch (Op) {
            case clang::BO_EQ:
              Result = A == B;
              break;
            case clang::BO_NE:
              Result = A != B;
              break;
            case clang::BO_LT:
              Result = A < B;
              break;
            case clang::BO_GT:
              Result = A > B;
              break;
            case clang::BO_LE:
              Result = A <= B;
              break;
            default:
              Result = A >= B;
              break;
            }
            (Result ? CanBeTrue : CanBeFalse) = true;
          }
        }
        // Equality over two POINT sets is decided; over any wider window
        // an interior value could match, so `==` can also be true and
        // `!=` can also be false. The corner scan alone does not see
        // that, so a non-point operand widens the equality answer.
        bool PointSides = Left->Window.Lo == Left->Window.Hi &&
                          Right->Window.Lo == Right->Window.Hi;
        if (!PointSides && (Op == clang::BO_EQ || Op == clang::BO_NE)) {
          CanBeTrue = true;
          CanBeFalse = true;
        }
        return fromAdmitted(CanBeFalse, CanBeTrue);
      }
    }
  }

  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Bare)) {
    clang::BinaryOperatorKind Op = Bin->getOpcode();
    if (Op == clang::BO_LAnd || Op == clang::BO_LOr || Op == clang::BO_EQ ||
        Op == clang::BO_NE) {
      std::optional<SignedWindow> Left =
          booleanWindow(Context, Site, Bin->getLHS(), operandWindow);
      std::optional<SignedWindow> Right =
          booleanWindow(Context, Site, Bin->getRHS(), operandWindow);
      // `==`/`!=` reach here only when BOTH operands are bool-valued. A
      // float comparison was already decided by the float arm above, and
      // any other operand types make this an integer or pointer relation
      // this unit does not model — the whole sort, never a wrong
      // narrowing.
      if ((Op == clang::BO_EQ || Op == clang::BO_NE) && (!Left || !Right))
        return bothValues();
      if (!Left)
        Left = bothValues();
      if (!Right)
        Right = bothValues();
      // Pointwise over the two operand sets: every pair the operands
      // can jointly take contributes its own result value.
      // [expr.log.and]: true iff both are true. [expr.log.or]: true iff
      // either is true. `==`/`!=` on bools are equality and its
      // complement — the exclusive-or the row's claim names.
      bool CanBeFalse = false;
      bool CanBeTrue = false;
      for (bool L : {false, true}) {
        if (!admits(*Left, L))
          continue;
        for (bool R : {false, true}) {
          if (!admits(*Right, R))
            continue;
          bool Result = false;
          switch (Op) {
          case clang::BO_LAnd:
            Result = L && R;
            break;
          case clang::BO_LOr:
            Result = L || R;
            break;
          case clang::BO_EQ:
            Result = (L == R);
            break;
          default:
            Result = (L != R);
            break;
          }
          (Result ? CanBeTrue : CanBeFalse) = true;
        }
      }
      return fromAdmitted(CanBeFalse, CanBeTrue);
    }
    // An ORDERING comparison over integer operands ([expr.rel]): the
    // result is decided by the two operand WINDOWS. `x > 3` on x ∈ [0, 2]
    // can only be false; on x ∈ [5, 9] only true; on x ∈ [0, 9] either.
    // Each side's window comes from the integer axis, and the answer
    // names which truth values some admissible pair produces. An operand
    // whose window is not derivable leaves the result the whole sort.
    if (Op == clang::BO_LT || Op == clang::BO_GT || Op == clang::BO_LE ||
        Op == clang::BO_GE) {
      if (!operandWindow)
        return bothValues();
      const clang::Expr *L = peelToBool(Bin->getLHS());
      const clang::Expr *R = peelToBool(Bin->getRHS());
      if (!L || !R || !L->getType()->isIntegerType() ||
          !R->getType()->isIntegerType())
        return bothValues();
      std::optional<SignedWindow> Left = operandWindow(Bin->getLHS());
      std::optional<SignedWindow> Right = operandWindow(Bin->getRHS());
      if (!Left || !Right || Left->Lo > Left->Hi || Right->Lo > Right->Hi)
        return bothValues();
      // Over the two hulls: a comparison is possible-true when SOME pair
      // satisfies it and possible-false when some pair does not. The
      // extreme corners decide both, since each operator is monotone in
      // each argument over a contiguous window.
      bool CanBeTrue = false;
      bool CanBeFalse = false;
      for (int64_t A : {Left->Lo, Left->Hi}) {
        for (int64_t B : {Right->Lo, Right->Hi}) {
          bool Result = false;
          switch (Op) {
          case clang::BO_LT:
            Result = A < B;
            break;
          case clang::BO_GT:
            Result = A > B;
            break;
          case clang::BO_LE:
            Result = A <= B;
            break;
          default:
            Result = A >= B;
            break;
          }
          (Result ? CanBeTrue : CanBeFalse) = true;
        }
      }
      return fromAdmitted(CanBeFalse, CanBeTrue);
    }
  }

  // A bool NAME — a parameter or a local. Its enclosing guards decide,
  // and a single-assignment local's own initializer is read through this
  // same ladder when no guard narrows it.
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Bare)) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var)
      return bothValues();
    for (const GuardFact &Fact : Site.EnclosingConditions)
      if (std::optional<bool> Proved =
              guardProvesBool(Fact.Cond, Var, Fact.Truth))
        return onePoint(*Proved);
    // An enclosing switch ARM decides the name exactly as a guard does.
    // [stmt.switch]: control transfers to the label whose constant
    // matches the promoted condition, so inside `case true:` on
    // `switch (b)` the value of b is that label's own — {true} — and
    // inside `case false:` it is {false}. The integer path
    // (FlowFacts/FlowingWindow.cpp's flowingWindow) already reads these
    // arms; this ladder answered before it and returned the whole sort,
    // so a name the arm pinned to one value was refused against a
    // one-point declared set.
    if (std::optional<SignedWindow> FromArm = caseArmWindow(Context, Site, Var))
      return *FromArm;
    if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var) &&
        Var->hasInit() && Site.Body &&
        isSingleAssignmentLocal(*Var, *Site.Body))
      if (std::optional<SignedWindow> FromInit = booleanWindow(
              Context, Site, Var->getInit(), operandWindow))
        return FromInit;
    return bothValues();
  }

  // A <cmath> SORT PREDICATE over an operand whose float set is known:
  // `std::isnan(0.5)` is exactly {false}, `std::isnan(std::nan(""))`
  // exactly {true}. The operand's set comes from the float ladder, which
  // already reads every recognized <cmath> call and every literal, and
  // the predicate then reads that set's own membership bits rather than
  // being folded by the host (libc++ does not make these constexpr, so
  // clang's own evaluator declines them).
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Bare)) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (Callee && Call->getNumArgs() == 1 && Callee->getIdentifier() &&
        !clang::isa<clang::CXXMethodDecl>(Callee)) {
      llvm::StringRef Name = Callee->getIdentifier()->getName();
      if (Name == "isnan" || Name == "isinf" || Name == "isfinite") {
        if (std::optional<FloatSet> Operand =
                transferFloat(Context, Site, Call->getArg(0))) {
          bool HasNaN = Operand->NaN;
          bool HasInf = Operand->PlusInfinity || Operand->MinusInfinity;
          bool HasFin = Operand->HasFinite;
          if (!Operand->Undefined) {
            if (Name == "isnan")
              return fromAdmitted(/*CanBeFalse=*/HasFin || HasInf,
                                  /*CanBeTrue=*/HasNaN);
            if (Name == "isinf")
              return fromAdmitted(/*CanBeFalse=*/HasFin || HasNaN,
                                  /*CanBeTrue=*/HasInf);
            return fromAdmitted(/*CanBeFalse=*/HasNaN || HasInf,
                                /*CanBeTrue=*/HasFin);
          }
        }
      }
    }
  }

  // Every other bool-valued expression — a call returning bool, a
  // member read, a relational comparison this unit does not model. Its
  // value is one of the sort's own two, which is a closed answer.
  return bothValues();
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
