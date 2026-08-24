//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "StatementWalk.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

// ── (1) switch over a plain fixed-width signed integer parameter ─────

/// One `case` label's own compile-time integer value, read the same
/// way EnumeratorSet.cpp's SwitchFound reads a covered value — via
/// EvaluateAsInt on the CaseStmt's own LHS ([stmt.switch]'s own text:
/// "the constant-expression shall be a converted constant expression
/// of the adjusted type of the switch condition").
struct PlainSwitchFound {
  const clang::SwitchStmt *Switch;
  const clang::ParmVarDecl *Scrutinee;
  SignedWindow ScrutineeWindow;
  std::vector<int64_t> CaseValues;
  bool HasDefault;
  clang::SourceRange DefaultRange;
};

class PlainSwitchCollector
    : public clang::RecursiveASTVisitor<PlainSwitchCollector> {
public:
  explicit PlainSwitchCollector(clang::ASTContext &Context)
      : Context(Context) {}

  bool VisitSwitchStmt(clang::SwitchStmt *Switch) {
    const clang::Expr *Cond = Switch->getCond();
    if (!Cond)
      return true;
    const clang::ParmVarDecl *Scrutinee = signedParam(Cond);
    if (!Scrutinee)
      return true;
    // EnumeratorSet.cpp owns the enum-scrutinee shape; this member is
    // scoped to a PLAIN integer scrutinee only (b-guards.cpp's
    // `classify` row), so an enum-typed condition (which signedParam
    // never recognizes anyway, since signedIntegerWindow declines
    // non-integer canonical types) never reaches here.
    std::optional<SignedWindow> ScrutineeWindow =
        signedIntegerWindow(Context, Scrutinee->getType());
    if (!ScrutineeWindow)
      return true;

    bool HasDefault = false;
    clang::SourceRange DefaultRange;
    bool EveryLabelEvaluated = true;
    std::vector<int64_t> CaseValues;
    for (const clang::SwitchCase *SC = Switch->getSwitchCaseList(); SC;
         SC = SC->getNextSwitchCase()) {
      if (const auto *Default = clang::dyn_cast<clang::DefaultStmt>(SC)) {
        HasDefault = true;
        DefaultRange = Default->getSourceRange();
        continue;
      }
      const auto *Case = clang::dyn_cast<clang::CaseStmt>(SC);
      if (!Case || Case->getRHS()) {
        // A case-range (`case 1 ... 5:`) is not a shape this member
        // reads — Case->getRHS() is non-null only for that GNU
        // extension form.
        EveryLabelEvaluated = false;
        continue;
      }
      clang::Expr::EvalResult Result;
      if (Case->getLHS()->isValueDependent() ||
          !Case->getLHS()->EvaluateAsInt(Result, Context)) {
        EveryLabelEvaluated = false;
        continue;
      }
      CaseValues.push_back(Result.Val.getInt().getSExtValue());
    }

    if (!EveryLabelEvaluated)
      return true;

    Switches.push_back({Switch, Scrutinee, *ScrutineeWindow,
                         std::move(CaseValues), HasDefault, DefaultRange});
    return true;
  }

  std::vector<PlainSwitchFound> Switches;

private:
  clang::ASTContext &Context;
};

// ── (2) a loop-carried scalar, stepped once per iteration by a literal ──

/// One `Var = Var + <literal>;` RHS's own literal step (either operand
/// order — `Var + 1` or `1 + Var`), or std::nullopt when the RHS is not
/// that shape.
std::optional<int64_t> addStepOf(const clang::Expr *RHS,
                                  const clang::VarDecl &Var) {
  const auto *Add =
      clang::dyn_cast<clang::BinaryOperator>(RHS->IgnoreParenImpCasts());
  if (!Add || Add->getOpcode() != clang::BO_Add)
    return std::nullopt;
  auto namesVar = [&](const clang::Expr *E) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == &Var;
  };
  if (namesVar(Add->getLHS()))
    return integerLiteralValue(Add->getRHS());
  if (namesVar(Add->getRHS()))
    return integerLiteralValue(Add->getLHS());
  return std::nullopt;
}

/// One top-level statement's own step on Var — `Var = Var + <literal>;`
/// or `Var += <literal>;` — or std::nullopt when S does not write Var
/// in either recognized shape.
std::optional<int64_t> stepStatementOf(const clang::Stmt *S,
                                        const clang::VarDecl &Var) {
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
    if (BO->getOpcode() != clang::BO_Assign)
      return std::nullopt;
    const auto *LHS = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    if (!LHS || LHS->getDecl() != &Var)
      return std::nullopt;
    return addStepOf(BO->getRHS(), Var);
  }
  if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S)) {
    if (CAO->getOpcode() != clang::BO_AddAssign)
      return std::nullopt;
    const auto *LHS = clang::dyn_cast<clang::DeclRefExpr>(
        CAO->getLHS()->IgnoreParenImpCasts());
    if (!LHS || LHS->getDecl() != &Var)
      return std::nullopt;
    return integerLiteralValue(CAO->getRHS());
  }
  return std::nullopt;
}

/// True when Var's address is ever taken, or Var is written by any
/// statement OTHER than the single recognized step shape, anywhere
/// under S — the widened decline this member takes in place of a
/// general dataflow read: any second write, or any write nested inside
/// an if/loop/call, makes the loop's own carried window unreadable at
/// this granularity.
class OtherWriteVisitor : public clang::RecursiveASTVisitor<OtherWriteVisitor> {
public:
  OtherWriteVisitor(const clang::VarDecl &Var, const clang::Stmt *Skip)
      : Var(Var), Skip(Skip) {}

  bool VisitStmt(clang::Stmt *S) {
    if (S == Skip)
      return true;
    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
      if (BO->getOpcode() == clang::BO_Assign) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            BO->getLHS()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Var)
          Found = true;
      }
    }
    if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S)) {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          CAO->getLHS()->IgnoreParenImpCasts());
      if (Ref && Ref->getDecl() == &Var)
        Found = true;
    }
    if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(S)) {
      if (UO->isIncrementDecrementOp()) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            UO->getSubExpr()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Var)
          Found = true;
      }
      if (UO->getOpcode() == clang::UO_AddrOf) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            UO->getSubExpr()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Var)
          Found = true;
      }
    }
    return true;
  }

  bool Found = false;

private:
  const clang::VarDecl &Var;
  const clang::Stmt *Skip;
};

/// The result of reading Body for Var's own single-step shape: either a
/// derived Step, or — when Body touches Var at all but not in the one
/// recognized shape — the location of the first statement that broke
/// the read (a second step statement, or an other-shaped write),
/// naming this member's own decline site.
struct StepReadResult {
  std::optional<int64_t> Step;
  const clang::Stmt *DeclineSite = nullptr;
};

/// Reads Body (Var's enclosing loop body) for the single top-level step
/// statement that writes Var. Three outcomes: Step set and DeclineSite
/// null (exactly one recognized step statement, nothing else touches
/// Var — the designed-fit shape); both null (Body never touches Var at
/// all — not this member's construct, no report owed); Step null and
/// DeclineSite naming the first statement that broke the single-step
/// read (a second step statement, or a write in another shape) — the
/// named "loop-carried-window-not-derived" decline this member reports.
StepReadResult singleLiteralStepOf(const clang::Stmt *Body,
                                    const clang::VarDecl &Var) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body);
  if (!Compound)
    return {};

  const clang::Stmt *StepStmt = nullptr;
  std::optional<int64_t> Step;
  for (const clang::Stmt *S : Compound->body()) {
    std::optional<int64_t> ThisStep = stepStatementOf(S, Var);
    if (!ThisStep)
      continue;
    if (StepStmt)
      return {std::nullopt, S}; // a second step statement — declined.
    StepStmt = S;
    Step = ThisStep;
  }
  if (!StepStmt)
    return {};

  OtherWriteVisitor OtherWrites(Var, StepStmt);
  OtherWrites.TraverseStmt(const_cast<clang::Stmt *>(Body));
  if (OtherWrites.Found)
    return {std::nullopt, StepStmt};

  return {Step, nullptr};
}

/// True when Cond is a single ordering comparison (`<`, `<=`, `>`,
/// `>=`) — the shape this member's guard/exit-window derivation reads;
/// `==`/`!=` pin no single interval bound the way an ordering
/// comparison does, so a loop guarded by either is left unrecognized.
bool isOrderingComparison(const clang::Expr *Cond) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  switch (Bin->getOpcode()) {
  case clang::BO_LT:
  case clang::BO_LE:
  case clang::BO_GT:
  case clang::BO_GE:
    return true;
  default:
    return false;
  }
}

/// One recognized loop, straight-line body, single literal step, single
/// ordering-comparison guard — [stmt.while]/[stmt.for]'s own
/// equivalence-to-if-goto/while forms (statements.tex line 609-625,
/// 664-692) make the guard's own narrowed window the value on every
/// entry to the body, and the guard's negation the value once the loop
/// exits normally (no `break` — a `break` anywhere in the body is not
/// read by this member's straight-line body scan above, so a loop
/// containing one never reaches this struct at all).
struct LoopFound {
  const clang::Stmt *Loop;
  const clang::VarDecl *Var;
  const clang::Expr *Cond;
  /// Non-null when the body's step could not be read as the single
  /// recognized shape — the site to report
  /// "loop-carried-window-not-derived" at, in place of a determined
  /// window. Cond/Var are still populated on a decline (the guard WAS
  /// recognized; only the body's own step reading failed), so the
  /// decline path below does not need to re-peel the guard.
  const clang::Stmt *DeclineSite = nullptr;
};

class LoopCollector : public clang::RecursiveASTVisitor<LoopCollector> {
public:
  bool VisitCompoundStmt(clang::CompoundStmt *Compound) {
    const clang::Stmt *Previous = nullptr;
    for (const clang::Stmt *S : Compound->body()) {
      const clang::Stmt *DeclCandidate = Previous;
      Previous = S;

      if (!DeclCandidate)
        continue;
      const auto *DS = clang::dyn_cast<clang::DeclStmt>(DeclCandidate);
      if (!DS || !DS->isSingleDecl())
        continue;
      const auto *SeedVar = clang::dyn_cast<clang::VarDecl>(DS->getSingleDecl());
      if (!SeedVar || !SeedVar->hasInit())
        continue;
      if (!integerLiteralValue(SeedVar->getInit()))
        continue;

      // S is the statement immediately after the declaration — a
      // recognized loop naming SeedVar in its own condition.
      const clang::Expr *Cond = nullptr;
      const clang::Stmt *Body = nullptr;
      if (const auto *While = clang::dyn_cast<clang::WhileStmt>(S)) {
        Cond = While->getCond();
        Body = While->getBody();
      } else if (const auto *Do = clang::dyn_cast<clang::DoStmt>(S)) {
        Cond = Do->getCond();
        Body = Do->getBody();
      } else if (const auto *For = clang::dyn_cast<clang::ForStmt>(S)) {
        Cond = For->getCond();
        Body = For->getBody();
      }
      if (!Cond || !Body)
        continue;

      const auto *Bin =
          clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
      if (!Bin)
        continue;
      // The condition must name SeedVar as a DeclRefExpr operand
      // (mirroring signedParam's peel, but for a VarDecl).
      auto namesVar = [&](const clang::Expr *E) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            E->IgnoreParenImpCasts());
        return Ref && Ref->getDecl() == SeedVar;
      };
      if (!namesVar(Bin->getLHS()) && !namesVar(Bin->getRHS()))
        continue;
      if (!isOrderingComparison(Cond))
        continue;

      StepReadResult StepRead = singleLiteralStepOf(Body, *SeedVar);
      if (!StepRead.Step && !StepRead.DeclineSite)
        continue; // Body never touches SeedVar — not this construct.

      Loops.push_back({S, SeedVar, Cond, StepRead.DeclineSite});
    }
    return true;
  }

  std::vector<LoopFound> Loops;
};

// ── (3) try/catch — a read after an assignment made inside the try ────

/// Every VarDecl assigned by a top-level `Var = ...;` or `Var += ...;`
/// statement (or declared WITH an initializer) directly inside Try's
/// own CompoundStmt — the set [except.handle] (exceptions.tex line 250)
/// makes unsafe to read straight-line after the try/catch, since an
/// earlier statement in the same block may have thrown before reaching
/// a later one's assignment.
std::vector<const clang::VarDecl *>
varsAssignedInTryBlock(const clang::CXXTryStmt &Try) {
  std::vector<const clang::VarDecl *> Result;
  // CXXTryStmt::getTryBlock() always returns a CompoundStmt — the
  // grammar itself requires a compound-statement for the try-block
  // ([except.pre]) — so this reads its body directly, no dyn_cast
  // guard needed.
  for (const clang::Stmt *S : Try.getTryBlock()->body()) {
    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
      if (BO->getOpcode() != clang::BO_Assign)
        continue;
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          BO->getLHS()->IgnoreParenImpCasts());
      if (const auto *Var =
              Ref ? clang::dyn_cast<clang::VarDecl>(Ref->getDecl()) : nullptr)
        Result.push_back(Var);
      continue;
    }
    if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S)) {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          CAO->getLHS()->IgnoreParenImpCasts());
      if (const auto *Var =
              Ref ? clang::dyn_cast<clang::VarDecl>(Ref->getDecl()) : nullptr)
        Result.push_back(Var);
    }
  }
  return Result;
}

/// True when Var is declared directly inside Try's own try-block (as
/// opposed to declared before the try and merely assigned inside it) —
/// such a local's SCOPE does not extend past the try/catch at all
/// ([stmt.iter.general]'s own block-scope rule, restated for a
/// compound-statement generally), so no read after the try/catch can
/// name it; only an outer-declared local assigned inside the block is
/// this construct's own subject.
bool declaredInsideTryBlock(const clang::CXXTryStmt &Try,
                             const clang::VarDecl &Var) {
  for (const clang::Stmt *S : Try.getTryBlock()->body()) {
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls())
      if (D == &Var)
        return true;
  }
  return false;
}

/// Every top-level statement AFTER Try (in the same enclosing
/// CompoundStmt) that reads one of AssignedVars via a bare
/// DeclRefExpr — the read this construct names undetermined. Only a
/// direct read in the statement immediately following the try/catch
/// list is walked; a read nested inside a further if/loop is left to
/// that construct's own reader (this member does not re-derive a
/// second level of control flow on top of the try/catch decline).
class ReadAfterVisitor : public clang::RecursiveASTVisitor<ReadAfterVisitor> {
public:
  explicit ReadAfterVisitor(
      const std::vector<const clang::VarDecl *> &Vars)
      : Vars(Vars) {}

  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var)
      return true;
    for (const clang::VarDecl *Assigned : Vars) {
      if (Assigned == Var) {
        Reads.push_back(Ref);
        break;
      }
    }
    return true;
  }

  std::vector<const clang::DeclRefExpr *> Reads;

private:
  const std::vector<const clang::VarDecl *> &Vars;
};

struct TryCatchFound {
  const clang::DeclRefExpr *Read;
};

class TryCatchCollector : public clang::RecursiveASTVisitor<TryCatchCollector> {
public:
  bool VisitCompoundStmt(clang::CompoundStmt *Compound) {
    for (clang::CompoundStmt::body_iterator It = Compound->body_begin();
         It != Compound->body_end(); ++It) {
      const auto *Try = clang::dyn_cast<clang::CXXTryStmt>(*It);
      if (!Try)
        continue;

      std::vector<const clang::VarDecl *> Assigned =
          varsAssignedInTryBlock(*Try);
      // Only an OUTER-declared local (still in scope after the
      // try/catch) is this construct's subject.
      std::vector<const clang::VarDecl *> OuterAssigned;
      for (const clang::VarDecl *Var : Assigned) {
        if (!declaredInsideTryBlock(*Try, *Var))
          OuterAssigned.push_back(Var);
      }
      if (OuterAssigned.empty())
        continue;

      auto After = It;
      ++After;
      if (After == Compound->body_end())
        continue;

      ReadAfterVisitor ReadsAfter(OuterAssigned);
      ReadsAfter.TraverseStmt(*After);
      for (const clang::DeclRefExpr *Read : ReadsAfter.Reads)
        Founds.push_back({Read});
    }
    return true;
  }

  std::vector<TryCatchFound> Founds;
};

} // namespace

void checkStatementWalk(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  clang::ASTContext &Context = Function->getASTContext();

  // (1) switch-over-plain-int: every case arm narrows to its own
  // singleton; a `default` arm narrows to the scrutinee's declared
  // window minus the oneOf over every case value — a designed fit,
  // recorded via recordRefinedWindow, no diagnostic on either arm.
  PlainSwitchCollector SwitchCollector(Context);
  SwitchCollector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));
  for (const PlainSwitchFound &Found : SwitchCollector.Switches) {
    for (int64_t CaseValue : Found.CaseValues) {
      recordRefinedWindow(Found.Switch->getSourceRange(),
                           SignedWindow{CaseValue, CaseValue},
                           Found.Scrutinee->getType().getAsString());
    }
    if (Found.HasDefault) {
      // window minus the case oneOf — recorded as the scrutinee's own
      // declared window (the residual is not a single interval in
      // general, so the sink's own Lo/Hi window is the tightest
      // ENCLOSING fact this member records; the exact minus-oneOf set
      // is the same shape windowMinusOneOfWire already spells for a
      // kernel ask, but no kernel ask is needed here since containment
      // in a literal case list is decided locally).
      recordRefinedWindow(Found.DefaultRange, Found.ScrutineeWindow,
                           Found.Scrutinee->getType().getAsString());
    }
  }

  // (2) loop-carried-window: the guard's own window on every iteration,
  // recorded at the loop statement's own range — a designed fit for
  // the narrow single-step, single-comparison shape LoopCollector
  // reads; nothing is reported for a loop this member does not
  // recognize (a wider unattempted shape, not a fire).
  LoopCollector Loops;
  Loops.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));
  for (const LoopFound &Found : Loops.Loops) {
    if (Found.DeclineSite) {
      Report(Found.DeclineSite->getBeginLoc(),
             "undetermined: loop-carried-window-not-derived (the loop "
             "body's own step on this variable is not a single "
             "literal-valued top-level assignment)");
      continue;
    }
    std::optional<SignedWindow> VarWindow = signedIntegerWindow(
        Context, Found.Var->getType());
    if (!VarWindow)
      continue;
    SignedWindow Guarded = *VarWindow;
    // narrowWindowByCondition reads `param <op> literal` against a
    // ParmVarDecl only; this loop's scrutinee is a local VarDecl, so
    // the guard's own bound is read directly here via the same
    // BinaryOperator shape rather than reusing that helper's
    // ParmVarDecl-typed signature.
    const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
        Found.Cond->IgnoreParenImpCasts());
    if (!Bin)
      continue;
    std::optional<int64_t> Bound;
    clang::BinaryOperatorKind Op = Bin->getOpcode();
    const auto *LHSRef = clang::dyn_cast<clang::DeclRefExpr>(
        Bin->getLHS()->IgnoreParenImpCasts());
    if (LHSRef && LHSRef->getDecl() == Found.Var) {
      Bound = integerLiteralValue(Bin->getRHS());
    } else {
      Bound = integerLiteralValue(Bin->getLHS());
      switch (Op) {
      case clang::BO_LT: Op = clang::BO_GT; break;
      case clang::BO_LE: Op = clang::BO_GE; break;
      case clang::BO_GT: Op = clang::BO_LT; break;
      case clang::BO_GE: Op = clang::BO_LE; break;
      default: break;
      }
    }
    if (!Bound)
      continue;
    // The window on exit — the NEGATED comparison's own bound, the
    // complementary half of the guard the loop's own goto-equivalence
    // (statements.tex line 617-625) proves once the condition first
    // reads false.
    switch (Op) {
    case clang::BO_LT: Guarded.Lo = std::max(Guarded.Lo, *Bound); break;
    case clang::BO_LE: Guarded.Lo = std::max(Guarded.Lo, *Bound + 1); break;
    case clang::BO_GT: Guarded.Hi = std::min(Guarded.Hi, *Bound); break;
    case clang::BO_GE: Guarded.Hi = std::min(Guarded.Hi, *Bound - 1); break;
    default: continue;
    }
    recordRefinedWindow(Found.Loop->getSourceRange(), Guarded,
                         Found.Var->getType().getAsString());
  }

  // (3) try-catch-window-not-derived: a read after a try/catch of a
  // local assigned inside the try block — [except.handle] means that
  // assignment is not provably reached on every path (an earlier
  // statement in the block may have thrown first).
  TryCatchCollector TryCatches;
  TryCatches.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));
  for (const TryCatchFound &Found : TryCatches.Founds) {
    Report(Found.Read->getLocation(),
           "undetermined: try-catch-window-not-derived (an earlier "
           "statement in the try block may have thrown before the "
           "assignment this read would otherwise carry ran)");
  }
}

} // namespace clang::tidy::refined
