//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "EnumeratorSet.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/APSInt.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// The wire literal for the single-element tuple [Value] — decodeTuple
/// (boundary/decode_sets.lean) reads a tuple as a JSON array of
/// {"num","exp"} numbers; a one-scalar cast value is a one-element
/// array. Mirrors the {"num": N, "exp": 0} pair WindowNarrowing.h's
/// windowWire/oneOfWire already spell for an exact integer at
/// exponent 0.
std::string tupleWireOf(int64_t Value) {
  return "[{\"num\":" + std::to_string(Value) + ",\"exp\":0}]";
}

/// The wire literal for the oneOf over an enum's own declared
/// enumerator values — the same oneOf shape WindowNarrowing.h's
/// oneOfWire(vector) spells for a switch's case-label set, built here
/// directly (this file has no dependency on WindowNarrowing.h; the
/// wire shape is small enough to keep local rather than pull in a
/// header this unit does not otherwise need).
std::string enumeratorOneOfWire(const std::vector<int64_t> &Values) {
  std::string Wire = R"({"form":"oneOf","w":[)";
  for (size_t I = 0; I < Values.size(); ++I) {
    if (I != 0)
      Wire += ",";
    Wire += "{\"num\":" + std::to_string(Values[I]) + ",\"exp\":0}";
  }
  Wire += "]}";
  return Wire;
}

/// One declared enumerator: its own name and its assigned value
/// (enum.4's sequential-or-explicit rule, already resolved by clang
/// into EnumConstantDecl::getInitVal() regardless of which form
/// produced it).
struct Enumerator {
  std::string Name;
  int64_t Value;
};

/// Every enumerator EnumDecl declares, read via EnumDecl::enumerators()
/// (enum.1's closed list) with each value taken from getInitVal() —
/// this reads both explicit (`= constant-expression`) and implicit
/// (zero, or previous-plus-one) assignments alike, since clang has
/// already resolved every enumerator to a concrete APSInt by the time
/// the AST is built (enum.4's own rule, not re-derived here).
std::vector<Enumerator> declaredEnumerators(const clang::EnumDecl &Enum) {
  std::vector<Enumerator> Result;
  for (const clang::EnumConstantDecl *EC : Enum.enumerators())
    Result.push_back({EC->getNameAsString(), EC->getInitVal().getExtValue()});
  return Result;
}

/// (a) Every ExplicitCastExpr (CStyleCastExpr or CXXStaticCastExpr;
/// ExplicitCastExpr is their shared base) whose own result type is an
/// EnumType and whose operand is a compile-time constant integer —
/// static_cast<Level>(999)'s shape. A non-constant operand, or a
/// target type that is not an EnumType, is left uncollected.
struct CastFound {
  const clang::ExplicitCastExpr *Cast;
  const clang::EnumDecl *Enum;
  int64_t Value;
};

/// (b) Every SwitchStmt over a bare (cast/paren-peeled) enum-typed
/// expression with NO `default` arm — the exhaustiveness-decidable
/// shape. Case labels that fail to evaluate as constants drop the
/// whole switch from collection, the same decline SwitchEnumWindow.cpp's
/// SwitchCollector takes for its own (differently-shaped) row: the
/// label recognition needed to build the covered set is incomplete, so
/// this unit declines rather than approximating coverage.
struct SwitchFound {
  const clang::SwitchStmt *Switch;
  const clang::EnumDecl *Enum;
  std::vector<int64_t> CoveredValues;
};

class EnumeratorCollector
    : public clang::RecursiveASTVisitor<EnumeratorCollector> {
public:
  explicit EnumeratorCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitExplicitCastExpr(clang::ExplicitCastExpr *Cast) {
    const auto *EnumTy = Cast->getType()->getAs<clang::EnumType>();
    if (!EnumTy)
      return true;

    clang::Expr::EvalResult Result;
    if (Cast->getSubExpr()->isValueDependent() ||
        !Cast->getSubExpr()->EvaluateAsInt(Result, Context))
      return true;

    Casts.push_back(
        {Cast, EnumTy->getDecl(), Result.Val.getInt().getSExtValue()});
    return true;
  }

  bool VisitSwitchStmt(clang::SwitchStmt *Switch) {
    const clang::Expr *Cond = Switch->getCond();
    if (!Cond)
      return true;
    Cond = Cond->IgnoreParenImpCasts();

    const auto *EnumTy = Cond->getType()->getAs<clang::EnumType>();
    if (!EnumTy)
      return true;

    bool HasDefault = false;
    bool EveryLabelEvaluated = true;
    std::vector<int64_t> CoveredValues;
    for (const clang::SwitchCase *SC = Switch->getSwitchCaseList(); SC;
         SC = SC->getNextSwitchCase()) {
      if (clang::isa<clang::DefaultStmt>(SC)) {
        HasDefault = true;
        continue;
      }
      const auto *Case = clang::dyn_cast<clang::CaseStmt>(SC);
      if (!Case) {
        EveryLabelEvaluated = false;
        continue;
      }
      clang::Expr::EvalResult Result;
      if (Case->getLHS()->isValueDependent() ||
          !Case->getLHS()->EvaluateAsInt(Result, Context)) {
        EveryLabelEvaluated = false;
        continue;
      }
      CoveredValues.push_back(Result.Val.getInt().getSExtValue());
    }

    // A `default` arm means every value not otherwise named is already
    // consumed — there is no missing-enumerator-arm question to ask.
    // SwitchEnumWindow.cpp owns that shape's own default-arm residual-
    // window question instead.
    if (HasDefault || !EveryLabelEvaluated)
      return true;

    Switches.push_back({Switch, EnumTy->getDecl(), std::move(CoveredValues)});
    return true;
  }

  std::vector<CastFound> Casts;
  std::vector<SwitchFound> Switches;

private:
  clang::ASTContext &Context;
};

/// (c) case-arm-enumerator-singleton — the fully-known-construction shape
/// clangd's hover reads (Hover.cpp's spliceRefinedWindow): inside a
/// covered `case` arm of an enum-scrutinee switch, the scrutinee IS that
/// arm's own enumerator, a determined SignedWindow{value, value} owed
/// regardless of whether anything hovers it. Mirrors
/// StatementWalk.cpp's PlainSwitchCollector shape (each case value is
/// its own singleton) but keyed on the enum scrutinee this file already
/// reads, and recorded per DeclRefExpr of the scrutinee INSIDE the arm's
/// own body rather than once at the switch's range — a decl/expression
/// hover looks up RefinedWindows.h's sink by the exact hovered
/// SourceRange (Hover.cpp's findRefinedWindow), so the fact must live at
/// every read site the arm's body names, not only at the switch itself.
struct CaseArmFound {
  const clang::CaseStmt *Case;
  const clang::ValueDecl *Scrutinee;
  int64_t Value;
  std::string EnumTypeName;
  std::vector<const clang::Stmt *> ArmBody;
};

/// True when S is an unconditional exit (`break`, `return`, `continue`)
/// at the TOP LEVEL of an arm's own statement list — the only shape this
/// member trusts to mean "control never falls through into the next
/// case arm's own body." Anything else (an arm whose last top-level
/// statement is not one of these three) is read as a possible
/// fallthrough and the whole arm is declined rather than guessed: the
/// scrutinee's singleton claim is only sound for code that provably
/// never runs under a DIFFERENT case's value.
bool isUnconditionalExit(const clang::Stmt *S) {
  return clang::isa<clang::BreakStmt>(S) || clang::isa<clang::ReturnStmt>(S) ||
         clang::isa<clang::ContinueStmt>(S);
}

/// Every DeclRefExpr inside Body that names Scrutinee — the read sites a
/// case arm's own singleton window is recorded at, one entry per
/// occurrence (a variable hovered twice in the same arm gets the same
/// fact at both of its own ranges).
class ScrutineeReadVisitor
    : public clang::RecursiveASTVisitor<ScrutineeReadVisitor> {
public:
  explicit ScrutineeReadVisitor(const clang::ValueDecl &Scrutinee)
      : Scrutinee(Scrutinee) {}

  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == &Scrutinee)
      Reads.push_back(Ref);
    return true;
  }

  std::vector<const clang::DeclRefExpr *> Reads;

private:
  const clang::ValueDecl &Scrutinee;
};

/// Collects every covered case arm of every enum-scrutinee switch whose
/// own body is a straight-line, unconditionally-exiting statement list
/// (isUnconditionalExit's own gate) — the narrow shape a singleton claim
/// is sound over. A switch condition read via a bare (cast/paren-peeled)
/// DeclRefExpr naming a ParmVarDecl or local VarDecl is the same
/// "peel to the named variable" read WindowNarrowing.h's signedParam
/// takes for the integer axis, generalized here to any ValueDecl since
/// an enum scrutinee is never a signed-integer type signedParam itself
/// would recognize.
class CaseArmCollector : public clang::RecursiveASTVisitor<CaseArmCollector> {
public:
  explicit CaseArmCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitSwitchStmt(clang::SwitchStmt *Switch) {
    const clang::Expr *Cond = Switch->getCond();
    if (!Cond)
      return true;
    Cond = Cond->IgnoreParenImpCasts();
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Cond);
    if (!Ref)
      return true;
    const auto *Scrutinee = clang::dyn_cast<clang::ValueDecl>(Ref->getDecl());
    if (!Scrutinee)
      return true;
    const auto *EnumTy = Ref->getType()->getAs<clang::EnumType>();
    if (!EnumTy)
      return true;
    const clang::EnumDecl *Enum = EnumTy->getDecl();
    std::string EnumTypeName = Ref->getType().getAsString();

    const auto *Body = clang::dyn_cast_or_null<clang::CompoundStmt>(
        Switch->getBody());
    if (!Body)
      return true;

    // One pass over the switch body's own top-level statement list,
    // bucketing every non-label statement into the arm named by the
    // most recently seen SwitchCase — the same "track Previous" linear
    // walk LoopCollector::VisitCompoundStmt already takes over a
    // CompoundStmt's own body(), generalized here to bucket a run of
    // statements rather than read a single successor.
    const clang::CaseStmt *ActiveCase = nullptr;
    bool ActiveCaseIsSingleLabel = false;
    std::vector<const clang::Stmt *> ArmBody;
    auto flush = [&]() {
      if (ActiveCase && ActiveCaseIsSingleLabel && !ArmBody.empty() &&
          isUnconditionalExit(ArmBody.back())) {
        clang::Expr::EvalResult Result;
        if (!ActiveCase->getLHS()->isValueDependent() &&
            ActiveCase->getLHS()->EvaluateAsInt(Result, Context)) {
          int64_t Value = Result.Val.getInt().getSExtValue();
          // the label must name a DECLARED enumerator, not merely any
          // compile-time constant an enum switch's case is free to use
          // (case.2's own closed-list premise: only a value the EnumDecl
          // itself lists earns the enumerator NAME rendering Hover.cpp
          // reads this record for).
          bool IsDeclaredEnumerator = false;
          for (const Enumerator &E : declaredEnumerators(*Enum)) {
            if (E.Value == Value) {
              IsDeclaredEnumerator = true;
              break;
            }
          }
          if (IsDeclaredEnumerator) {
            Arms.push_back(
                {ActiveCase, Scrutinee, Value, EnumTypeName, ArmBody});
          }
        }
      }
      ArmBody.clear();
    };
    for (const clang::Stmt *S : Body->body()) {
      if (const auto *Default = clang::dyn_cast<clang::DefaultStmt>(S)) {
        flush();
        ActiveCase = nullptr; // a default arm names no single enumerator
        (void)Default;
        continue;
      }
      if (const auto *Case = clang::dyn_cast<clang::CaseStmt>(S)) {
        if (Case->getRHS()) {
          // a GNU case range (`case A ... B:`) names no single value
          flush();
          ActiveCase = nullptr;
          ActiveCaseIsSingleLabel = false;
          continue;
        }
        if (ActiveCase && ArmBody.empty()) {
          // `case A: case B:` — chained labels sharing one body: the
          // scrutinee could be EITHER value inside it, so the arm is
          // not a singleton and is declined.
          ActiveCaseIsSingleLabel = false;
          continue;
        }
        flush();
        ActiveCase = Case;
        ActiveCaseIsSingleLabel = true;
        continue;
      }
      ArmBody.push_back(S);
    }
    flush();
    return true;
  }

  std::vector<CaseArmFound> Arms;

private:
  clang::ASTContext &Context;
};

} // namespace

void checkEnumeratorSets(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  EnumeratorCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  // (c) case-arm-enumerator-singleton: a fully-known construction, owed
  // its own recording regardless of whether anything hovers it (no
  // diagnostic — the same no-diagnostic-on-success shape every other
  // recordRefinedWindow site in this module family takes). Run BEFORE
  // (a)/(b) below only because it shares nothing with them; order is
  // otherwise immaterial since all three read the same, already-built
  // FunctionDecl AST.
  CaseArmCollector ArmCollector(Function->getASTContext());
  ArmCollector.TraverseStmt(Function->getBody());
  for (const CaseArmFound &Found : ArmCollector.Arms) {
    ScrutineeReadVisitor Reads(*Found.Scrutinee);
    for (const clang::Stmt *S : Found.ArmBody)
      Reads.TraverseStmt(const_cast<clang::Stmt *>(S));
    for (const clang::DeclRefExpr *Read : Reads.Reads) {
      recordRefinedWindow(Read->getSourceRange(),
                          SignedWindow{Found.Value, Found.Value},
                          Found.EnumTypeName);
    }
  }

  // (a) enum-cast-value-out-of-range: kernel_member asks whether the
  // cast's constant sits in the enumerator oneOf. A confirmed non-member
  // is a decided defect (see the Report call below); only a missing or
  // unresponsive seam stays "undetermined:".
  for (const CastFound &Found : Collector.Casts) {
    std::vector<Enumerator> Enumerators = declaredEnumerators(*Found.Enum);
    // An enumeration declaring NO enumerators (std::byte, [cstddef.syn]:
    // `enum class byte : unsigned char {}`) admits every value of its
    // underlying type ([dcl.enum]: the values of the enumeration are the
    // values representable in the underlying type when fixed) — there is
    // no enumerator set to fall outside of. Measured on std::byte{0x01}.
    if (Enumerators.empty())
      continue;
    std::vector<int64_t> Values;
    for (const Enumerator &E : Enumerators)
      Values.push_back(E.Value);

    clang::SourceLocation Loc = Found.Cast->getBeginLoc();

    if (!Seam || !Seam->IsLive()) {
      Report(Loc,
             "undetermined: enum-cast-outside-enumerator-range (the kernel "
             "seam did not answer — membership in the enumerator oneOf "
             "could not be confirmed)");
      continue;
    }

    std::optional<std::string> Answer = Seam->Ask2(
        "kernel_member", enumeratorOneOfWire(Values), tupleWireOf(Found.Value));
    if (!Answer) {
      Report(Loc,
             "undetermined: enum-cast-outside-enumerator-range (the kernel "
             "seam did not answer — the membership question returned "
             "nothing)");
      continue;
    }

    if (Answer->find(R"("member":true)") != std::string::npos)
      continue; // The constant matches a declared enumerator — silent.

    // A kernel-CONFIRMED non-member is a decided defect, not an open
    // question — both the cast's own operand (already proven a
    // compile-time constant by EvaluateAsInt above) and the enum's own
    // enumerator set (a closed, compile-time-known list) are known; the
    // kernel's "member":false answer settles containment exactly the
    // way DeclaredJudgment.cpp's own declared-refinement-value-out-of-
    // range settles a literal outside a declared numeric window. Only
    // the two branches above this one (no live seam; seam asked and
    // returned nothing) are genuinely undetermined premises — this
    // branch is a resolved answer and must not carry the "undetermined:"
    // prefix (sweep.ts's countTidyOutput classifies purely on that
    // prefix; carrying it here made a decided fact permanently
    // unmarkable, since an undetermined can never be designated).
    Report(Loc,
           "enum-cast-value-out-of-range: " + std::to_string(Found.Value) +
               " is not a member of " + Found.Enum->getNameAsString() +
               "'s declared enumerator set");
  }

  // (b) missing-enumerator-arm: fully decidable from the EnumDecl's own
  // enumerator list against the switch's own covered-value set, no
  // kernel ask needed.
  for (const SwitchFound &Found : Collector.Switches) {
    std::vector<Enumerator> Enumerators = declaredEnumerators(*Found.Enum);
    clang::SourceLocation Loc = Found.Switch->getBeginLoc();
    std::string EnumName = Found.Enum->getNameAsString();

    for (const Enumerator &E : Enumerators) {
      bool Covered = false;
      for (int64_t CoveredValue : Found.CoveredValues) {
        if (CoveredValue == E.Value) {
          Covered = true;
          break;
        }
      }
      if (Covered)
        continue;

      Report(Loc, "missing-enumerator-arm: " + EnumName + "::" + E.Name +
                      " reaches the end of the switch with no case "
                      "consuming it");
    }
  }
}

} // namespace clang::tidy::refined
