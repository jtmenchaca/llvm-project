#include "ForeignEdge/Internal.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include <cstdint>
#include <cstring>
#include <limits>
#include <optional>
#include <string>

namespace clang::tidy::refined {

/* ── cross.2/cross.4: kernel-subset fit checks ───────────────────────── */

bool kernelConfirmsSubset(KernelSeam &Seam, const std::string &InnerWire,
                           const std::string &OuterWire) {
  std::optional<std::string> Answer =
      Seam.Ask2("kernel_scalar_subset", InnerWire, OuterWire);
  return Answer && Answer->find(R"("subset":true)") != std::string::npos;
}

Dyadic dyadicOfDouble(double V) {
  if (V == 0.0)
    return Dyadic{0, 0};
  uint64_t Bits = 0;
  static_assert(sizeof(Bits) == sizeof(V), "double is not 8 bytes");
  std::memcpy(&Bits, &V, sizeof(Bits));
  bool Negative = (Bits >> 63) != 0;
  uint64_t Biased = (Bits >> 52) & 0x7ffULL;
  int64_t Num = static_cast<int64_t>(Bits & 0xfffffffffffffULL);
  int64_t Exp;
  if (Biased == 0) {
    Exp = -1074;
  } else {
    Num += static_cast<int64_t>(1) << 52;
    Exp = static_cast<int64_t>(Biased) - 1075;
  }
  while (Num % 2 == 0 && Num != 0) {
    Num /= 2;
    Exp += 1;
  }
  if (Negative)
    Num = -Num;
  return Dyadic{Num, Exp};
}

std::string floatWindowWire(double Lo, double Hi) {
  Dyadic L = dyadicOfDouble(Lo);
  Dyadic H = dyadicOfDouble(Hi);
  std::string Wire;
  Wire += R"({"forms":[)";
  Wire += R"({"form":"atLeast","a":{"num":)" + std::to_string(L.Num) +
          R"(,"exp":)" + std::to_string(L.Exp) + "}},";
  Wire += R"({"form":"atMost","a":{"num":)" + std::to_string(H.Num) +
          R"(,"exp":)" + std::to_string(H.Exp) + "}}]}";
  return Wire;
}

/* ── cross.4: the guard-ceiling reader ───────────────────────────────── */

namespace {

/// True when Then unconditionally leaves the function — the same
/// early-return shape GuardedDivide.cpp's own thenAlwaysReturns reads,
/// restated here (this unit has no dependency on that file's anonymous
/// namespace) since cross.4's own guard-ceiling reader needs the
/// identical "the branch always exits" premise: a guard whose THEN
/// branch does NOT always return leaves the post-guard continuation
/// window ambiguous (the guard's condition being false is not the only
/// way to reach the statement after it), so this reader declines
/// rather than guess.
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then))
    return Compound->size() >= 1 &&
           clang::isa<clang::ReturnStmt>(*std::prev(Compound->body_end()));
  return false;
}

/// One `Var < L` / `Var > H` (or the mirrored spelling) leaf of a
/// ceiling-testing condition — the float-sort restatement of
/// applyFloatComparisonBound, narrowed to exactly the two opcodes
/// `level < 0.0 || level > 0.5` uses: `<` on the low side names the
/// value ESCAPING at L (so the admissible floor is L itself, `>=`
/// admissible), `>` on the high side names the value escaping above H
/// (so the admissible ceiling is H itself, `<=` admissible) — read
/// directly off the ESCAPE test rather than the admission test, since
/// that is the polarity `if (escapes) { return; }` actually states.
bool applyEscapeBound(const clang::Expr *Leaf, const clang::VarDecl *Var,
                       FloatWindow &Ceiling) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Leaf->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Bin->getLHS()->IgnoreParenImpCasts());
  const auto *Lit = clang::dyn_cast<clang::FloatingLiteral>(
      Bin->getRHS()->IgnoreParenImpCasts());
  if (!Ref || Ref->getDecl() != Var || !Lit)
    return false;
  double Bound = Lit->getValueAsApproximateDouble();
  if (Bin->getOpcode() == clang::BO_LT) {
    Ceiling.Lo = Bound;
    return true;
  }
  if (Bin->getOpcode() == clang::BO_GT) {
    Ceiling.Hi = Bound;
    return true;
  }
  return false;
}

/// True when S could reassign Var — a plain `Var = ...;`, a compound
/// assignment (`Var += ...`), or an increment/decrement on Var, read
/// the same peel-to-DeclRefExpr shape WindowNarrowing.cpp's own
/// foldBranchAssignments applies. Used to stop guardCeilingAfterScan's
/// forward walk at the first statement that could invalidate "the
/// guard's fall-through describes the SCANNED value's own window" —
/// an intervening plain call (pclose(proc), which touches Proc, never
/// Var) is safe to walk past; a statement that could reassign Var is
/// not.
bool mayAssignVar(const clang::Stmt *S, const clang::VarDecl *Var) {
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
    if (!BO->isAssignmentOp())
      return false;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == Var;
  }
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(S)) {
    if (!UO->isIncrementDecrementOp())
      return false;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        UO->getSubExpr()->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == Var;
  }
  return false;
}

} // namespace

/// Finds an early-return ceiling guard on ScannedVar — `if (level <
/// 0.0 || level > 0.5) { return failure; }` — among the statements
/// FOLLOWING ScanCall's own statement in Body's top-level statement
/// list, skipping any statement that cannot touch ScannedVar (a call
/// like `pclose(proc);`, which reads Proc and never Var — the fixture's
/// own too_narrow_call_fires row has exactly one such statement between
/// the scan and its own ceiling guard) rather than requiring strict
/// adjacency. Answers the admissible window the FALL-THROUGH (the
/// guard's condition being false) proves: [Lo, Hi] from the two
/// `||`-joined escape-bound leaves, when both are read and the THEN
/// branch always returns. Declines (std::nullopt) as soon as the walk
/// reaches a statement that MAY reassign ScannedVar before any guard is
/// found (mayAssignVar) — an intervening reassignment would make "the
/// guard describes the scanned value's own window" false, so the walk
/// stops rather than reading a stale guard past it — or when the list
/// ends with no qualifying guard found at all, or the first `if`
/// reached is not the two-leaf `||` escape-bound shape with an
/// always-returning THEN — the fixture's own too_narrow_call_fires row
/// is exactly the qualifying shape; fitting_call_determined carries no
/// such guard at all (Ceiling absent, cross.4 not asked, the crossed
/// fact's own window alone is recorded by cross.3).
std::optional<FloatWindow>
guardCeilingAfterScan(const clang::CompoundStmt *Body,
                       const clang::CallExpr *ScanCall,
                       const clang::VarDecl *ScannedVar) {
  const std::vector<clang::Stmt *> Stmts(Body->body_begin(), Body->body_end());
  bool PastScan = false;
  for (clang::Stmt *S : Stmts) {
    if (!PastScan) {
      if (S->getSourceRange().fullyContains(ScanCall->getSourceRange()) ||
          S == ScanCall)
        PastScan = true;
      continue;
    }
    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      if (If->getElse() || !If->getThen())
        return std::nullopt;
      const auto *Cond = clang::dyn_cast<clang::BinaryOperator>(
          If->getCond()->IgnoreParenImpCasts());
      if (!Cond || Cond->getOpcode() != clang::BO_LOr)
        return std::nullopt;
      FloatWindow Ceiling{-std::numeric_limits<double>::infinity(),
                           std::numeric_limits<double>::infinity()};
      bool LeftOk = applyEscapeBound(Cond->getLHS(), ScannedVar, Ceiling);
      bool RightOk = applyEscapeBound(Cond->getRHS(), ScannedVar, Ceiling);
      if (!LeftOk || !RightOk)
        return std::nullopt;
      if (!thenAlwaysReturns(If->getThen()))
        return std::nullopt;
      return Ceiling;
    }
    if (mayAssignVar(S, ScannedVar))
      return std::nullopt;
    // any other statement (pclose(proc);, an unrelated declaration,
    // ...) cannot touch ScannedVar in a way this reader must react to
    // — walk past it and keep looking for the guard.
  }
  return std::nullopt;
}

} // namespace clang::tidy::refined
