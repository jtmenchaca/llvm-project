//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "GuardedDivide.h"
#include "KernelSeam.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// A fixed-width signed integer window, [-2^(Width-1), 2^(Width-1)-1],
/// as PLAN.md's "plain types seed" section states for every
/// fixed-width integer type: "int32_t seeds the 32-bit signed
/// window." Width comes from ASTContext::getIntWidth, not a hardcoded
/// 32 — the same shape serves int16_t divisors alongside int32_t,
/// bounded to widths an int64_t can hold exactly (up to 64 bits) so
/// the boundary values need no arbitrary-precision string building.
struct SignedWindow {
  int64_t Lo;
  int64_t Hi;
};

/// Recognizes T as a fixed-width SIGNED integer type and returns its
/// exact representable window. Declines (returns std::nullopt) for
/// unsigned types, bool, non-integer types, and any width an int64_t
/// cannot represent exactly (128-bit extensions) — this unit's first
/// determination is scoped to the signed-divisor shape the fixture
/// states (int32_t), the same narrowing PLAN.md's own "no invention"
/// discipline asks for.
std::optional<SignedWindow> signedIntegerWindow(clang::ASTContext &Context,
                                                 clang::QualType T) {
  T = T.getCanonicalType();
  if (!T->isIntegerType() || T->isBooleanType() || !T->isSignedIntegerType())
    return std::nullopt;

  unsigned Width = Context.getIntWidth(T);
  if (Width == 0 || Width > 64)
    return std::nullopt;

  int64_t Hi = Width == 64 ? INT64_MAX : (int64_t(1) << (Width - 1)) - 1;
  int64_t Lo = Width == 64 ? INT64_MIN : -(int64_t(1) << (Width - 1));
  return SignedWindow{Lo, Hi};
}

/// Peels casts/parens down to a DeclRefExpr naming a ParmVarDecl, or
/// nullptr — the same "read the parameter a set rides on" shape
/// PLAN.md's no-notation path assumes (a plain type IS the seed, no
/// notation needed), restricted here to the divisor position.
const clang::ParmVarDecl *divisorParam(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
}

/// True when Cond is `divisor == 0` or `0 == divisor` — the guard
/// shape d-ub-axis.cpp's guarded_divide row states: "if (divisor ==
/// 0) { return 0; }".
bool isEqualsZeroGuard(const clang::Expr *Cond, const clang::ParmVarDecl *Divisor) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_EQ)
    return false;

  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();

  auto isZeroLiteral = [](const clang::Expr *E) {
    if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E))
      return IL->getValue() == 0;
    return false;
  };

  if (divisorParam(LHS) == Divisor && isZeroLiteral(RHS))
    return true;
  if (divisorParam(RHS) == Divisor && isZeroLiteral(LHS))
    return true;
  return false;
}

/// The integer literal an expression names, or nothing.
std::optional<int64_t> integerLiteralValue(const clang::Expr *E) {
  const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E->IgnoreParenImpCasts());
  if (!IL)
    return std::nullopt;
  return IL->getValue().getSExtValue();
}

/// One comparison of the divisor against an integer literal, read as
/// the bound it puts on the divisor's window when the comparison is
/// TRUE. `divisor >= 1` lifts the low bound to 1, `divisor <= 100`
/// drops the high bound to 100, and the mirrored spellings (`1 <=
/// divisor`) say the same thing with the sides swapped. Returns false
/// when the comparison is not one this reads, leaving Window untouched.
bool applyComparisonBound(const clang::Expr *Cond,
                          const clang::ParmVarDecl *Divisor,
                          SignedWindow &Window) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;

  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();

  // Normalize to `divisor <op> literal` — the mirrored spelling states
  // the same bound with the comparison reversed.
  std::optional<int64_t> Bound;
  if (divisorParam(LHS) == Divisor) {
    Bound = integerLiteralValue(RHS);
  } else if (divisorParam(RHS) == Divisor) {
    Bound = integerLiteralValue(LHS);
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  if (!Bound)
    return false;

  switch (Op) {
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Bound + 1);
    return true;
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Bound);
    return true;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Bound - 1);
    return true;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Bound);
    return true;
  default:
    return false;
  }
}

/// The divisor window a THEN-branch condition proves, when every leaf
/// of that condition is a comparison against an integer literal joined
/// by `&&`. `divisor >= 1 && divisor <= 100` narrows the plain type
/// window to [1, 100], and a lone `divisor > 0` narrows it to [1, Hi] —
/// both windows the plain `windowWire` spelling already states, so the
/// same disjointness question the exact-equality guard asks is asked of
/// them. An `||`, a comparison against a non-literal, or any other
/// shape answers nothing rather than a partial narrowing.
bool narrowWindowByCondition(const clang::Expr *Cond,
                             const clang::ParmVarDecl *Divisor,
                             SignedWindow &Window) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    bool Left = narrowWindowByCondition(Bin->getLHS(), Divisor, Window);
    bool Right = narrowWindowByCondition(Bin->getRHS(), Divisor, Window);
    return Left || Right;
  }
  return applyComparisonBound(Cond, Divisor, Window);
}

/// True when Then unconditionally leaves the function — a `return`
/// as the sole statement, or the sole statement of a compound `{
/// return ...; }` — the early-return shape guarded_divide's guard
/// takes. Anything else (the branch falls through) does not
/// discharge the premise for the CONTINUATION the way an early return
/// does, so this stays narrow rather than approximating.
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return Compound->size() == 1 &&
           clang::isa<clang::ReturnStmt>(*Compound->body_begin());
  }
  return false;
}

/// Walks the statements preceding Division inside Body's own top-level
/// compound statement (the function body itself — the fixture's
/// guard sits directly in the function, not nested in an unrelated
/// block) for an `if (divisor == 0) { return ...; }` guard that
/// dominates Division. Mirrors the fixture's own shape rather than a
/// general dominance computation: the first statement-list walk the
/// other adapters' condition-tree folds start from.
bool hasDominatingZeroGuard(const clang::CompoundStmt *Body,
                             const clang::Expr *Division,
                             const clang::ParmVarDecl *Divisor) {
  for (const clang::Stmt *S : Body->body()) {
    if (S == Division || S->getSourceRange().fullyContains(Division->getSourceRange())) {
      // Reached the division's own statement (or the statement
      // containing it) without finding a guard before it.
      return false;
    }
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse())
      continue;
    if (isEqualsZeroGuard(If->getCond(), Divisor) && thenAlwaysReturns(If->getThen()))
      return true;
  }
  return false;
}

/// The wire literal for the window Lo..Hi, integer, as an
/// atLeast/atMost/integer conjunction — encodeEnclosure's own shape
/// in boundary/encode_sets.lean, spelled directly since this check
/// module has no Lean-side encoder to call into. Numbers wire as
/// {"num": N, "exp": 0} — an exact integer at exponent 0, the same
/// {num,exp} pair encodeNumber's .fin case writes.
std::string windowWire(int64_t Lo, int64_t Hi) {
  std::string Wire;
  Wire += R"({"forms":[)";
  Wire += R"({"form":"atLeast","a":{"num":)" + std::to_string(Lo) + R"(,"exp":0}},)";
  Wire += R"({"form":"atMost","a":{"num":)" + std::to_string(Hi) + R"(,"exp":0}},)";
  Wire += R"({"form":"integer"}]})";
  return Wire;
}

/// The wire literal for the single-element set {0} — the forbidden
/// divisor value the division axis excludes, as a `oneOf` singleton
/// (encodeForm's `.OneOf w` ⇒ `{"form":"oneOf","w":[...]}` spelling,
/// boundary/encode_sets.lean).
const char *const ZeroSetWire = R"({"forms":[{"form":"oneOf","w":[{"num":0,"exp":0}]}]})";

/// The wire literal for Lo..Hi MINUS {0} — the guard-narrowed divisor
/// window the fall-through past `if (divisor == 0) { return ...; }`
/// carries, as a `difference` form wrapping the plain window and the
/// same `oneOf` singleton at 0 (encodeForm's `.Difference A B` ⇒
/// `{"form":"difference","A":...,"B":...}` spelling,
/// boundary/encode_sets.lean).
std::string windowMinusZeroWire(int64_t Lo, int64_t Hi) {
  std::string Wire;
  Wire += R"({"forms":[{"form":"difference","A":)";
  Wire += windowWire(Lo, Hi);
  Wire += R"(,"B":)";
  Wire += ZeroSetWire;
  Wire += "}]}";
  return Wire;
}

/// One RecursiveASTVisitor collecting every BinaryOperator(BO_Div)
/// whose RHS names a signed-integer-typed ParmVarDecl, alongside the
/// enclosing function's top-level CompoundStmt so the guard search
/// has a statement list to walk.
class DivisionCollector : public clang::RecursiveASTVisitor<DivisionCollector> {
public:
  struct Found {
    const clang::BinaryOperator *Division;
    const clang::ParmVarDecl *Divisor;
    SignedWindow Window;
    /// The conditions of every `if` whose THEN-branch encloses this
    /// division — each one holds wherever the division runs, so each
    /// may narrow the divisor's window.
    std::vector<const clang::Expr *> EnclosingConditions;
  };

  explicit DivisionCollector(clang::ASTContext &Context) : Context(Context) {}

  /// Tracks the then-branch conditions on the way down so a division
  /// found below knows which guards hold where it runs. The else-branch
  /// is walked without the condition: the condition is FALSE there, and
  /// this reads only the true-side narrowing.
  bool TraverseIfStmt(clang::IfStmt *If) {
    if (If->getCond() && If->getThen()) {
      ActiveConditions.push_back(If->getCond());
      bool Continue = TraverseStmt(If->getThen());
      ActiveConditions.pop_back();
      if (!Continue)
        return false;
    }
    if (If->getElse())
      return TraverseStmt(If->getElse());
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Div)
      return true;
    const clang::ParmVarDecl *Divisor = divisorParam(BO->getRHS());
    if (!Divisor)
      return true;
    std::optional<SignedWindow> Window =
        signedIntegerWindow(Context, Divisor->getType());
    if (!Window)
      return true;
    Divisions.push_back({BO, Divisor, *Window, ActiveConditions});
    return true;
  }

  std::vector<Found> Divisions;

private:
  clang::ASTContext &Context;
  std::vector<const clang::Expr *> ActiveConditions;
};

} // namespace

void checkGuardedDivides(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  DivisionCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const DivisionCollector::Found &Found : Collector.Divisions) {
    clang::SourceLocation Loc = Found.Division->getBeginLoc();
    // A guard the division sits INSIDE narrows the divisor's window by
    // its own comparisons — `if (divisor >= 1 && divisor <= 100)` puts
    // the division on [1, 100]. That narrowed window is a plain window,
    // asked of the kernel exactly as the difference-form window below
    // is: the walk states the bounds the guard proves and lets the
    // disjointness decider say whether 0 survives.
    SignedWindow Narrowed = Found.Window;
    bool NarrowedByEnclosure = false;
    for (const clang::Expr *Cond : Found.EnclosingConditions) {
      if (narrowWindowByCondition(Cond, Found.Divisor, Narrowed))
        NarrowedByEnclosure = true;
    }
    bool Guarded =
        hasDominatingZeroGuard(Body, Found.Division, Found.Divisor);
    if (!Guarded && !NarrowedByEnclosure) {
      Report(Loc, "undetermined: division-by-a-window-admitting-zero (no "
                  "dominating guard excludes 0 from the divisor's window)");
      continue;
    }

    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "division axis's definedness premise could not be asked)");
      continue;
    }

    // The guard's own shape (`if (divisor == 0) { return ...; }`)
    // fixes what the fall-through's divisor window is: the plain
    // type window with the single equality it tested excluded — the
    // `difference` wire windowMinusZeroWire spells. The kernel ask
    // that actually determines something is whether THAT narrowed
    // window still admits 0 — kernel_scalar_disjoint against {0},
    // the direct wire-level statement of "does the divisor's window
    // admit the forbidden value" (findings/resource-and-layout-domains.md
    // §2). The walk does not assume the difference construction
    // discharges the premise by construction; the kernel's own
    // disjointness decider is asked to confirm it, so a refusal or an
    // unanswered seam still surfaces as undetermined.
    // An enclosing comparison guard states plain bounds, so its window
    // wires as the plain window. An early-return equality guard removes
    // one value from the whole type window, which is the difference
    // form. A body carrying both narrows by the bounds and then removes
    // the tested value.
    std::string NarrowedWire =
        NarrowedByEnclosure
            ? (Guarded ? windowMinusZeroWire(Narrowed.Lo, Narrowed.Hi)
                       : windowWire(Narrowed.Lo, Narrowed.Hi))
            : windowMinusZeroWire(Found.Window.Lo, Found.Window.Hi);
    std::optional<std::string> Answer =
        Seam->Ask2("kernel_scalar_disjoint", NarrowedWire, ZeroSetWire);
    if (!Answer) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "disjointness question returned nothing)");
      continue;
    }
    // A refusal (an {"error": ...} object) or a returned false both
    // mean the premise was not proven discharged — undetermined,
    // naming the same blocking construct as the no-guard case, since
    // from the walk's point of view the definedness premise is still
    // open either way.
    if (Answer->find(R"("disjoint":true)") == std::string::npos) {
      Report(Loc, "undetermined: division-by-a-window-admitting-zero (the "
                  "kernel did not confirm the guarded window excludes 0)");
    }
    // disjoint:true — the guard is confirmed to discharge the
    // division axis's definedness premise. Determined defined: stay
    // silent, mirroring checkBandPremises' silent-on-satisfied-premise
    // shape.
  }
}

} // namespace clang::tidy::refined
