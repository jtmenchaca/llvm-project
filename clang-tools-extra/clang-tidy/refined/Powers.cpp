//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Powers.h"
#include "DeclNames.h"
#include "FloatPremise.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/Support/Casting.h"
#include <cmath>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when Callee names `pow`, `powf`, or `powl` — the three
/// `<cmath>` overloads the numerics.tex synopsis declares (line
/// 9364-9366) — read off the unqualified name, matching however the
/// call resolved (a `std::pow` qualified call or a using-declared bare
/// `pow` both name the same FunctionDecl this way).
bool namesPowFunction(const clang::FunctionDecl *Callee) {
  if (!Callee)
    return false;
  llvm::StringRef Name = simpleName(Callee);
  return Name == "pow" || Name == "powf" || Name == "powl";
}

/// The exponent argument's own nonnegative integer VALUE, in [0, 64] —
/// read from either an integer-typed argument (EvaluateAsInt) or a
/// floating-point literal with no fractional part (EvaluateAsFloat,
/// checked exactly equal to its own std::trunc). Anything else (a
/// parameter, a call result, a negative or fractional or
/// out-of-[0,64] constant) is not this unit's recognized exponent
/// shape.
std::optional<int> exactNonnegativeIntegerExponent(clang::ASTContext &Context,
                                                    const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  // A dependent expression (an uninstantiated template body) is outside
  // the constant evaluator's own precondition — it asserts, not returns.
  if (E->isValueDependent())
    return std::nullopt;

  if (E->getType()->isIntegerType()) {
    clang::Expr::EvalResult Result;
    if (!E->EvaluateAsInt(Result, Context))
      return std::nullopt;
    int64_t Value = Result.Val.getInt().getSExtValue();
    if (Value < 0 || Value > 64)
      return std::nullopt;
    return static_cast<int>(Value);
  }

  llvm::APFloat FloatResult(0.0);
  if (!E->EvaluateAsFloat(FloatResult, Context))
    return std::nullopt;
  double Value = FloatResult.convertToDouble();
  if (!std::isfinite(Value) || Value < 0 || Value > 64)
    return std::nullopt;
  double Truncated = std::trunc(Value);
  if (Truncated != Value)
    return std::nullopt;
  return static_cast<int>(Truncated);
}

struct PowSite {
  const clang::CallExpr *Call;
  const clang::CompoundStmt *Body;
  std::vector<const clang::Expr *> EnclosingConditions;
};

class PowCollector : public clang::RecursiveASTVisitor<PowCollector> {
public:
  explicit PowCollector(const clang::CompoundStmt *Body) : Body(Body) {}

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

  bool VisitCallExpr(clang::CallExpr *Call) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!namesPowFunction(Callee) || Call->getNumArgs() != 2)
      return true;
    Sites.push_back({Call, Body, ActiveConditions});
    return true;
  }

  std::vector<PowSite> Sites;

private:
  const clang::CompoundStmt *Body;
  std::vector<const clang::Expr *> ActiveConditions;
};

} // namespace

void checkPowers(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  clang::ASTContext &Context = Function->getASTContext();
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());

  PowCollector Collector(Body);
  Collector.TraverseStmt(Function->getBody());

  for (const PowSite &Found : Collector.Sites) {
    clang::SourceLocation Loc = Found.Call->getBeginLoc();
    const clang::Expr *BaseArg = Found.Call->getArg(0);
    const clang::Expr *ExponentArg = Found.Call->getArg(1);

    std::optional<int> Exponent =
        exactNonnegativeIntegerExponent(Context, ExponentArg);
    if (!Exponent) {
      Report(Loc, "undetermined: float-call-transfer-not-derived (the "
                  "exponent is not a compile-time-constant nonnegative "
                  "integer in [0, 64] — std::pow's own accuracy is not "
                  "pinned by the standard the way is_iec559 pins +/-/*, "
                  "so a non-integer-exponent call is an unmodeled "
                  "library call)");
      continue;
    }

    std::optional<FloatWindow> BaseWindow =
        Body ? floatOperandWindow(Context, *Body, BaseArg,
                                  Found.EnclosingConditions)
             : std::nullopt;
    if (!BaseWindow) {
      Report(Loc, "undetermined: float-call-transfer-not-derived (the "
                  "base operand's own window is not derivable — an "
                  "unguarded or one-sided-guarded bare parameter, a "
                  "call result, or another shape floatOperandWindow "
                  "does not read)");
      continue;
    }

    // x^0 == 1 exactly, the identity — no multiplication needed.
    FloatWindow Derived = *Exponent == 0
                              ? FloatWindow{1.0, 1.0}
                              : *BaseWindow;
    for (int I = 1; I < *Exponent; ++I)
      Derived = derivedMultiplicationWindow(Derived, *BaseWindow);

    recordRefinedFloatWindow(Found.Call->getSourceRange(), Derived,
                             Found.Call->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
