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

/// True when E, read as a compile-time-constant floating-point value,
/// is exactly the target value — used for both pinned-value reads
/// powCallImage takes (the exponent == 0.0, the base == 1.0). Integer-
/// typed E also qualifies (EvaluateAsInt) so an exponent spelled as a
/// plain `int` literal/constant still matches the ±0 pin the same way
/// exactNonnegativeIntegerExponent's own integer arm already reads one.
bool isExactConstantValue(clang::ASTContext &Context, const clang::Expr *E,
                          double Target) {
  E = E->IgnoreParenImpCasts();
  if (E->isValueDependent())
    return false;
  if (E->getType()->isIntegerType()) {
    clang::Expr::EvalResult Result;
    if (!E->EvaluateAsInt(Result, Context))
      return false;
    return static_cast<double>(Result.Val.getInt().getExtValue()) == Target;
  }
  llvm::APFloat FloatResult(0.0);
  if (!E->EvaluateAsFloat(FloatResult, Context))
    return false;
  return FloatResult.convertToDouble() == Target;
}

/// E's own compile-time-constant value as a plain double, finite or
/// not — [expr.const]'s EvaluateAsFloat read directly, so a NaN or
/// infinite constant reaches the caller instead of being discarded
/// the way a finite-only literal reader would discard it. An
/// integer-typed E reads through EvaluateAsInt for the same reason
/// isExactConstantValue does: an exponent spelled as a plain int
/// literal is still a constant value.
std::optional<double> constantDoubleValue(clang::ASTContext &Context,
                                          const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (E->isValueDependent())
    return std::nullopt;
  if (E->getType()->isIntegerType()) {
    clang::Expr::EvalResult Result;
    if (!E->EvaluateAsInt(Result, Context))
      return std::nullopt;
    return static_cast<double>(Result.Val.getInt().getExtValue());
  }
  llvm::APFloat FloatResult(0.0);
  if (!E->EvaluateAsFloat(FloatResult, Context))
    return std::nullopt;
  llvm::APFloat Wide(FloatResult);
  bool LostInfo = false;
  if (Wide.convert(llvm::APFloat::IEEEdouble(),
                   llvm::APFloat::rmNearestTiesToEven,
                   &LostInfo) == llvm::APFloat::opInvalidOp)
    return std::nullopt;
  return Wide.convertToDouble();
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

/// The repeated-outward-rounded-multiplication window for BaseWindow
/// raised to Exponent — Exponent==0 is the exact point window [1.0,
/// 1.0], the identity, needing no multiplication at all. Shared by
/// checkPowers (the coverage-recording diagnostic path) and
/// powCallImage (the direct-query path DeclaredJudgment.cpp's float
/// containment ladder calls) so both derive the identical answer from
/// one definition rather than two copies that could drift.
FloatWindow repeatedMultiplicationWindow(const FloatWindow &BaseWindow,
                                         int Exponent) {
  FloatWindow Derived = Exponent == 0 ? FloatWindow{1.0, 1.0} : BaseWindow;
  for (int I = 1; I < Exponent; ++I)
    Derived = derivedMultiplicationWindow(Derived, BaseWindow);
  return Derived;
}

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

    // ONE derivation serves this loop and the judgment layer alike:
    // powCallImage answers the spec-pinned corners (pow(x, ±0) == 1,
    // pow(1, y) == 1), the negative-base/non-integer-exponent domain
    // error ({NaN}), and the repeated-multiplication window. This loop
    // records the determined window for coverage and names the
    // blocking construct when nothing answers — it never re-derives
    // what the image reader derives, and never prints a determination,
    // which is not an error.
    if (std::optional<FloatImage> Image = powCallImage(
            Context, Body, Found.Call, Found.EnclosingConditions)) {
      // A NaN-admitting image carries no plain window to record — the
      // containment judge at the value's own sink is what reads it.
      if (!Image->AdmitsNaN)
        recordRefinedFloatWindow(Found.Call->getSourceRange(), Image->Window,
                                 Found.Call->getType().getAsString());
      continue;
    }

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

    // Reaching here with a readable exponent means the BASE's own
    // window is what powCallImage could not derive — name that
    // construct rather than the exponent.
    (void)BaseArg;
    Report(Loc, "undetermined: float-call-transfer-not-derived (the "
                "base operand's own window is not derivable — an "
                "unguarded or one-sided-guarded bare parameter, a "
                "call result, or another shape floatOperandWindow "
                "does not read)");
  }
}

std::optional<FloatImage>
powCallImage(clang::ASTContext &Context, const clang::CompoundStmt *Body,
             const clang::CallExpr *Call,
             const std::vector<const clang::Expr *> &EnclosingConditions) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!namesPowFunction(Callee) || Call->getNumArgs() != 2)
    return std::nullopt;

  const clang::Expr *BaseArg = Call->getArg(0);
  const clang::Expr *ExponentArg = Call->getArg(1);

  // The two spec-pinned exact values, tried first: pow(x, +-0) == 1
  // for ANY x (C n3220 7.12.7.4p6: "pow(x, +-0) returns 1 for any x,
  // even a NaN" — [c.math]'s own numerics.tex synopsis defers pow's
  // behavior to this same C library clause), read with NO base-window
  // derivation at all — the base's own value never enters the answer.
  if (isExactConstantValue(Context, ExponentArg, 0.0))
    return FloatImage{FloatWindow{1.0, 1.0}, /*AdmitsNaN=*/false};
  // pow(+1, y) == 1 for ANY y, even a NaN (the same clause) — read
  // with NO exponent-window derivation at all.
  if (isExactConstantValue(Context, BaseArg, 1.0))
    return FloatImage{FloatWindow{1.0, 1.0}, /*AdmitsNaN=*/false};

  // A finite NEGATIVE base with a finite NON-INTEGER exponent is a
  // domain error yielding NaN, with no real branch reachable at all
  // (C n3220 7.12.7.4p2: "a domain error occurs if x is finite and
  // negative and y is finite and not an integer value" — the same
  // clause [c.math]'s own synopsis defers pow's behavior to). Both
  // operands read as compile-time constants here, so the outcome is
  // fully decided: EXACTLY {NaN}, the same NaNOnly shape
  // std::sqrt's own negative half takes.
  if (std::optional<double> Base = constantDoubleValue(Context, BaseArg)) {
    if (std::optional<double> Power =
            constantDoubleValue(Context, ExponentArg)) {
      if (std::isfinite(*Base) && *Base < 0.0 && std::isfinite(*Power) &&
          std::trunc(*Power) != *Power) {
        FloatImage Image{FloatWindow{0.0, 0.0}, /*AdmitsNaN=*/true};
        Image.NaNOnly = true;
        return Image;
      }
    }
  }

  std::optional<int> Exponent =
      exactNonnegativeIntegerExponent(Context, ExponentArg);
  if (!Exponent)
    return std::nullopt;
  std::optional<FloatWindow> BaseWindow =
      Body ? floatOperandWindow(Context, *Body, BaseArg, EnclosingConditions)
           : std::nullopt;
  if (!BaseWindow)
    return std::nullopt;
  // The repeated multiplication rounds OUTWARD at every step, so the
  // window encloses the true result without its endpoints being the
  // result — the same property the certified brackets have, and the
  // reason the answer is spelled k-ulp-approximated rather than with
  // the endpoints' full binary64 expansion.
  FloatWindow Derived = repeatedMultiplicationWindow(*BaseWindow, *Exponent);
  FloatImage Image{Derived, /*AdmitsNaN=*/false};
  Image.Spelling = approximatedWindowSpelling(Derived);
  return Image;
}

} // namespace clang::tidy::refined
