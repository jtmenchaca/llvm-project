#include "Arithmetic.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
#include "RefinedWindows.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <limits>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when A+B (or A-B, or A*B, read via the caller's own corner
/// list) cannot overflow int64 — every candidate endpoint checked
/// against INT64_MIN/INT64_MAX before it is trusted. Operand windows
/// arriving here are themselves bounded by signedIntegerWindow's own
/// 64-bit ceiling, so this is the ONE additional overflow this file's
/// own arithmetic can introduce (two already-64-bit-bounded endpoints
/// combined by +, -, or *), the same width-caution
/// SignedOverflow.cpp's own derivedSumWindow doc comment names for its
/// narrower (<=32-bit-operand) case.
bool addOverflows(int64_t A, int64_t B) {
  if (B > 0)
    return A > std::numeric_limits<int64_t>::max() - B;
  if (B < 0)
    return A < std::numeric_limits<int64_t>::min() - B;
  return false;
}

bool subOverflows(int64_t A, int64_t B) {
  if (B < 0)
    return A > std::numeric_limits<int64_t>::max() + B;
  if (B > 0)
    return A < std::numeric_limits<int64_t>::min() + B;
  return false;
}

bool mulOverflows(int64_t A, int64_t B) {
  if (A == 0 || B == 0)
    return false;
  int64_t Product = A * B;
  // Overflow-safe re-check: division undoes the multiplication exactly
  // when no overflow occurred, the standard int64-overflow-detection
  // idiom (avoids the UB of the multiplication itself being read for
  // its overflowed value).
  if (A == -1 && B == std::numeric_limits<int64_t>::min())
    return true;
  if (B == -1 && A == std::numeric_limits<int64_t>::min())
    return true;
  return Product / B != A;
}

} // namespace

std::optional<SignedWindow> mathematicalSumWindow(const SignedWindow &A,
                                                   const SignedWindow &B) {
  if (addOverflows(A.Lo, B.Lo) || addOverflows(A.Hi, B.Hi))
    return std::nullopt;
  return SignedWindow{A.Lo + B.Lo, A.Hi + B.Hi};
}

std::optional<SignedWindow>
mathematicalDifferenceWindow(const SignedWindow &A, const SignedWindow &B) {
  if (subOverflows(A.Lo, B.Hi) || subOverflows(A.Hi, B.Lo))
    return std::nullopt;
  return SignedWindow{A.Lo - B.Hi, A.Hi - B.Lo};
}

std::optional<SignedWindow>
mathematicalProductWindow(const SignedWindow &A, const SignedWindow &B) {
  int64_t Corners[4] = {A.Lo, A.Lo, A.Hi, A.Hi};
  int64_t OtherCorners[4] = {B.Lo, B.Hi, B.Lo, B.Hi};
  int64_t Products[4];
  for (int I = 0; I < 4; ++I) {
    if (mulOverflows(Corners[I], OtherCorners[I]))
      return std::nullopt;
    Products[I] = Corners[I] * OtherCorners[I];
  }
  int64_t Min = Products[0], Max = Products[0];
  for (int I = 1; I < 4; ++I) {
    Min = std::min(Min, Products[I]);
    Max = std::max(Max, Products[I]);
  }
  return SignedWindow{Min, Max};
}

std::optional<SignedWindow>
arithmeticOperandWindow(clang::ASTContext &Context,
                        const clang::CompoundStmt &Body,
                        const clang::Expr *Operand) {
  if (const clang::ParmVarDecl *Param = signedParam(Operand))
    return guardedParamWindowAtUse(*Param, Body, Operand->getExprLoc());

  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Operand->IgnoreParenImpCasts());
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl())
    return std::nullopt;
  return localVarWindowAtUse(Context, Body, *Var, Ref->getBeginLoc());
}

namespace {

/// One RecursiveASTVisitor collecting every BinaryOperator(BO_Add,
/// BO_Sub, BO_Mul) whose both operands read a SignedWindow via
/// arithmeticOperandWindow — the same operand-recognition
/// SignedOverflow.cpp's own AdditionCollector uses, generalized to all
/// three operators since the mathematical-window question (unlike the
/// UB-premise question) is symmetric across them.
class ArithmeticCollector
    : public clang::RecursiveASTVisitor<ArithmeticCollector> {
public:
  struct Found {
    const clang::BinaryOperator *Site;
    SignedWindow LHSWindow;
    SignedWindow RHSWindow;
  };

  ArithmeticCollector(clang::ASTContext &Context,
                      const clang::CompoundStmt &Body)
      : Context(Context), Body(Body) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    clang::BinaryOperatorKind Op = BO->getOpcode();
    if (Op != clang::BO_Add && Op != clang::BO_Sub && Op != clang::BO_Mul)
      return true;

    std::optional<SignedWindow> LHSWindow =
        arithmeticOperandWindow(Context, Body, BO->getLHS());
    std::optional<SignedWindow> RHSWindow =
        arithmeticOperandWindow(Context, Body, BO->getRHS());
    if (!LHSWindow || !RHSWindow)
      return true;

    Sites.push_back({BO, *LHSWindow, *RHSWindow});
    return true;
  }

  std::vector<Found> Sites;

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt &Body;
};

} // namespace

void checkArithmeticWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  ArithmeticCollector Collector(Function->getASTContext(), *Body);
  Collector.TraverseStmt(Function->getBody());

  for (const ArithmeticCollector::Found &Found : Collector.Sites) {
    // The DISPATCH seam for this reader's own answer about Found,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // arithmetic site rather than per function, since without a span
    // open declineSpan writes onto no span at all — the Report below
    // then reported an undetermined whose trace carried no declined
    // span, a reported undetermined always naming a blocking construct
    // that this span is where it gets written down.
    SpanScope Span("arithmetic-window", Found.Site);

    std::optional<SignedWindow> Derived;
    switch (Found.Site->getOpcode()) {
    case clang::BO_Add:
      Derived = mathematicalSumWindow(Found.LHSWindow, Found.RHSWindow);
      break;
    case clang::BO_Sub:
      Derived =
          mathematicalDifferenceWindow(Found.LHSWindow, Found.RHSWindow);
      break;
    case clang::BO_Mul:
      Derived = mathematicalProductWindow(Found.LHSWindow, Found.RHSWindow);
      break;
    default:
      break;
    }

    if (!Derived) {
      Report(Found.Site->getBeginLoc(),
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(),
                     "arithmetic-window-precision-not-derived", Found.Site,
                     Found.Site,
                     "the mathematical result window overflows int64's "
                     "own exact-endpoint encoding")));
      continue;
    }

    Span.answered(declared_judgment::windowSpelling(*Derived));

    // The mathematical (unbounded-precision) result window is the
    // determined fact this unit records — a distinct question from
    // whether that window fits inside the operator's own destination
    // type (SignedOverflow.cpp's UB premise, checked separately over
    // the same site). For a BO_Add site whose sum also fits the result
    // type, SignedOverflow.cpp records the identical window at this
    // same Range independently — a harmless duplicate entry (both
    // units compute the same mathematical sum, so the two recorded
    // values agree; findRefinedWindow's first-match lookup reads
    // whichever one was pushed first), not a conflict this unit needs
    // to coordinate away.
    recordRefinedWindow(Found.Site->getSourceRange(), *Derived,
                        Found.Site->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
