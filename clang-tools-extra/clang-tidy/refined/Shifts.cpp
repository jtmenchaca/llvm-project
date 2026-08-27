#include "Shifts.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
#include "IntegralCongruence.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <cmath>
#include <cstdint>
#include <limits>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when T (canonical) is a fixed-width signed OR unsigned integer
/// type whose width this file's int64 arithmetic can hold exactly
/// (<=63 bits, the same ceiling Bitwise.cpp's own isNarrowUnsignedInteger
/// takes, extended here to the signed side too since a shift's left
/// operand may be either signedness).
bool isNarrowFixedWidthInteger(clang::ASTContext &Context, clang::QualType T,
                               unsigned &Width, bool &Signed) {
  T = T.getCanonicalType();
  if (!T->isIntegerType() || T->isBooleanType())
    return false;
  Width = Context.getIntWidth(T);
  Signed = T->isSignedIntegerType();
  return Width != 0 && Width < 64;
}

/// The shift's left operand, read the guard-aware way for a SIGNED
/// operand (guardedParamWindowAtUse consults any guard dominating E's
/// own use site inside Body, narrower than the declared-type window
/// whenever such a guard exists) and the plain declared-type way for an
/// UNSIGNED operand (guardedParamWindowAtUse is scoped to
/// signedIntegerWindow's own fixed-width-SIGNED recognition, the same
/// signed-only scope Bitwise.cpp's own unsigned-only operand reading
/// mirrors from the other side — an unsigned shift operand is not yet a
/// shape either guard reader attempts).
const clang::ParmVarDecl *shiftLeftOperand(clang::ASTContext &Context,
                                           const clang::CompoundStmt &Body,
                                           const clang::Expr *E,
                                           unsigned &Width, bool &Signed,
                                           int64_t &Lo, int64_t &Hi) {
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
  if (!Ref)
    return nullptr;
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
  if (!Param)
    return nullptr;
  if (!isNarrowFixedWidthInteger(Context, Param->getType(), Width, Signed))
    return nullptr;
  if (Signed) {
    std::optional<SignedWindow> Guarded =
        guardedParamWindowAtUse(*Param, Body, E->getExprLoc());
    if (!Guarded)
      return nullptr;
    Lo = Guarded->Lo;
    Hi = Guarded->Hi;
  } else {
    Lo = 0;
    Hi = (int64_t(1) << Width) - 1;
  }
  return Param;
}

struct ShiftSite {
  const clang::BinaryOperator *Site;
  unsigned Width;
  bool Signed;
  int64_t OperandLo;
  int64_t OperandHi;
  std::optional<int64_t> ConstantCount;
};

class ShiftCollector : public clang::RecursiveASTVisitor<ShiftCollector> {
public:
  ShiftCollector(clang::ASTContext &Context, const clang::CompoundStmt &Body)
      : Context(Context), Body(Body) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    clang::BinaryOperatorKind Op = BO->getOpcode();
    if (Op != clang::BO_Shl && Op != clang::BO_Shr)
      return true;

    unsigned Width = 0;
    bool Signed = false;
    int64_t Lo = 0, Hi = 0;
    if (!shiftLeftOperand(Context, Body, BO->getLHS(), Width, Signed, Lo, Hi))
      return true;

    std::optional<int64_t> Count = integerLiteralValue(BO->getRHS());
    Sites.push_back({BO, Width, Signed, Lo, Hi, Count});
    return true;
  }

  std::vector<ShiftSite> Sites;

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt &Body;
};

} // namespace

void checkShifts(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  ShiftCollector Collector(Function->getASTContext(), *Body);
  Collector.TraverseStmt(Function->getBody());

  for (const ShiftSite &Found : Collector.Sites) {
    // The DISPATCH seam for this reader's own answer about Found,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // shift site rather than per function, since without a span open
    // declineSpan writes onto no span at all — the Report below then
    // reported an undetermined whose trace carried no declined span, a
    // reported undetermined always naming a blocking construct that
    // this span is where it gets written down.
    SpanScope Span("shift", Found.Site);
    clang::SourceLocation Loc = Found.Site->getBeginLoc();

    if (!Found.ConstantCount) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(), "shift-count-not-constant",
                     Found.Site, Found.Site->getRHS(),
                     "neither the [expr.shift] count-validity premise nor "
                     "the result window can be read without a known "
                     "shift count")));
      continue;
    }
    int64_t Count = *Found.ConstantCount;

    // [expr.shift]: "undefined [...] if the right operand is negative,
    // or greater than or equal to the width of the promoted left
    // operand." This is a DECIDED fire, not merely undetermined — the
    // standard's own wording pins it unconditionally for a
    // known-out-of-range constant count.
    if (Count < 0 || Count >= static_cast<int64_t>(Found.Width)) {
      Report(Loc, "shift-count-out-of-range: the shift count is negative "
                  "or >= the promoted left operand's own width "
                  "([expr.shift])");
      continue;
    }

    if (Found.Site->getOpcode() == clang::BO_Shr) {
      // [expr.shift]: "E1 >> E2 is E1 / 2^E2, rounded towards negative
      // infinity" — floor division by a known power of two, monotonic
      // in E1, so the window is floor(Lo/2^E2)..floor(Hi/2^E2) directly.
      double Divisor = std::ldexp(1.0, static_cast<int>(Count));
      int64_t Lo = static_cast<int64_t>(
          std::floor(static_cast<double>(Found.OperandLo) / Divisor));
      int64_t Hi = static_cast<int64_t>(
          std::floor(static_cast<double>(Found.OperandHi) / Divisor));
      Span.answered(declared_judgment::windowSpelling(SignedWindow{Lo, Hi}));
      recordRefinedWindow(Found.Site->getSourceRange(), SignedWindow{Lo, Hi},
                          Found.Site->getType().getAsString());
      continue;
    }

    // BO_Shl: [expr.shift] states E1 << E2 as the unique value
    // congruent to E1 x 2^E2 modulo 2^N — IntegralCongruence.h's
    // congruence derivations now READ that rule directly, for BOTH the
    // fitting case and the wraparound case, rather than only the
    // former. The mathematical product window E1 x 2^E2 is
    // [Lo*2^E2, Hi*2^E2] (exact, monotonic since 2^E2 > 0); that
    // window is then reduced modulo 2^Width back into the promoted
    // left operand's own type — unsignedCongruenceWindow for an
    // unsigned operand (the residue itself, [conv.integral]'s rule for
    // an unsigned destination), narrowingCongruenceWindow for a signed
    // one (C++20's own rule for `<<`: "the unique value congruent to
    // E1 x 2^E2 modulo 2^N" is now the SAME congruence-modulo-2^N
    // reduction a narrowing conversion performs, this file's own
    // header cites the C++20 change directly — modular, not
    // implementation-defined, since C++20). Both congruence functions
    // already take an arbitrary source window (no assumption that it
    // is narrower than the destination), so the SAME reduction serves
    // whether the product already fits [TypeLo, TypeHi] (returned
    // tight, unchanged from before) or wraps one or more times
    // (returned as the destination's own full type window, sound and
    // now DETERMINED rather than named as a missing member).
    int64_t Multiplier = int64_t(1) << Count;
    // Overflow-safe range check before trusting the multiplication in
    // int64: Found.OperandLo/Hi are bounded well inside int64 (Width <
    // 64), and Multiplier is a positive power of two no larger than
    // 2^62 (Count < Width < 64) — the product can still exceed int64
    // for a wide operand window and a large Count, so this is checked
    // via division (safe for any nonzero Multiplier) before the
    // multiplication is trusted.
    int64_t Int64Ceiling = std::numeric_limits<int64_t>::max();
    if (Found.OperandHi > Int64Ceiling / Multiplier ||
        Found.OperandLo < -Int64Ceiling / Multiplier) {
      Report(Loc, "undetermined: shift-left-congruence-not-derived (the "
                  "mathematical product overflows int64's own "
                  "exact-endpoint encoding)");
      continue;
    }
    SignedWindow ProductWindow{Found.OperandLo * Multiplier,
                               Found.OperandHi * Multiplier};

    std::optional<SignedWindow> Congruent =
        Found.Signed ? narrowingCongruenceWindow(ProductWindow, Found.Width)
                     : unsignedCongruenceWindow(ProductWindow, Found.Width);
    if (!Congruent) {
      Report(Loc, "undetermined: shift-left-congruence-not-derived "
                  "(operand width exceeds this unit's 63-bit int64 "
                  "ceiling)");
      continue;
    }
    Span.answered(declared_judgment::windowSpelling(*Congruent));
    recordRefinedWindow(Found.Site->getSourceRange(), *Congruent,
                        Found.Site->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
