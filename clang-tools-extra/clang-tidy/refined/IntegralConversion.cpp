//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "IntegralConversion.h"
#include "IntegralCongruence.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Peels casts/parens down to a DeclRefExpr naming a ParmVarDecl,
/// unconditioned on that parameter's own type's signedness — the
/// unsigned-and-bool-admitting sibling of WindowNarrowing.h's
/// signedParam, needed here because this unit reads unsigned and bool
/// sources signedParam declines before this file's own signedness
/// tests ever run.
const clang::ParmVarDecl *anyParam(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
}

/// True when T (after canonicalization) is a fixed-width UNSIGNED
/// integer type this unit can read a width for — the unsigned twin of
/// WindowNarrowing.h's signedIntegerWindow, needed only for
/// recognition here (naming the wrap-window-not-derived construct),
/// not for computing the wrap window itself, which is exactly the
/// member arith.2's row states does not exist yet.
bool isFixedWidthUnsignedInteger(clang::ASTContext &Context,
                                  clang::QualType T, unsigned &Width) {
  T = T.getCanonicalType();
  if (!T->isIntegerType() || T->isBooleanType() || !T->isUnsignedIntegerType())
    return false;
  Width = Context.getIntWidth(T);
  return Width != 0 && Width <= 64;
}

/// True when T (after canonicalization) is the bool type — conv.1's
/// own named source special case, read directly rather than through
/// signedIntegerWindow (which declines bool outright).
bool isBoolType(clang::QualType T) {
  return T.getCanonicalType()->isBooleanType();
}

/// A fixed-width unsigned integer type's own representable window,
/// [0, 2^Width - 1] — the unsigned twin of WindowNarrowing.h's
/// signedIntegerWindow, needed here (rather than only the width
/// isFixedWidthUnsignedInteger already reads) once arith.2's/conv.2's
/// own derivations need the WINDOW itself, not merely its width.
SignedWindow unsignedIntegerWindow(unsigned Width) {
  return SignedWindow{0, (int64_t(1) << Width) - 1};
}

/// One RecursiveASTVisitor collecting every CXXStaticCastExpr whose
/// operand peels to a ParmVarDecl of a fixed-width signed integer or
/// bool type, and whose destination is a fixed-width signed integer
/// type — the conv.1 conversion-site shape g-conversions.cpp's first,
/// fourth, and fifth rows all name (narrow_i32_to_i8, widen_i8_to_i32,
/// bool_to_int) — alongside every BinaryOperator(BO_Sub)/(BO_Add)
/// whose operands are fixed-width integer ParmVarDecls of mismatched
/// or unsigned-unsigned signedness (arith.2's and conv.2's rows,
/// unsigned_wrap_subtract and mixed_signed_unsigned_add).
class ConversionCollector
    : public clang::RecursiveASTVisitor<ConversionCollector> {
public:
  struct SignedCast {
    const clang::CXXStaticCastExpr *Cast;
    SignedWindow SourceWindow;
    unsigned SourceWidth;
    unsigned DestWidth;
  };

  struct BoolCast {
    const clang::CXXStaticCastExpr *Cast;
  };

  struct UnsignedSubtract {
    const clang::BinaryOperator *Subtract;
    SignedWindow LHSWindow;
    SignedWindow RHSWindow;
    unsigned Width;
  };

  struct MixedAdd {
    const clang::BinaryOperator *Add;
    SignedWindow SignedOperandWindow;
    unsigned SignedWidth;
    SignedWindow UnsignedOperandWindow;
    unsigned UnsignedWidth;
  };

  ConversionCollector(clang::ASTContext &Context,
                      const clang::CompoundStmt &Body)
      : Context(Context), Body(Body) {}

  bool VisitCXXStaticCastExpr(clang::CXXStaticCastExpr *Cast) {
    const clang::Expr *SubExpr = Cast->getSubExpr();
    const clang::ParmVarDecl *Source = anyParam(SubExpr);
    if (!Source)
      return true;

    clang::QualType DestType = Cast->getType();
    std::optional<SignedWindow> DestWindow =
        signedIntegerWindow(Context, DestType);
    if (!DestWindow)
      return true;

    if (isBoolType(Source->getType())) {
      BoolCasts.push_back({Cast});
      return true;
    }

    // The source's own window, guard-aware: an unguarded source still
    // reads its full declared-type window (guardedParamWindowAtUse's
    // own unchanged-when-unguarded posture), but a source dominated by
    // a narrowing guard now reads that tighter window instead — the
    // same conv.1 congruence derivation below then runs over the
    // TIGHTER window, which can turn a wraps-many-times fallback into a
    // single-contiguous-image tight result.
    std::optional<SignedWindow> SourceWindow =
        guardedParamWindowAtUse(*Source, Body, SubExpr->getExprLoc());
    if (!SourceWindow)
      return true;

    unsigned SourceWidth =
        Context.getIntWidth(Source->getType().getCanonicalType());
    unsigned DestWidth = Context.getIntWidth(DestType.getCanonicalType());
    SignedCasts.push_back({Cast, *SourceWindow, SourceWidth, DestWidth});
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() == clang::BO_Sub) {
      const clang::ParmVarDecl *LHS = anyParam(BO->getLHS());
      const clang::ParmVarDecl *RHS = anyParam(BO->getRHS());
      if (LHS && RHS) {
        unsigned LHSWidth = 0, RHSWidth = 0;
        if (isFixedWidthUnsignedInteger(Context, LHS->getType(), LHSWidth) &&
            isFixedWidthUnsignedInteger(Context, RHS->getType(), RHSWidth) &&
            LHSWidth == RHSWidth)
          UnsignedSubtracts.push_back({BO, unsignedIntegerWindow(LHSWidth),
                                       unsignedIntegerWindow(RHSWidth),
                                       LHSWidth});
      }
      return true;
    }

    if (BO->getOpcode() == clang::BO_Add) {
      const clang::ParmVarDecl *LHS = anyParam(BO->getLHS());
      const clang::ParmVarDecl *RHS = anyParam(BO->getRHS());
      if (LHS && RHS) {
        std::optional<SignedWindow> LHSSigned =
            signedIntegerWindow(Context, LHS->getType());
        std::optional<SignedWindow> RHSSigned =
            signedIntegerWindow(Context, RHS->getType());
        unsigned LHSUnsignedWidth = 0, RHSUnsignedWidth = 0;
        bool LHSUnsigned =
            isFixedWidthUnsignedInteger(Context, LHS->getType(), LHSUnsignedWidth);
        bool RHSUnsigned =
            isFixedWidthUnsignedInteger(Context, RHS->getType(), RHSUnsignedWidth);

        // Exactly one signed, one unsigned — the mixed-signedness shape
        // conv.2's rank ladder governs. Both-signed is
        // SignedOverflow.cpp's own territory; both-unsigned addition
        // names no row this fixture states, so it is left unrecognized
        // here rather than guessed at.
        if (LHSSigned.has_value() && RHSUnsigned) {
          MixedAdds.push_back({BO, *LHSSigned,
                               Context.getIntWidth(
                                   LHS->getType().getCanonicalType()),
                               unsignedIntegerWindow(RHSUnsignedWidth),
                               RHSUnsignedWidth});
        } else if (RHSSigned.has_value() && LHSUnsigned) {
          MixedAdds.push_back({BO, *RHSSigned,
                               Context.getIntWidth(
                                   RHS->getType().getCanonicalType()),
                               unsignedIntegerWindow(LHSUnsignedWidth),
                               LHSUnsignedWidth});
        }
      }
      return true;
    }

    return true;
  }

  std::vector<SignedCast> SignedCasts;
  std::vector<BoolCast> BoolCasts;
  std::vector<UnsignedSubtract> UnsignedSubtracts;
  std::vector<MixedAdd> MixedAdds;

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt &Body;
};

} // namespace

void checkIntegralConversions(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  ConversionCollector Collector(Function->getASTContext(), *Body);
  Collector.TraverseStmt(Function->getBody());

  for (const ConversionCollector::SignedCast &Found : Collector.SignedCasts) {
    if (Found.DestWidth >= Found.SourceWidth) {
      // Widening (or same-width): conv.1's congruence is the identity
      // — every value in the source's window is already representable
      // in the wider destination window with no modulus reduction, so
      // the destination's determined window IS the source's own window,
      // unchanged. The determined fact, recorded rather than reported.
      recordRefinedWindow(Found.Cast->getSourceRange(), Found.SourceWindow,
                          Found.Cast->getType().getAsString());
      continue;
    }

    // Narrowing: conv.1 states the destination value is the unique
    // value congruent to the source modulo 2^DestWidth —
    // IntegralCongruence.h's narrowingCongruenceWindow now computes
    // that congruent value from the source's own WINDOW (not merely a
    // single concrete value): a contiguous image when the source span
    // fits in one period, else the destination's own full type window
    // — either way DETERMINED (never undefined behavior; [conv.integral]
    // fully decides every individual value), recorded rather than
    // reported. Declines (still reported) only for a DestWidth this
    // int64-bounded derivation cannot hold at all (>63 bits) — not a
    // shape any fixture row exercises today, named precisely rather
    // than silently folded into the old blanket message.
    std::optional<SignedWindow> Congruent =
        narrowingCongruenceWindow(Found.SourceWindow, Found.DestWidth);
    if (!Congruent) {
      Report(Found.Cast->getBeginLoc(),
             "undetermined: integral-conversion-congruence-not-derived "
             "(destination width exceeds this unit's 63-bit int64 "
             "ceiling)");
      continue;
    }
    recordRefinedWindow(Found.Cast->getSourceRange(), *Congruent,
                        Found.Cast->getType().getAsString());
  }

  for (const ConversionCollector::BoolCast &Found : Collector.BoolCasts) {
    // conv.1's named bool-source special case: false -> 0, true -> 1,
    // a fixed two-element mapping needing no congruence derivation at
    // all. The determined window is the two-element {0, 1} set, read
    // directly off the boolean sort — recorded, not reported.
    recordRefinedWindow(Found.Cast->getSourceRange(), SignedWindow{0, 1},
                        Found.Cast->getType().getAsString());
  }

  for (const ConversionCollector::UnsignedSubtract &Found :
       Collector.UnsignedSubtracts) {
    // arith.2: unsigned arithmetic is performed modulo 2^N, never
    // undefined — IntegralCongruence.h's unsignedWrapWindow now derives
    // that wrapped window from the two operand windows: the
    // mathematical (unbounded-precision) difference reduced through
    // the same congruence-modulo-2^Width machinery
    // narrowingCongruenceWindow uses. DETERMINED for every operand
    // pair (a contiguous image, or the full unsigned type window when
    // the mathematical span wraps) — recorded rather than reported.
    // Declines (still reported) only past unsignedWrapWindow's own
    // 62-bit width ceiling.
    std::optional<SignedWindow> Wrapped = unsignedWrapWindow(
        Found.LHSWindow, Found.RHSWindow, Found.Width, /*IsAddition=*/false);
    if (!Wrapped) {
      Report(Found.Subtract->getBeginLoc(),
             "undetermined: unsigned-wrap-window-not-derived (operand "
             "width exceeds this unit's 62-bit int64 ceiling)");
      continue;
    }
    recordRefinedWindow(Found.Subtract->getSourceRange(), *Wrapped,
                        Found.Subtract->getType().getAsString());
  }

  for (const ConversionCollector::MixedAdd &Found : Collector.MixedAdds) {
    // [expr.arith.conv]'s own rank ladder (expressions.tex line
    // 1282-1291), read directly rather than approximated: "let U be
    // the unsigned integer type and S be the signed integer type. If U
    // has rank greater than or equal to the rank of S, C is U.
    // Otherwise, if S can represent all of the values of U, C is S.
    // Otherwise, C is the unsigned integer type corresponding to S."
    // Rank tracks width one-to-one for the fixed-width types this unit
    // recognizes (no extended-integer-type aliasing), so the ladder
    // reads directly off Found.UnsignedWidth vs. Found.SignedWidth.
    if (Found.UnsignedWidth >= Found.SignedWidth) {
      // U's rank >= S's rank: C = U. The signed operand converts to
      // unsigned FIRST (the SAME congruence-modulo-2^UnsignedWidth
      // reduction narrowingCongruenceWindow performs for a narrowing
      // cast, read here via unsignedCongruenceWindow), then the
      // addition is unsigned wraparound arithmetic (unsignedWrapWindow)
      // — DETERMINED, never undefined behavior, recorded rather than
      // reported.
      std::optional<SignedWindow> ConvertedSigned = unsignedCongruenceWindow(
          Found.SignedOperandWindow, Found.UnsignedWidth);
      if (!ConvertedSigned) {
        Report(Found.Add->getBeginLoc(),
               "undetermined: usual-arithmetic-conversions-rank-ladder-not-"
               "built (unsigned destination width exceeds this unit's "
               "63-bit int64 ceiling)");
        continue;
      }
      std::optional<SignedWindow> Summed =
          unsignedWrapWindow(*ConvertedSigned, Found.UnsignedOperandWindow,
                             Found.UnsignedWidth, /*IsAddition=*/true);
      if (!Summed) {
        Report(Found.Add->getBeginLoc(),
               "undetermined: usual-arithmetic-conversions-rank-ladder-not-"
               "built (unsigned operand width exceeds this unit's 62-bit "
               "int64 ceiling)");
        continue;
      }
      recordRefinedWindow(Found.Add->getSourceRange(), *Summed,
                          Found.Add->getType().getAsString());
      continue;
    }

    // U's rank < S's rank: [expr.arith.conv] then asks whether S can
    // represent every value of U. For the fixed-width types this unit
    // recognizes, U's own narrower width means every U value already
    // fits inside S's wider range (a strictly wider signed type always
    // represents a strictly narrower unsigned type's full domain) — so
    // C = S, and U widens into S with NO modulus reduction at all
    // (conv.1's own identity case, the same shape SignedCasts' widening
    // branch above already reads). The addition ITSELF is then plain
    // signed arithmetic over S — a mathematical-window/overflow
    // question this unit does not derive (Arithmetic.cpp's
    // mathematicalSumWindow and SignedOverflow.cpp's own destination-
    // fit premise own that question, not the conversion axis this file
    // covers) — named as its own distinct, precise blocker rather than
    // folded into the rank-ladder's own (now-resolved) selection
    // question.
    Report(Found.Add->getBeginLoc(),
           "undetermined: mixed-signedness-addition-result-not-derived "
           "(the usual arithmetic conversions pick C = the signed "
           "operand's own type here — [expr.arith.conv] — so the "
           "unsigned operand widens with no modulus reduction, but the "
           "signed addition itself is Arithmetic.cpp's/SignedOverflow.cpp's "
           "own question, not this unit's)");
  }
}

} // namespace clang::tidy::refined
