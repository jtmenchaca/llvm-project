#include "DeclaredJudgment/Numeric/FloatTransfer.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/GuardNaming.h"
#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DeclaredJudgment/FlowFacts/SingleAssignment.h"
#include "DeclaredJudgment/Numeric/Transfer.h"
#include "DeclaredJudgment/Numeric/TransferArms.h"
#include "DeclNames.h"
#include "FloatPremise.h"
#include "MathSuite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <functional>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

FloatSet finiteFloatSet(const FloatWindow &Window) {
  FloatSet Set;
  Set.Window = Window;
  Set.HasFinite = true;
  return Set;
}

std::string floatSetSpelling(const FloatSet &Set) {
  // The whole sort has its own name in the corpus's vocabulary
  // (A2.seed.declaration states it as ℝ₆₄ ∪ {+∞, −∞, NaN}); spelling out
  // the two 309-digit endpoints instead says the same thing far less
  // readably.
  if (Set.HasFinite && Set.PlusInfinity && Set.MinusInfinity && Set.NaN &&
      Set.Window.Lo == -std::numeric_limits<double>::max() &&
      Set.Window.Hi == std::numeric_limits<double>::max())
    return fullFloatSortSpelling(/*IsSingle=*/false);

  // The non-finite members share one brace group — "{+∞, −∞}" reads as
  // the set it is, where three separate singletons joined by ∪ read as
  // three sets that happen to be adjacent.
  std::vector<std::string> Members;
  if (Set.PlusInfinity)
    Members.push_back("+∞");
  if (Set.MinusInfinity)
    Members.push_back("−∞");
  if (Set.NaN)
    Members.push_back("NaN");
  std::string MemberGroup;
  if (!Members.empty()) {
    MemberGroup = "{" + Members[0];
    for (std::size_t I = 1; I < Members.size(); ++I)
      MemberGroup += ", " + Members[I];
    MemberGroup += "}";
  }

  if (!Set.HasFinite)
    return MemberGroup.empty() ? "{}" : MemberGroup;
  // An exact member list IS the set; spelling its hull instead names a
  // set the derivation did not prove.
  std::string Spelling;
  if (Set.Exact) {
    Spelling = "{";
    for (std::size_t I = 0; I < Set.Exact->size(); ++I) {
      if (I != 0)
        Spelling += ", ";
      Spelling += floatEndpointSpelling((*Set.Exact)[I]);
    }
    Spelling += "}";
  } else {
    Spelling = floatWindowSpelling(Set.Window);
  }
  if (!MemberGroup.empty())
    Spelling += " ∪ " + MemberGroup;
  return Spelling;
}

std::string fullFloatSortSpelling(bool IsSingle) {
  return std::string(IsSingle ? "ℝ₃₂" : "ℝ₆₄") + " ∪ {+∞, −∞, NaN}";
}

namespace {

/// Folds a computed endpoint back into a set: a finite endpoint stays an
/// endpoint, an infinite one becomes the corresponding infinity MEMBER
/// (IEEE 754 overflow produces the infinity as a value), and a NaN
/// endpoint becomes the NaN member.
void absorbEndpoint(double Value, FloatSet &Out, bool &SawFinite,
                    double &Lo, double &Hi) {
  if (std::isnan(Value)) {
    Out.NaN = true;
    return;
  }
  if (std::isinf(Value)) {
    if (Value > 0)
      Out.PlusInfinity = true;
    else
      Out.MinusInfinity = true;
    return;
  }
  Lo = SawFinite ? std::min(Lo, Value) : Value;
  Hi = SawFinite ? std::max(Hi, Value) : Value;
  SawFinite = true;
}

/// One binary64 operation computed with the rounding mode that ENCLOSES
/// the true real result: toward +∞ for a value that will become an upper
/// endpoint, toward −∞ for a lower one.
///
/// This is what keeps the enclosure sound WITHOUT loosening an exact
/// result. `0.5 + 0.5` is exactly 1.0 in binary64 — no rounding happens
/// at all — so directed rounding returns 1.0 and the window stays
/// [0, 1]. Stepping one ULP outward unconditionally, the way an
/// interval library does when it cannot control the rounding mode, would
/// instead answer a hair above 1 and refuse a value the claim admits.
/// llvm::APFloat carries the rounding mode per operation, so the
/// distinction costs nothing here.
double roundedOperation(double A, double B, clang::BinaryOperatorKind Op,
                        bool TowardPositive) {
  llvm::APFloat Left(A);
  llvm::APFloat Right(B);
  llvm::APFloat::roundingMode Mode = TowardPositive
                                          ? llvm::APFloat::rmTowardPositive
                                          : llvm::APFloat::rmTowardNegative;
  switch (Op) {
  case clang::BO_Add:
    Left.add(Right, Mode);
    break;
  case clang::BO_Sub:
    Left.subtract(Right, Mode);
    break;
  case clang::BO_Mul:
    Left.multiply(Right, Mode);
    break;
  default:
    Left.divide(Right, Mode);
    break;
  }
  return Left.convertToDouble();
}

/// The set spanned by the corner results, with infinite and NaN corners
/// folded into members rather than declined. Corners already carry their
/// own directed rounding (roundedOperation), so nothing is stepped
/// further here.
FloatSet cornerSet(const double (&Corners)[4]) {
  FloatSet Out;
  bool SawFinite = false;
  double Lo = 0.0;
  double Hi = 0.0;
  for (double Corner : Corners)
    absorbEndpoint(Corner, Out, SawFinite, Lo, Hi);
  Out.HasFinite = SawFinite;
  if (SawFinite) {
    Out.Window.Lo = Lo;
    Out.Window.Hi = Hi;
  }
  return Out;
}

/// The four corner results of `A <op> B` over two windows, each computed
/// in the direction that encloses: the two candidates for the low end
/// rounded toward −∞, the two for the high end toward +∞. Written as one
/// array of four so the min/max fold above reads them uniformly, with
/// the low pair first.
void fillCorners(const FloatWindow &A, const FloatWindow &B,
                 clang::BinaryOperatorKind Op, double (&Corners)[4]) {
  const double Left[2] = {A.Lo, A.Hi};
  const double Right[2] = {B.Lo, B.Hi};
  int Index = 0;
  for (double L : Left)
    for (double R : Right) {
      // Each pairing is computed twice conceptually — once as a low
      // candidate and once as a high one — but the four pairings already
      // bracket the whole product/quotient/sum, so each is computed once
      // in each direction and both results are absorbed.
      Corners[Index++] = roundedOperation(L, R, Op, /*TowardPositive=*/false);
    }
}

/// The same four pairings computed toward +∞.
void fillCornersUpward(const FloatWindow &A, const FloatWindow &B,
                       clang::BinaryOperatorKind Op, double (&Corners)[4]) {
  const double Left[2] = {A.Lo, A.Hi};
  const double Right[2] = {B.Lo, B.Hi};
  int Index = 0;
  for (double L : Left)
    for (double R : Right)
      Corners[Index++] = roundedOperation(L, R, Op, /*TowardPositive=*/true);
}

/// The enclosing set of `A <op> B` over two finite windows: the low end
/// from the downward-rounded corners, the high end from the upward-
/// rounded ones, with every non-finite corner folded into a member.
FloatSet binaryImage(const FloatWindow &A, const FloatWindow &B,
                     clang::BinaryOperatorKind Op) {
  double Down[4];
  double Up[4];
  fillCorners(A, B, Op, Down);
  fillCornersUpward(A, B, Op, Up);
  FloatSet Low = cornerSet(Down);
  FloatSet High = cornerSet(Up);
  FloatSet Out;
  Out.PlusInfinity = Low.PlusInfinity || High.PlusInfinity;
  Out.MinusInfinity = Low.MinusInfinity || High.MinusInfinity;
  Out.NaN = Low.NaN || High.NaN;
  Out.HasFinite = Low.HasFinite || High.HasFinite;
  if (Out.HasFinite) {
    Out.Window.Lo = Low.HasFinite ? Low.Window.Lo : High.Window.Lo;
    Out.Window.Hi = High.HasFinite ? High.Window.Hi : Low.Window.Hi;
  }
  return Out;
}

/// True when Window admits 0.0 — the [expr.mul] divisor test.
bool admitsZero(const FloatWindow &Window) {
  return Window.Lo <= 0.0 && Window.Hi >= 0.0;
}

/// Whether the two sorts differ enough that a `static_cast` between them
/// rounds: only the double → float direction loses bits.
bool isSingleFloatType(clang::QualType T) {
  return T.getCanonicalType()->isSpecificBuiltinType(clang::BuiltinType::Float);
}

/// The image of a window under [conv.double]'s rounding to binary32.
///
/// Rounding to binary32 is MONOTONE — it never reorders two values — so
/// the image of [Lo, Hi] is [round(Lo), round(Hi)] and nothing wider.
/// Each endpoint is rounded in the DIRECTION that encloses, so an
/// endpoint the format cannot represent moves outward rather than
/// inward: Lo toward −∞, Hi toward +∞. An endpoint binary32 represents
/// exactly (0 and 1 both are) stays exactly where it is, which is what
/// keeps a [0, 1] round trip inside [0, 1] instead of one ULP outside
/// it.
FloatWindow widenToBinary32(const FloatWindow &Window) {
  auto roundOut = [](double V, bool TowardPositive) -> double {
    if (!std::isfinite(V))
      return V;
    llvm::APFloat Value(V);
    bool LosesInfo = false;
    Value.convert(llvm::APFloat::IEEEsingle(),
                  TowardPositive ? llvm::APFloat::rmTowardPositive
                                 : llvm::APFloat::rmTowardNegative,
                  &LosesInfo);
    bool WidenLoses = false;
    Value.convert(llvm::APFloat::IEEEdouble(),
                  llvm::APFloat::rmNearestTiesToEven, &WidenLoses);
    return Value.convertToDouble();
  };
  return FloatWindow{roundOut(Window.Lo, /*TowardPositive=*/false),
                     roundOut(Window.Hi, /*TowardPositive=*/true)};
}

/// True when a `std::stod` LITERAL TEXT argument holds no numeric
/// prefix at all, so the call always throws std::invalid_argument
/// ([string.conversions]: stod reports invalid_argument when strtod
/// performs no conversion) and no value ever reaches the call's result.
/// Only a literal argument answers; anything else is unread.
bool stodLiteralTextAlwaysThrows(const clang::Expr *Arg) {
  const clang::Expr *Cursor = Arg->IgnoreParenImpCasts();
  for (int Steps = 0; Steps < 8; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Cursor)) {
      Cursor = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Materialize =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Cursor)) {
      Cursor = Materialize->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Bind = clang::dyn_cast<clang::CXXBindTemporaryExpr>(Cursor)) {
      Cursor = Bind->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *FunctionalCast =
            clang::dyn_cast<clang::CXXFunctionalCastExpr>(Cursor)) {
      Cursor = FunctionalCast->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor);
        Construct && Construct->getNumArgs() == 1) {
      Cursor = Construct->getArg(0)->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Cursor);
  if (!Literal || !Literal->isOrdinary())
    return false;
  // strtod skips leading whitespace, then needs at least one character
  // that can begin a number: a sign is allowed only before a digit, a
  // '.', or one of the infinity/NaN spellings; a '.' only before a
  // digit. Anything else converts nothing. The infinity and NaN forms
  // ARE conversions, so text beginning with them never reaches "always
  // throws" — only text that can start no number at all does.
  llvm::StringRef Text = Literal->getString();
  while (!Text.empty() && (Text.front() == ' ' || Text.front() == '\t' ||
                           Text.front() == '\n' || Text.front() == '\r' ||
                           Text.front() == '\f' || Text.front() == '\v'))
    Text = Text.drop_front();
  if (Text.empty())
    return true;
  if (Text.front() == '+' || Text.front() == '-')
    Text = Text.drop_front();
  if (Text.empty())
    return true;
  if (Text.starts_with_insensitive("inf") || Text.starts_with_insensitive("nan"))
    return false;
  if (Text.front() == '.')
    Text = Text.drop_front();
  return Text.empty() || Text.front() < '0' || Text.front() > '9';
}

/// The exact double a `std::stod` LITERAL TEXT argument converts to —
/// the float twin of LocalWindow.cpp's stoiLiteralTextValue, peeling the
/// same MaterializeTemporary / functional-cast / bind-temporary /
/// single-argument-construct chain a `std::string("0.5")` argument
/// carries, then reading the digit text through llvm::APFloat's own
/// correctly-rounded decimal conversion ([string.conversions]'s
/// converted value is a compile-time fact when the text is). Declines
/// for a non-literal argument or text APFloat does not consume whole.
std::optional<double> stodLiteralTextValue(const clang::Expr *Arg) {
  const clang::Expr *Cursor = Arg->IgnoreParenImpCasts();
  for (int Steps = 0; Steps < 8; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Cursor)) {
      Cursor = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Materialize =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Cursor)) {
      Cursor = Materialize->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Bind = clang::dyn_cast<clang::CXXBindTemporaryExpr>(Cursor)) {
      Cursor = Bind->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *FunctionalCast =
            clang::dyn_cast<clang::CXXFunctionalCastExpr>(Cursor)) {
      Cursor = FunctionalCast->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor);
        Construct && Construct->getNumArgs() == 1) {
      Cursor = Construct->getArg(0)->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Cursor);
  if (!Literal || !Literal->isOrdinary())
    return std::nullopt;
  llvm::StringRef Text = Literal->getString();
  if (Text.empty())
    return std::nullopt;
  // Only the plain decimal shapes this fixture spells: optional sign,
  // digits, optional single '.', digits. stod's own leading-whitespace,
  // hexadecimal, and exponent handling are not read here.
  llvm::StringRef Body = Text;
  Body.consume_front("-");
  Body.consume_front("+");
  if (Body.empty())
    return std::nullopt;
  int Dots = 0;
  for (char C : Body) {
    if (C == '.') {
      if (++Dots > 1)
        return std::nullopt;
      continue;
    }
    if (C < '0' || C > '9')
      return std::nullopt;
  }
  llvm::APFloat Value(llvm::APFloat::IEEEdouble());
  if (llvm::Expected<llvm::APFloatBase::opStatus> Status = Value.convertFromString(
          Text, llvm::APFloat::rmNearestTiesToEven)) {
    (void)*Status;
    return Value.convertToDouble();
  } else {
    llvm::consumeError(Status.takeError());
    return std::nullopt;
  }
}

/// The full binary64 sort as a set: every finite value, both infinities,
/// and NaN.
FloatSet fullFloatSortSet() {
  FloatSet Set;
  Set.HasFinite = true;
  Set.Window = FloatWindow{-std::numeric_limits<double>::max(),
                           std::numeric_limits<double>::max()};
  Set.PlusInfinity = true;
  Set.MinusInfinity = true;
  Set.NaN = true;
  return Set;
}

/// The set holding every value either operand set holds — the image of a
/// `?:` whose result is one of its two arms ([expr.cond]) and nothing
/// says which. The finite parts join by hull; the three non-finite
/// members join by OR; and an EXACT member list survives only when BOTH
/// sides carry one, since a hull joined with a member list no longer
/// names its members.
FloatSet unionFloatSets(const FloatSet &A, const FloatSet &B) {
  FloatSet Out;
  Out.PlusInfinity = A.PlusInfinity || B.PlusInfinity;
  Out.MinusInfinity = A.MinusInfinity || B.MinusInfinity;
  Out.NaN = A.NaN || B.NaN;
  Out.HasFinite = A.HasFinite || B.HasFinite;
  if (A.HasFinite && B.HasFinite) {
    Out.Window = FloatWindow{std::min(A.Window.Lo, B.Window.Lo),
                             std::max(A.Window.Hi, B.Window.Hi)};
  } else if (A.HasFinite) {
    Out.Window = A.Window;
  } else if (B.HasFinite) {
    Out.Window = B.Window;
  }
  if (A.HasFinite && B.HasFinite && A.Exact && B.Exact) {
    std::vector<double> Members = *A.Exact;
    Members.insert(Members.end(), B.Exact->begin(), B.Exact->end());
    std::sort(Members.begin(), Members.end());
    Members.erase(std::unique(Members.begin(), Members.end()), Members.end());
    Out.Exact = std::move(Members);
  }
  return Out;
}

/// The two bounds a `std::uniform_real_distribution<double>` is
/// constructed with, when both are compile-time-constant literals.
/// [rand.dist.uni.real] pins the draw to [a, b).
std::optional<FloatWindow>
uniformRealBounds(clang::ASTContext &Context, const clang::Expr *Receiver);

} // namespace

namespace {

/// The transfer ladder itself, carrying the Site's own body and guards.
class FloatLadder {
public:
  FloatLadder(clang::ASTContext &Context, const ConstructionSite &Site)
      : Context(Context), Site(Site) {
    for (const GuardFact &Fact : Site.EnclosingConditions)
      if (Fact.Truth)
        TrueConditions.push_back(Fact.Cond);
  }

  std::optional<FloatSet> read(const clang::Expr *Root, int Depth) {
    if (Depth > 8 || !Root)
      return std::nullopt;
    const clang::Expr *E = Root->IgnoreParenImpCasts();

    // A bare PARAMETER read at the ladder's own root is not this unit's
    // to answer: that position belongs to the guard-family composition
    // (FloatGuards.h), which states the equality, membership, truthiness,
    // and sort-predicate facts this ladder has no member for. The ladder
    // answers a value BUILT from other values; it reads a parameter only
    // as an operand inside one, where the ordering guards are the whole
    // available claim.
    if (Depth == 0)
      if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E))
        if (clang::isa<clang::ParmVarDecl>(Ref->getDecl()))
          return std::nullopt;

    // Any expression clang folds to a compile-time constant is that one
    // value exactly ([expr.const]) — a floating literal, a constexpr
    // chain, std::numeric_limits<double>::max(), and an INTEGER literal
    // standing in a floating operand position (`x * 2` spells its
    // multiplier as a bare `2`, whose own type is int; the implicit
    // integer-to-floating conversion the usual arithmetic conversions
    // insert is exactly what IgnoreParenImpCasts stripped on the way in,
    // so the fold is asked of the UNSTRIPPED expression, which still
    // carries it). Asked of clang rather than re-derived, the same way
    // LocalWindow.cpp's own integer constant arm asks EvaluateAsInt.
    for (const clang::Expr *Candidate : {Root, E}) {
      if (Candidate->isValueDependent())
        continue;
      if (!Candidate->getType()->isFloatingType() &&
          !Candidate->getType()->isIntegerType())
        continue;
      clang::Expr::EvalResult Folded;
      if (!Candidate->EvaluateAsRValue(Folded, Context))
        continue;
      if (Folded.Val.isInt()) {
        // An exact integer constant standing where a double is wanted:
        // every value the corpus spells fits far inside binary64's
        // 53-bit mantissa, so the conversion is exact ([conv.fpint]'s
        // inverse direction).
        double Point = static_cast<double>(Folded.Val.getInt().getExtValue());
        return finiteFloatSet(FloatWindow{Point, Point});
      }
      if (!Folded.Val.isFloat())
        continue;
      const llvm::APFloat &Value = Folded.Val.getFloat();
      FloatSet Out;
      if (Value.isNaN()) {
        Out.HasFinite = false;
        Out.NaN = true;
        return Out;
      }
      if (Value.isInfinity()) {
        Out.HasFinite = false;
        if (Value.isNegative())
          Out.MinusInfinity = true;
        else
          Out.PlusInfinity = true;
        return Out;
      }
      bool LosesInfo = false;
      llvm::APFloat AsDouble = Value;
      AsDouble.convert(llvm::APFloat::IEEEdouble(),
                       llvm::APFloat::rmNearestTiesToEven, &LosesInfo);
      double Point = AsDouble.convertToDouble();
      return finiteFloatSet(FloatWindow{Point, Point});
    }

    if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(E))
      if (std::optional<FloatSet> Arith = readArithmetic(Bin, Depth))
        return Arith;

    if (const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(
            Root->IgnoreParens()))
      if (std::optional<FloatSet> Converted = readCast(Cast, Depth))
        return Converted;

    // An INTEGER-typed expression flowing into a double-declared
    // position: the integer axis derives the window, and every value it
    // can name is exactly representable in binary64 ([conv.fpint]'s
    // inverse — an int32 magnitude sits far inside the 53-bit mantissa),
    // so the window and any exact member list cross unchanged.
    // `static_cast<int>(b)` over a bool is the shape — the destination
    // of the WRITTEN cast is int, so readCast above (which answers only
    // for a float-target cast) declines, and without this arm an
    // integer-valued expression reaching a Unit-declared field was read
    // by nothing at all.
    if (Depth == 0 && E->getType()->isIntegerType()) {
      TransferredImage Integer = computeTransferred(Context, Site, Root);
      if (Integer.Window && Integer.Window->Lo <= Integer.Window->Hi) {
        FloatSet Out = finiteFloatSet(
            FloatWindow{static_cast<double>(Integer.Window->Lo),
                        static_cast<double>(Integer.Window->Hi)});
        if (Integer.Window->Exact) {
          std::vector<double> Members;
          for (int64_t Member : *Integer.Window->Exact)
            Members.push_back(static_cast<double>(Member));
          Out.Exact = std::move(Members);
        }
        return Out;
      }
    }

    // `cond ? a : b` — [expr.cond] makes the result one of the two
    // operands and says nothing further about which, so the value set is
    // the UNION of the two arms' own sets. That holds however the
    // condition is spelled, which is what lets `(it == v.end()) ? 1.0 :
    // 0.0` answer {0.0, 1.0} without reading the comparison at all: both
    // arms are literals, so the union is those two points exactly.
    if (const auto *Ternary = clang::dyn_cast<clang::ConditionalOperator>(E)) {
      std::optional<FloatSet> Then = read(Ternary->getTrueExpr(), Depth + 1);
      std::optional<FloatSet> Else = read(Ternary->getFalseExpr(), Depth + 1);
      if (Then && Else)
        return unionFloatSets(*Then, *Else);
      return std::nullopt;
    }

    // An ELEMENT READ over a float sequence — `v[0]` on a
    // `std::vector<double>`. What one position holds is stated by the
    // container's own braced construction and by whatever statement wrote
    // it, exactly as it is on the integer axis; the integer axis's own
    // reader carries a SignedWindow and so cannot answer a double, which
    // is why this axis needs its own. Without it `std::vector<double> v{5.0,
    // 9.0}; std::fill(v.begin(), v.end(), 0.0); v[0]` — a construction and
    // a write that between them pin the value to exactly {0.0} — derived
    // nothing at all.
    if (std::optional<FloatSet> Element = readFloatElement(E, Depth))
      return Element;

    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(E))
      if (std::optional<FloatSet> Seeded = readCall(Call, Depth))
        return Seeded;

    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
      if (const auto *Param =
              clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl())) {
        if (!isBinaryFloatType(Param->getType()))
          return std::nullopt;
        if (std::optional<FloatWindow> Guarded =
                guardedFloatParamWindow(Param, TrueConditions))
          return finiteFloatSet(*Guarded);
        return fullFloatSortSet();
      }
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        return readLocal(*Var, Depth);
    }

    return std::nullopt;
  }

private:
  /// One ELEMENT READ over a float sequence — `v[K]`, `v.at(K)`,
  /// `v.front()`, `v.back()` on a `std::vector<double>` or
  /// `std::array<double, N>`.
  ///
  /// What that position holds is stated in two places, and this reads
  /// them in the order a later fact wins over an earlier one:
  ///
  ///   - A whole-range `std::fill` before the read assigns its value "to
  ///     every iterator in the range" ([alg.fill]), so afterwards EVERY
  ///     position holds exactly that one value, whatever the construction
  ///     had put there. Read first: a fill is the later fact.
  ///   - Otherwise the container's own braced construction states each
  ///     position ([dcl.init.list] initializes the elements in order), so
  ///     a literal index names one element and any other index names the
  ///     union of the ones it can reach.
  ///
  /// Declines — rather than falling back to the element type's own sort —
  /// whenever anything else can have written the container before the
  /// read, since the type's range is not a set the program proved and
  /// refusing a value against it is a wrong answer.
  std::optional<FloatSet> readFloatElement(const clang::Expr *E, int Depth) {
    if (!Site.Body || !isBinaryFloatType(E->getType()))
      return std::nullopt;
    SequenceElementRead Read = sequenceElementTarget(E);
    const clang::Expr *Receiver = nullptr;
    std::optional<int64_t> Index;
    if (Read.Container && !Read.Field) {
      Index = Read.Index;
    } else {
      // `v.front()` / `v.back()` name a position without spelling an
      // index; sequenceElementTarget reads only the spelled forms.
      const auto *MemberCall =
          clang::dyn_cast<clang::CXXMemberCallExpr>(E->IgnoreParenCasts());
      if (!MemberCall || MemberCall->getNumArgs() != 0)
        return std::nullopt;
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      llvm::StringRef Name = Method ? simpleName(Method) : llvm::StringRef();
      if (Name != "front" && Name != "back")
        return std::nullopt;
      Receiver = MemberCall->getImplicitObjectArgument();
    }

    const clang::VarDecl *Container = nullptr;
    if (Read.Container)
      Container = clang::dyn_cast<clang::VarDecl>(Read.Container);
    else if (Receiver)
      if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
              Receiver->IgnoreParenImpCasts()))
        Container = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Container || !Container->isLocalVarDecl() || !Container->hasInit())
      return std::nullopt;

    const clang::SourceManager &SM =
        Container->getASTContext().getSourceManager();
    const clang::SourceLocation UseLoc = E->getBeginLoc();

    // A whole-range fill states every position outright ([alg.fill]), and
    // it is the later fact, so it answers ahead of the construction.
    if (const clang::Expr *Filled =
            wholeRangeFillValue(*Container, UseLoc, SM)) {
      if (std::optional<FloatSet> Value =
              read(Filled->IgnoreParenImpCasts(), Depth + 1))
        return Value;
      return std::nullopt;
    }

    // No fill: the construction is the only statement about the contents,
    // and only while nothing has written the container since.
    if (sequenceWrittenBefore(*Site.Body, *Container, UseLoc, SM))
      return std::nullopt;
    const clang::InitListExpr *List =
        sequenceBracedElements(Container->getInit());
    if (!List || List->getNumInits() == 0)
      return std::nullopt;
    const int64_t Length = static_cast<int64_t>(List->getNumInits());

    // Which positions the read can name. A spelled literal index names
    // one; front() and back() name the ends.
    int64_t At = 0;
    if (Index) {
      if (*Index < 0 || *Index >= Length)
        return std::nullopt;
      At = *Index;
    } else {
      const auto *MemberCall =
          clang::dyn_cast<clang::CXXMemberCallExpr>(E->IgnoreParenCasts());
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      At = simpleName(Method) == "front" ? 0 : Length - 1;
    }
    return read(List->getInit(static_cast<unsigned>(At))->IgnoreParenImpCasts(),
                Depth + 1);
  }

  /// The VALUE a whole-range `std::fill` (or `std::ranges::fill`) before
  /// UseLoc assigned to every position of Container, or nullptr when
  /// there is no such fill or when a later statement disturbed what it
  /// left. [alg.fill] states the effect as assigning that value through
  /// every iterator in the range.
  const clang::Expr *wholeRangeFillValue(const clang::VarDecl &Container,
                                         clang::SourceLocation UseLoc,
                                         const clang::SourceManager &SM) {
    const clang::CallExpr *LastFill = nullptr;
    clang::SourceLocation LastLoc;
    std::function<void(const clang::Stmt *)> walk =
        [&](const clang::Stmt *S) {
          if (!S)
            return;
          if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
              SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
            return;
          if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
            if (algorithmCalleeName(Call) == "fill") {
              const unsigned Args = algorithmArgCount(Call);
              bool WholeRange = false;
              auto endpoint = [&](const clang::Expr *Arg,
                                  llvm::StringRef Wanted) {
                const auto *Member = Arg ? clang::dyn_cast<clang::CXXMemberCallExpr>(
                                               Arg->IgnoreParenImpCasts())
                                         : nullptr;
                if (!Member || Member->getNumArgs() != 0)
                  return false;
                const clang::CXXMethodDecl *M = Member->getMethodDecl();
                if (!M || simpleName(M) != Wanted)
                  return false;
                const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                    Member->getImplicitObjectArgument()->IgnoreParenImpCasts());
                return Ref && Ref->getDecl() == &Container;
              };
              if (Args == 3) {
                WholeRange = endpoint(algorithmArg(Call, 0), "begin") &&
                             endpoint(algorithmArg(Call, 1), "end");
              } else if (Args == 2) {
                const clang::Expr *Range = algorithmArg(Call, 0);
                const auto *Ref =
                    Range ? clang::dyn_cast<clang::DeclRefExpr>(
                                Range->IgnoreParenImpCasts())
                          : nullptr;
                WholeRange = Ref && Ref->getDecl() == &Container;
              }
              if (WholeRange &&
                  (!LastLoc.isValid() ||
                   SM.isBeforeInTranslationUnit(LastLoc, Call->getBeginLoc()))) {
                LastFill = Call;
                LastLoc = Call->getBeginLoc();
              }
            }
          }
          for (const clang::Stmt *Child : S->children())
            walk(Child);
        };
    walk(Site.Body);
    if (!LastFill)
      return nullptr;
    // Anything writing the container AFTER the fill takes the contents
    // away again. A permutation is exempt: reordering a range whose every
    // element is one value leaves that same value everywhere.
    bool Disturbed = false;
    std::function<void(const clang::Stmt *)> scan = [&](const clang::Stmt *S) {
      if (!S || Disturbed)
        return;
      if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
          SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
        return;
      if (S != LastFill && S->getBeginLoc().isValid() && LastLoc.isValid() &&
          SM.isBeforeInTranslationUnit(LastLoc, S->getBeginLoc())) {
        auto names = [&](const clang::Expr *X) {
          const auto *Ref =
              clang::dyn_cast<clang::DeclRefExpr>(X->IgnoreParenImpCasts());
          return Ref && Ref->getDecl() == &Container;
        };
        if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
          const llvm::StringRef Algorithm = algorithmCalleeName(Call);
          // A bare `v[i]` READ leaves the fill exactly as it stands.
          // [sequence.reqmts] gives `operator[](n)` a reference to the
          // n-th element, and taking that reference stores nothing — but
          // the read is spelled as a CXXOperatorCallExpr, which IS-A
          // CallExpr, so without this test the very read being derived
          // named the container here and disqualified its own fill:
          // `std::fill(v.begin(), v.end(), 0.0); double element = v[0];`
          // lost the {0.0} [alg.fill] states. The WRITE spelling is an
          // assignment over that subscript, read by the arm below.
          const auto *AsOperator =
              clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
          const bool SubscriptRead =
              AsOperator && AsOperator->getOperator() == clang::OO_Subscript &&
              AsOperator->getNumArgs() == 2;
          if (!SubscriptRead && !isReadOnlyAlgorithm(Algorithm) &&
              !isPermutingAlgorithm(Algorithm)) {
            for (const clang::Expr *Arg : Call->arguments()) {
              const clang::Expr *Peeled = Arg->IgnoreParenImpCasts();
              if (names(Peeled))
                Disturbed = true;
              if (const auto *Iter =
                      clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled))
                if (names(Iter->getImplicitObjectArgument()))
                  Disturbed = true;
            }
          }
          // A class-typed element's `v[i] = x` is an `operator=` CALL
          // whose first argument is the subscript — the BinaryOperator
          // arm below never sees it, so it is counted here.
          if (AsOperator && AsOperator->getOperator() == clang::OO_Equal &&
              AsOperator->getNumArgs() == 2) {
            if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(
                    AsOperator->getArg(0)->IgnoreParenImpCasts());
                Sub && Sub->getOperator() == clang::OO_Subscript &&
                Sub->getNumArgs() == 2 && names(Sub->getArg(0)))
              Disturbed = true;
          }
        }
        if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
          const clang::CXXMethodDecl *M = Member->getMethodDecl();
          if (M && names(Member->getImplicitObjectArgument()) &&
              !isConstSequenceReader(simpleName(M)))
            Disturbed = true;
        }
        if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
            Assign && Assign->isAssignmentOp()) {
          const clang::Expr *LHS = Assign->getLHS()->IgnoreParenImpCasts();
          if (const auto *Sub =
                  clang::dyn_cast<clang::CXXOperatorCallExpr>(LHS);
              Sub && Sub->getOperator() == clang::OO_Subscript &&
              Sub->getNumArgs() == 2 && names(Sub->getArg(0)))
            Disturbed = true;
        }
      }
      for (const clang::Stmt *Child : S->children())
        scan(Child);
    };
    scan(Site.Body);
    if (Disturbed)
      return nullptr;
    const clang::Expr *Value =
        algorithmArg(LastFill, algorithmArgCount(LastFill) - 1);
    return Value;
  }

  std::optional<FloatSet> readLocal(const clang::VarDecl &Var, int Depth) {
    if (!Var.isLocalVarDecl() || !isBinaryFloatType(Var.getType()) ||
        !Var.hasInit() || !Site.Body)
      return std::nullopt;
    if (!isSingleAssignmentLocal(Var, *Site.Body))
      return std::nullopt;
    if (localNamedInAnyCondition(Var, Site.EnclosingConditions))
      return std::nullopt;
    std::optional<FloatSet> Init =
        read(Var.getInit()->IgnoreParenImpCasts(), Depth + 1);
    if (!Init)
      return std::nullopt;
    // A `float`-declared local holds the binary32 rounding of whatever
    // its initializer produced ([conv.double]) — the same widening the
    // explicit double → float cast below applies.
    if (Init->HasFinite && isSingleFloatType(Var.getType()))
      Init->Window = widenToBinary32(Init->Window);
    return Init;
  }

  std::optional<FloatSet> readArithmetic(const clang::BinaryOperator *Bin,
                                         int Depth) {
    clang::BinaryOperatorKind Op = Bin->getOpcode();
    if (Op != clang::BO_Add && Op != clang::BO_Sub && Op != clang::BO_Mul &&
        Op != clang::BO_Div)
      return std::nullopt;
    if (!isBinaryFloatType(Bin->getType()))
      return std::nullopt;
    std::optional<FloatSet> LHS = read(Bin->getLHS(), Depth + 1);
    std::optional<FloatSet> RHS = read(Bin->getRHS(), Depth + 1);
    if (!LHS || !RHS)
      return std::nullopt;
    // A non-finite operand member propagates through every one of these
    // operators as a non-finite result member; this unit reads only the
    // finite-operand case and declines the rest rather than approximate
    // the +inf + -inf = NaN table it has not built.
    if (!LHS->onlyFinite() || !RHS->onlyFinite())
      return std::nullopt;
    const FloatWindow &A = LHS->Window;
    const FloatWindow &B = RHS->Window;

    if (Op != clang::BO_Div)
      return binaryImage(A, B, Op);

    // Division ([expr.mul] over an IEC 60559 double). A divisor set that
    // excludes zero gives the ordinary four-corner quotient. One that
    // admits zero gives the non-finite members the standard names: a
    // positive dividend over +0 is +inf and over -0 is -inf, a negative
    // dividend flips both, and 0 / 0 is NaN. The sign of the zero
    // divisor is not known from a window, so BOTH infinities are
    // members whenever the dividend can be nonzero.
    if (!admitsZero(B))
      return binaryImage(A, B, Op);
    FloatSet Out;
    Out.HasFinite = false;
    bool DividendCanBeNonzero = A.Lo != 0.0 || A.Hi != 0.0;
    if (DividendCanBeNonzero) {
      // Which infinity, when both the dividend's sign and the divisor
      // zero's sign are known. A window whose two endpoints are the same
      // zero carries that zero's SIGN BIT in the endpoint itself
      // (std::signbit tells −0.0 from +0.0, which `==` cannot), and
      // [expr.mul] over IEC 60559 gives the quotient the XOR of the two
      // signs: 1 / +0 is +∞, 1 / −0 is −∞, −1 / +0 is −∞.
      bool DivisorIsOneZero = B.Lo == 0.0 && B.Hi == 0.0 &&
                              std::signbit(B.Lo) == std::signbit(B.Hi);
      bool DividendAllPositive = A.Lo > 0.0;
      bool DividendAllNegative = A.Hi < 0.0;
      if (DivisorIsOneZero && (DividendAllPositive || DividendAllNegative)) {
        bool Negative = std::signbit(B.Lo) != DividendAllNegative;
        if (Negative)
          Out.MinusInfinity = true;
        else
          Out.PlusInfinity = true;
      } else {
        Out.PlusInfinity = true;
        Out.MinusInfinity = true;
      }
    }
    if (admitsZero(A))
      Out.NaN = true;
    // A divisor window that admits zero but is not ONLY zero still holds
    // nonzero divisors, whose quotients are finite — the finite part is
    // unbounded in that case and this unit does not enclose it, so the
    // set stays the non-finite members plus the whole finite sort.
    if (B.Lo != 0.0 || B.Hi != 0.0) {
      Out.HasFinite = true;
      Out.Window = FloatWindow{-std::numeric_limits<double>::max(),
                               std::numeric_limits<double>::max()};
    }
    return Out;
  }

  std::optional<FloatSet> readCast(const clang::ExplicitCastExpr *Cast,
                                   int Depth) {
    clang::QualType Target = Cast->getType();
    if (!isBinaryFloatType(Target))
      return std::nullopt;
    // The operand is read past any implicit conversion clang inserted
    // INSIDE the explicit cast: a `static_cast<double>(n)` over an int
    // carries an IntegralToFloating ImplicitCastExpr as its own
    // subexpression, whose type is already `double`, so a test against
    // getSubExpr()'s type alone never sees the integer source.
    const clang::Expr *Source = Cast->getSubExpr()->IgnoreParenImpCasts();

    // An integer source ([conv.integral] → [conv.fpint]'s inverse: every
    // int32 value is exactly representable in binary64, far inside the
    // 53-bit mantissa) carries the integer axis's own derived window
    // across unchanged.
    if (Source->getType()->isIntegerType()) {
      TransferredImage Integer =
          computeTransferred(Context, Site, Source->IgnoreParenImpCasts());
      std::optional<SignedWindow> Window = Integer.Window;
      if (!Window) {
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                Source->IgnoreParenImpCasts()))
          if (const auto *Param =
                  clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl())) {
            std::optional<SignedWindow> Declared =
                signedIntegerWindow(Context, Param->getType());
            if (Declared) {
              for (const clang::Expr *Cond : TrueConditions)
                narrowWindowByCondition(Cond, Param, *Declared);
              Window = Declared;
            }
          }
      }
      if (!Window || Window->Lo > Window->Hi)
        return std::nullopt;
      FloatSet Out = finiteFloatSet(
          FloatWindow{static_cast<double>(Window->Lo),
                      static_cast<double>(Window->Hi)});
      // An exact member list the integer axis proved crosses this
      // conversion member by member: every int32 magnitude is
      // representable in binary64 exactly ([conv.fpint]'s inverse), so
      // the list stays the same list. Without this the scatter arrives
      // as its hull and the diagnostic names a set the row did not
      // claim.
      if (Window->Exact) {
        std::vector<double> Members;
        for (int64_t Member : *Window->Exact)
          Members.push_back(static_cast<double>(Member));
        Out.Exact = std::move(Members);
      }
      if (isSingleFloatType(Target)) {
        Out.Window = widenToBinary32(Out.Window);
        Out.Exact = std::nullopt;
      }
      return Out;
    }

    if (!isBinaryFloatType(Source->getType()))
      return std::nullopt;
    std::optional<FloatSet> Inner = read(Source, Depth + 1);
    if (!Inner)
      return std::nullopt;
    // Narrowing to binary32 rounds ([conv.double]); widening back to
    // binary64 is exact, so the round trip's enclosure is the widened
    // window and nothing more.
    if (Inner->HasFinite && isSingleFloatType(Target))
      Inner->Window = widenToBinary32(Inner->Window);
    return Inner;
  }

  std::optional<FloatSet> readCall(const clang::CallExpr *Call, int Depth) {
    // A uniform_real_distribution's own `dist(gen)` draw
    // ([rand.dist.uni.real]: the values are distributed over [a, b)).
    if (const auto *MemberCall =
            clang::dyn_cast<clang::CXXOperatorCallExpr>(Call)) {
      if (MemberCall->getOperator() == clang::OO_Call &&
          MemberCall->getNumArgs() >= 1)
        if (std::optional<FloatWindow> Bounds =
                uniformRealBounds(Context, MemberCall->getArg(0)))
          return finiteFloatSet(*Bounds);
    }
    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(Call))
      if (std::optional<FloatWindow> Bounds = uniformRealBounds(
              Context, MemberCall->getImplicitObjectArgument()))
        return finiteFloatSet(*Bounds);

    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!Callee)
      return std::nullopt;

    // `std::nan("")` / `std::nanf` / `std::nanl` ([c.math.fpclass]: the
    // call returns a quiet NaN). The set is exactly {NaN} — no finite
    // member at all — which is what lets a NaN predicate over it read
    // {true} rather than the whole boolean sort.
    if (Callee->getIdentifier()) {
      llvm::StringRef Name = Callee->getIdentifier()->getName();
      if (Name == "nan" || Name == "nanf" || Name == "nanl") {
        FloatSet Out;
        Out.HasFinite = false;
        Out.NaN = true;
        return Out;
      }
    }

    // `std::stod(<text>)` ([string.conversions]): compile-time-constant
    // literal text converts to its own exact double; any other text is
    // the full binary64 sort, since the clause names no narrower image
    // for it. The failure arm is the language's own throw, the effect
    // rows' business rather than this set's.
    if (Callee->getQualifiedNameAsString() == "std::stod" &&
        Call->getNumArgs() >= 1) {
      if (std::optional<double> Exact = stodLiteralTextValue(Call->getArg(0)))
        return finiteFloatSet(FloatWindow{*Exact, *Exact});
      // Text that can begin no number converts nothing, so the call
      // always throws and no value flows out of it — the empty set, not
      // the full sort. A judgment against an empty set has nothing to
      // refuse.
      if (stodLiteralTextAlwaysThrows(Call->getArg(0))) {
        FloatSet Empty;
        Empty.HasFinite = false;
        return Empty;
      }
      return fullFloatSortSet();
    }

    // A recognized <cmath> call's own image, read through MathSuite's
    // own reader rather than duplicated here.
    // Seam is null here: transferFloat carries no kernel seam of its own
    // yet, so the approximated families mathCallImage asks the kernel for
    // decline, and the spec-pinned ones still answer.
    std::vector<const clang::Expr *> Conditions = TrueConditions;
    if (std::optional<FloatImage> Image =
            mathCallImage(Context, /*Seam=*/nullptr, Site.Body, Call,
                          Conditions)) {
      FloatSet Out;
      Out.HasFinite = !Image->NaNOnly;
      Out.Window = Image->Window;
      Out.NaN = Image->NaNOnly || Image->AdmitsNaN;
      return Out;
    }

    // Every other call declines here rather than falling back to the full
    // sort. A <cmath> name whose image needs a kernel seam reaches this
    // point with nothing derived — and this ladder carries no seam — so
    // answering "the whole sort" would refuse a value the seam-carrying
    // arms above this one determine exactly. The arms below the ladder in
    // Float.cpp read an unmodeled call's own return sort where that is
    // the honest answer.
    (void)Depth;
    return std::nullopt;
  }

  clang::ASTContext &Context;
  const ConstructionSite &Site;
  std::vector<const clang::Expr *> TrueConditions;
};

} // namespace

namespace {

std::optional<FloatWindow>
uniformRealBounds(clang::ASTContext &Context, const clang::Expr *Receiver) {
  const clang::Expr *Peeled = Receiver->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled);
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->hasInit())
    return std::nullopt;
  const clang::CXXRecordDecl *Record = Var->getType()->getAsCXXRecordDecl();
  if (!Record || simpleName(Record) != "uniform_real_distribution")
    return std::nullopt;
  const auto *Construct =
      clang::dyn_cast<clang::CXXConstructExpr>(Var->getInit()->IgnoreImplicit());
  if (!Construct)
    return std::nullopt;
  // The default construction is [0, 1) ([rand.dist.uni.real]'s own
  // defaulted a = 0, b = 1); a two-argument construction reads both
  // bounds as compile-time constants.
  if (Construct->getNumArgs() == 0)
    return FloatWindow{0.0, 1.0};
  if (Construct->getNumArgs() < 2)
    return std::nullopt;
  auto constantOf = [&](const clang::Expr *E) -> std::optional<double> {
    clang::Expr::EvalResult Folded;
    if (E->isValueDependent() || !E->EvaluateAsRValue(Folded, Context))
      return std::nullopt;
    if (Folded.Val.isFloat()) {
      llvm::APFloat Value = Folded.Val.getFloat();
      if (!Value.isFinite())
        return std::nullopt;
      bool LosesInfo = false;
      Value.convert(llvm::APFloat::IEEEdouble(),
                    llvm::APFloat::rmNearestTiesToEven, &LosesInfo);
      return Value.convertToDouble();
    }
    if (Folded.Val.isInt())
      return static_cast<double>(Folded.Val.getInt().getExtValue());
    return std::nullopt;
  };
  std::optional<double> Lo = constantOf(Construct->getArg(0));
  std::optional<double> Hi = constantOf(Construct->getArg(1));
  if (!Lo || !Hi || *Lo > *Hi)
    return std::nullopt;
  return FloatWindow{*Lo, *Hi};
}

} // namespace

std::optional<FloatSet> transferFloat(clang::ASTContext &Context,
                                      const ConstructionSite &Site,
                                      const clang::Expr *Root) {
  FloatLadder Ladder(Context, Site);
  return Ladder.read(Root, /*Depth=*/0);
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
