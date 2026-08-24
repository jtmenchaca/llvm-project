//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "ChronoDurationWindow.h"
#include "DeclNames.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <limits>
#include <optional>
#include <string>
#include <utility>

namespace clang::tidy::refined {

namespace {

/// True when Then unconditionally leaves the function — a bare
/// `return`, or a compound block whose OWN LAST statement is a return
/// (any number of statements before it may run first). The same
/// early-return shape GuardedDivide.cpp's/OptionalNarrowing.cpp's own
/// thenAlwaysReturns reads, duplicated here rather than exposed from
/// either (neither file's own header shares it, and every other
/// duplicate site in this codebase — GuardedDivide.cpp,
/// NullDereference.cpp, OptionalNarrowing.cpp, LoopWalk.cpp — takes the
/// identical three-line duplication rather than add a cross-file
/// dependency for it).
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then))
    return !Compound->body_empty() &&
           clang::isa<clang::ReturnStmt>(*Compound->body_rbegin());
  return false;
}

/// True when T's own canonical spelling names std::chrono::duration
/// (every named alias — seconds, milliseconds, ... — is this same
/// template, so the string-based check StringIndexBounds.cpp already
/// uses for std::string reads every alias identically once the
/// canonical type is spelled out).
bool isChronoDuration(clang::QualType T) {
  return T.getCanonicalType().getUnqualifiedType().getAsString().find(
             "duration<") != std::string::npos;
}

/// A duration expression's own window, read in ITS OWN Rep count at
/// ITS OWN Period (Num/Den — [time.duration]'s own `rep_` is a count
/// of Period-sized ticks). Window is the derived [Lo, Hi] on that
/// count; Num/Den is the Period ratio the window rides on, needed to
/// convert into a different duration's Period ([time.duration.cast]'s
/// own CF::num/CF::den ratio) when this source feeds a duration_cast,
/// an operator+, or a comparison against a differently-scaled operand.
struct DurationWindow {
  SignedWindow Window;
  int64_t Num;
  int64_t Den;
};

/// Peels a `CXXFunctionalCastExpr` — the node `std::chrono::seconds(3)`
/// lowers as ([expr.type.conv]'s own functional-cast-notation
/// construction of a class type), which IgnoreParenImpCasts does NOT
/// strip (it is an explicit cast node, the same fact ChronoCalendar.cpp
/// documents at its own sys_days{ymd} peel and BinaryDataWindow.h's own
/// std::byte{N} peel) — from a candidate expression, one layer, before
/// any further classification. Mirrors ChronoCalendar.cpp's own
/// identical peel (its recognizeLiteralYmd's FunctionalCast check)
/// rather than inventing a second reading of the same AST shape.
const clang::Expr *peelFunctionalCast(const clang::Expr *E) {
  if (const auto *FunctionalCast =
          clang::dyn_cast<clang::CXXFunctionalCastExpr>(E))
    return FunctionalCast->getSubExpr()->IgnoreParenImpCasts();
  return E;
}

/// The Period ratio (Num, Den) a `std::chrono::duration<Rep, Period>`
/// canonical type carries, read off the SAME ClassTemplateSpecializationDecl
/// resolution IsoDatetimeOutput.cpp's own argumentGranularity performs
/// for a duration nested inside a time_point's own template arguments
/// — here read one level shallower, straight off DurationType itself
/// (this unit's own recognized shape is the duration directly, never
/// wrapped in a time_point). std::nullopt when DurationType is not (or
/// its canonical form does not resolve to) a duration specialization
/// with a ratio<Num[,Den]> Period argument — the same "read straight
/// off the standard's own stated bounds" floor this file's header doc
/// draws, never a name-based guess at an alias's own ratio.
std::optional<std::pair<int64_t, int64_t>>
durationPeriodRatio(clang::QualType DurationType) {
  clang::QualType Canonical = DurationType.getCanonicalType();
  const auto *Record = Canonical->getAsCXXRecordDecl();
  if (!Record || Record->getName() != "duration")
    return std::nullopt;
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization)
    return std::nullopt;
  const clang::TemplateArgumentList &Args = Specialization->getTemplateArgs();
  if (Args.size() != 2 || Args[1].getKind() != clang::TemplateArgument::Type)
    return std::nullopt;
  const clang::CXXRecordDecl *PeriodRecord =
      Args[1].getAsType().getCanonicalType()->getAsCXXRecordDecl();
  if (!PeriodRecord || PeriodRecord->getName() != "ratio")
    return std::nullopt;
  const auto *PeriodSpecialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(PeriodRecord);
  if (!PeriodSpecialization)
    return std::nullopt;
  const clang::TemplateArgumentList &RatioArgs =
      PeriodSpecialization->getTemplateArgs();
  if (RatioArgs.size() < 1 ||
      RatioArgs[0].getKind() != clang::TemplateArgument::Integral)
    return std::nullopt;
  int64_t Num = RatioArgs[0].getAsIntegral().getExtValue();
  int64_t Den = 1;
  if (RatioArgs.size() >= 2 &&
      RatioArgs[1].getKind() == clang::TemplateArgument::Integral)
    Den = RatioArgs[1].getAsIntegral().getExtValue();
  if (Den == 0)
    return std::nullopt;
  return std::make_pair(Num, Den);
}

/// Scales Window (a count at Period FromNum/FromDen) into the count a
/// duration_cast to Period ToNum/ToDen would report, per
/// [time.duration.cast]'s own \returns clause: CF = ratio_divide<From,
/// To>, and the result is d.count() * CF::num / CF::den — carried out
/// in the widest representation and only converted at the final step,
/// per that clause's own trailing note. ratio_divide<From, To> reduces
/// to (FromNum*ToDen) / (FromDen*ToNum); this unit does not reduce the
/// fraction to lowest terms first (the standard's own CF does, via
/// ratio's own gcd-reduction, but the multiply/divide result is
/// identical either way for an INTEGER endpoint scaling, so the reduce
/// step is not needed for the window arithmetic itself). Endpoints
/// scale monotonically (Num/Den are always positive — a Period's own
/// [ratio.general] constraint), so Lo and Hi each scale independently
/// and the ordering is preserved. Returns std::nullopt when the exact
/// integer scaling would not be exact for the window's own endpoints —
/// this unit claims only an EXACT converted window, never a truncated
/// approximation of one (the same "count() returns rep_ exactly, no
/// rounding, no clamping" floor this file's header doc already draws).
std::optional<SignedWindow> scaledWindow(SignedWindow Window, int64_t FromNum,
                                         int64_t FromDen, int64_t ToNum,
                                         int64_t ToDen) {
  // CF::num / CF::den = (FromNum * ToDen) / (FromDen * ToNum).
  __int128 CfNum = static_cast<__int128>(FromNum) * ToDen;
  __int128 CfDen = static_cast<__int128>(FromDen) * ToNum;
  auto Scale = [&](int64_t Value) -> std::optional<int64_t> {
    __int128 Product = static_cast<__int128>(Value) * CfNum;
    if (Product % CfDen != 0)
      return std::nullopt;
    __int128 Result = Product / CfDen;
    if (Result < std::numeric_limits<int64_t>::min() ||
        Result > std::numeric_limits<int64_t>::max())
      return std::nullopt;
    return static_cast<int64_t>(Result);
  };
  std::optional<int64_t> Lo = Scale(Window.Lo);
  std::optional<int64_t> Hi = Scale(Window.Hi);
  if (!Lo || !Hi)
    return std::nullopt;
  return SignedWindow{*Lo, *Hi};
}

/// One RecursiveASTVisitor tracking, per function body, every local
/// `std::chrono::duration` VarDecl's own SOURCE window (a literal
/// construction, a guard-narrowed parameter/local read, a
/// duration_cast, a `*` scaling, or a `+` summation — every shape
/// sourceWindowOf below reads), and reporting each `.count()` call
/// against that window. A duration expression that is never bound to
/// a local (a bare parameter's own `.count()`, `duration_cast<T>(x).
/// count()` chained directly) is read the SAME way, straight off the
/// receiver expression at the `.count()` call site — Windows only
/// caches a local's own already-computed source so repeated `.count()`
/// calls on the same local do not re-walk its initializer each time.
class ChronoDurationCollector
    : public clang::RecursiveASTVisitor<ChronoDurationCollector> {
public:
  ChronoDurationCollector(
      clang::ASTContext &Context, const clang::CompoundStmt *Body,
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Context(Context), Body(Body), Report(Report) {}

  /// The window a duration-typed EXPRESSION contributes, read at
  /// Root's own position (guards dominating UseLoc are read only for
  /// the bare-parameter/bare-local leaf case — every other shape's own
  /// operand recursion carries UseLoc through unchanged, since a
  /// sub-expression of Root sits at the same guarded position Root
  /// does). Declines (returns std::nullopt), naming nothing itself —
  /// callers name the blocking construct once, at the top of the
  /// derivation, not once per failed recursive attempt.
  std::optional<DurationWindow> sourceWindowOf(const clang::Expr *Root,
                                               clang::SourceLocation UseLoc) {
    const clang::Expr *E = peelFunctionalCast(Root->IgnoreParenImpCasts());
    E = peelFunctionalCast(E);

    // A converting construction `duration(literal-or-guarded-operand)`
    // — the SAME single-argument CXXConstructExpr shape a bare literal
    // takes, peeled one layer before classifying what is underneath.
    // The Period ratio is read HERE, off the CONSTRUCT's own duration
    // type, and carried through explicitly — the unwrapped ARGUMENT
    // (an IntegerLiteral, a guarded ParmVarDecl read, ...) has no
    // duration type of its own (`3` is plain `int`) for a later leaf
    // to re-derive the ratio from, so this is the one place the
    // construct's own Period is still in scope.
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E)) {
      if (Construct->getNumArgs() == 1) {
        std::optional<std::pair<int64_t, int64_t>> Ratio =
            durationPeriodRatio(Construct->getType());
        const clang::Expr *Arg =
            peelFunctionalCast(Construct->getArg(0)->IgnoreParenImpCasts());
        // A literal argument reads back exactly ([time.duration.
        // observer]: count() returns rep_) — the singleton window at
        // the CONSTRUCT's own Period, read directly rather than through
        // a recursive call that would lose that Period (the argument
        // itself is a plain scalar, not a duration).
        if (Ratio) {
          if (std::optional<int64_t> Literal = integerLiteralValue(Arg))
            return DurationWindow{SignedWindow{*Literal, *Literal},
                                  Ratio->first, Ratio->second};
          // `std::chrono::seconds(std::stoi(line))` (A13.seed.boundary):
          // std::stoi's own IMAGE is the full int32_t range wherever it
          // returns at all ([string.conversions] — the converted value,
          // throwing when the text holds none, the failure arm being the
          // effect rows' business rather than this window's), the SAME
          // fact WindowNarrowing.cpp's own assignedValueWindow reads for
          // a plain `int n = std::stoi(...)` assignment RHS — duplicated
          // here rather than depended on, this file's own stated
          // "duplicate the small helper" convention (StringMethodWindows.
          // cpp's own literalInitializer comment states the same posture
          // for a different helper). Read at the CONSTRUCT's own Period,
          // exactly like the literal-argument arm just above: std::stoi
          // returns a plain int, not a duration, so there is no operand
          // Period of its own to scale from.
          if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Arg)) {
            const clang::FunctionDecl *Callee = Call->getDirectCallee();
            if (Callee && Callee->getQualifiedNameAsString() == "std::stoi")
              return DurationWindow{SignedWindow{-2147483648LL, 2147483647LL},
                                    Ratio->first, Ratio->second};
          }
        }
        // A duration-typed argument (`milliseconds ms{seconds(1)}`,
        // [time.duration.cons]'s own `template<class Rep2, class
        // Period2> constexpr duration(const duration<Rep2, Period2>&
        // d)` converting constructor): the argument's own window,
        // scaled from ITS OWN Period into the CONSTRUCT's own Ratio —
        // the identical `d.count() * CF::num / CF::den` conversion
        // [time.duration.cast] states for duration_cast, since this
        // constructor's own \effects clause performs the same exact
        // conversion implicitly. Recursing into the argument directly
        // (the old fallback below) would read its window in the
        // ARGUMENT's own Period and silently drop the CONSTRUCT's own
        // target Period — this branch is required so a converting
        // construction from one duration to another is not
        // misclassified as underivable, and is not misreported in the
        // wrong Period either.
        if (Ratio && isChronoDuration(Arg->getType())) {
          std::optional<DurationWindow> Operand = sourceWindowOf(Arg, UseLoc);
          if (Operand) {
            std::optional<SignedWindow> Scaled =
                scaledWindow(Operand->Window, Operand->Num, Operand->Den,
                            Ratio->first, Ratio->second);
            if (Scaled)
              return DurationWindow{*Scaled, Ratio->first, Ratio->second};
          }
          return std::nullopt;
        }
        return sourceWindowOf(Construct->getArg(0), UseLoc);
      }
    }

    // `a + b` / `a - b` between two chrono::duration operands
    // ([time.duration.nonmember]'s own `operator+`/`operator-`):
    // CD(CD(lhs).count() + CD(rhs).count()) — CD is common_type_t, the
    // FINER (larger Den/Num — smaller tick) of the two Periods
    // ([time.traits.spec]'s own duration common_type). Each operand's
    // own window converts into CD's Period exactly (scaledWindow),
    // then the converted windows add/subtract endpoint-wise. Declines
    // when either operand's own window is underivable, or either
    // operand's window does not convert into CD's Period exactly.
    if (const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
      clang::OverloadedOperatorKind Op = OpCall->getOperator();
      if ((Op == clang::OO_Plus || Op == clang::OO_Minus) &&
          OpCall->getNumArgs() == 2 &&
          isChronoDuration(OpCall->getArg(0)->getType()) &&
          isChronoDuration(OpCall->getArg(1)->getType())) {
        std::optional<DurationWindow> Lhs =
            sourceWindowOf(OpCall->getArg(0), UseLoc);
        std::optional<DurationWindow> Rhs =
            sourceWindowOf(OpCall->getArg(1), UseLoc);
        if (Lhs && Rhs) {
          // The finer Period is the one with the smaller tick — Den/Num
          // larger — comparing FromNum*ToDen against FromDen*ToNum
          // (cross-multiplication) avoids a floating comparison.
          bool LhsFiner = static_cast<__int128>(Lhs->Num) * Rhs->Den <=
                          static_cast<__int128>(Lhs->Den) * Rhs->Num;
          int64_t CdNum = LhsFiner ? Lhs->Num : Rhs->Num;
          int64_t CdDen = LhsFiner ? Lhs->Den : Rhs->Den;
          std::optional<SignedWindow> LhsScaled = scaledWindow(
              Lhs->Window, Lhs->Num, Lhs->Den, CdNum, CdDen);
          std::optional<SignedWindow> RhsScaled = scaledWindow(
              Rhs->Window, Rhs->Num, Rhs->Den, CdNum, CdDen);
          if (LhsScaled && RhsScaled) {
            SignedWindow Sum =
                Op == clang::OO_Plus
                    ? SignedWindow{LhsScaled->Lo + RhsScaled->Lo,
                                  LhsScaled->Hi + RhsScaled->Hi}
                    : SignedWindow{LhsScaled->Lo - RhsScaled->Hi,
                                  LhsScaled->Hi - RhsScaled->Lo};
            return DurationWindow{Sum, CdNum, CdDen};
          }
        }
        // The arithmetic SHAPE is recognized but at least one operand's
        // own window is not — named distinctly from every other
        // unrecognized source (chrono-duration-arithmetic-not-derived,
        // not chrono-duration-source-not-literal). ArithmeticRoots
        // records E itself so VisitCXXMemberCallExpr's own message
        // selection (which re-peels a `.count()` call's own Base,
        // possibly through a local's DeclRefExpr) can look this
        // specific expression up again rather than re-classifying it.
        ArithmeticRoots.insert(E);
        return std::nullopt;
      }

      // `d * s` / `s * d` ([time.duration.nonmember]'s own two
      // `operator*` overloads): CD(CD(d).count() * s) — s a literal
      // scalar. The Period is unchanged (Rep1,Rep2 common_type but
      // SAME Period), so the window scales by the literal directly;
      // Num/Den pass through unchanged. A non-literal scalar operand
      // declines (this unit reads only a compile-time multiplier).
      if (Op == clang::OO_Star && OpCall->getNumArgs() == 2) {
        bool LhsIsDuration = isChronoDuration(OpCall->getArg(0)->getType());
        bool RhsIsDuration = isChronoDuration(OpCall->getArg(1)->getType());
        const clang::Expr *DurationArg =
            LhsIsDuration ? OpCall->getArg(0) : OpCall->getArg(1);
        const clang::Expr *ScalarArg =
            LhsIsDuration ? OpCall->getArg(1) : OpCall->getArg(0);
        if (LhsIsDuration != RhsIsDuration) {
          std::optional<int64_t> Scalar = integerLiteralValue(ScalarArg);
          std::optional<DurationWindow> Operand =
              sourceWindowOf(DurationArg, UseLoc);
          if (Scalar && Operand) {
            int64_t A = Operand->Window.Lo * *Scalar;
            int64_t B = Operand->Window.Hi * *Scalar;
            SignedWindow Scaled{std::min(A, B), std::max(A, B)};
            return DurationWindow{Scaled, Operand->Num, Operand->Den};
          }
        }
        return std::nullopt;
      }
    }

    // `duration_cast<ToDuration>(source)` ([time.duration.cast]): the
    // source's own window, scaled by CF = ratio_divide<Period,
    // ToDuration::period> exactly. Recognized by callee name (the
    // template's own instantiation always names duration_cast in
    // std::chrono regardless of which alias ToDuration sugars as).
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(E)) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      if (Callee && Callee->getQualifiedNameAsString() ==
                        "std::chrono::duration_cast" &&
          Call->getNumArgs() == 1) {
        std::optional<DurationWindow> Source =
            sourceWindowOf(Call->getArg(0), UseLoc);
        std::optional<std::pair<int64_t, int64_t>> ToRatio =
            durationPeriodRatio(Call->getType());
        if (Source && ToRatio) {
          std::optional<SignedWindow> Scaled =
              scaledWindow(Source->Window, Source->Num, Source->Den,
                          ToRatio->first, ToRatio->second);
          if (Scaled)
            return DurationWindow{*Scaled, ToRatio->first, ToRatio->second};
        }
        return std::nullopt;
      }
    }

    // A bare literal construction argument — the singleton window
    // [N, N] at E's own static type's Period ([time.duration.observer]
    // — count() returns rep_ exactly).
    if (std::optional<int64_t> Literal = integerLiteralValue(E)) {
      std::optional<std::pair<int64_t, int64_t>> Ratio =
          durationPeriodRatio(Root->getType());
      if (Ratio)
        return DurationWindow{SignedWindow{*Literal, *Literal}, Ratio->first,
                              Ratio->second};
      return std::nullopt;
    }

    // A DeclRefExpr to a duration-typed PARAMETER: its declared-type
    // Rep window (signedIntegerWindow off the duration's own count()
    // return type), narrowed by every dominating guard this file's own
    // duration-comparison reader recognizes.
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
      if (const auto *Param =
              clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl())) {
        if (isChronoDuration(Param->getType()) && Body)
          return durationParamWindowAtUse(*Param, UseLoc);
      }
      // A DeclRefExpr to a duration-typed LOCAL already classified by
      // VisitVarDecl below (or, if not yet visited — a forward walk
      // artifact that should not occur in the straight-line fixtures
      // this unit reads — resolved by recursing into its initializer
      // directly, the same fallback DeclaredJudgment.cpp's own
      // computeTransferred second pass takes for a local's own
      // initializer one level deeper).
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
        auto It = Windows.find(Var);
        if (It != Windows.end())
          return It->second;
        if (Var->hasInit())
          return sourceWindowOf(Var->getInit(), UseLoc);
      }
    }

    return std::nullopt;
  }

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->isLocalVarDecl() || !Var->hasInit() ||
        !isChronoDuration(Var->getType()))
      return true;
    Windows[Var] = sourceWindowOf(Var->getInit(), Var->getBeginLoc());
    return true;
  }

  /// True when Root's own source, peeled the SAME way sourceWindowOf's
  /// own DeclRefExpr-to-local case peels (through Windows' own
  /// already-classified locals, and one level into an unvisited local's
  /// initializer), was classified as the recognized `+`/`-` shape
  /// whose OWN operand windows this unit could not both derive
  /// (ArithmeticRoots, populated at the point sourceWindowOf actually
  /// ran that classification). Used only to pick VisitCXXMemberCallExpr's
  /// own message between the two named declines — never to derive a
  /// window itself (sourceWindowOf already tried and failed by the
  /// time this runs).
  bool isArithmeticSource(const clang::Expr *Root) {
    const clang::Expr *E = peelFunctionalCast(Root->IgnoreParenImpCasts());
    E = peelFunctionalCast(E);
    if (ArithmeticRoots.contains(E))
      return true;
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
        if (Var->hasInit())
          return isArithmeticSource(Var->getInit());
      }
    }
    return false;
  }

  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *Call) {
    const auto *Method = Call->getMethodDecl();
    if (!Method || simpleName(Method) != "count")
      return true;
    const clang::Expr *Base = Call->getImplicitObjectArgument();
    if (!Base || !isChronoDuration(Base->getType()))
      return true;

    std::optional<DurationWindow> Source =
        sourceWindowOf(Base, Call->getBeginLoc());
    if (Source) {
      // The determined path: count() returns rep_ exactly
      // ([time.duration.observer]) — Source->Window is that count,
      // already in the receiver's own Period (every derivation above
      // that changes Period — duration_cast, a `+`/`-` sum's own CD —
      // returns the window already converted, so no further scaling
      // happens here).
      recordRefinedWindow(Call->getSourceRange(), Source->Window,
                          Base->getType().getAsString());
      return true;
    }

    if (isArithmeticSource(Base)) {
      Report(Call->getBeginLoc(),
             "undetermined: chrono-duration-arithmetic-not-derived (the "
             "duration's own value came from +/- between two durations "
             "whose own windows this unit could not both derive)");
      return true;
    }
    Report(Call->getBeginLoc(),
           "undetermined: chrono-duration-source-not-literal (the "
           "constructor argument is not an integer literal)");
    return true;
  }

private:
  /// A duration-typed PARAMETER's window at UseLoc: the declared Rep
  /// window (signedIntegerWindow off the duration's own count() return
  /// type — every named alias's Rep is a fixed-width signed integer
  /// per [time.syn]'s own synopsis), narrowed by every dominating guard
  /// this reads in the SAME two shapes guardedParamWindowAtUse
  /// (WindowNarrowing.cpp) reads for a plain scalar parameter —
  /// THEN-branch enclosure and a top-level early-return guard — but
  /// over a DURATION-typed comparison (`d < seconds(151)`, a
  /// CXXOperatorCallExpr, never the plain clang::BinaryOperator
  /// guardedParamWindowAtUse's own applyComparisonBound reads), so
  /// that shared reader cannot be reused directly for a duration
  /// operand — this is a parallel reading of the identical two-shape
  /// guard discipline, scoped to a duration-typed Param instead of a
  /// scalar one.
  std::optional<DurationWindow>
  durationParamWindowAtUse(const clang::ParmVarDecl &Param,
                            clang::SourceLocation UseLoc) {
    std::optional<std::pair<int64_t, int64_t>> Ratio =
        durationPeriodRatio(Param.getType());
    if (!Ratio)
      return std::nullopt;

    // Param's own type IS the duration class type, never the Rep
    // scalar signedIntegerWindow reads — the Rep window is read off
    // duration<Rep,Period>'s own FIRST template argument instead (the
    // same ClassTemplateSpecializationDecl resolution durationPeriodRatio
    // above already performed for the Period, one argument position
    // over).
    clang::QualType Canonical = Param.getType().getCanonicalType();
    const auto *Record = Canonical->getAsCXXRecordDecl();
    const auto *Specialization =
        Record ? clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(
                     Record)
               : nullptr;
    if (!Specialization || Specialization->getTemplateArgs().size() != 2 ||
        Specialization->getTemplateArgs()[0].getKind() !=
            clang::TemplateArgument::Type)
      return std::nullopt;
    std::optional<SignedWindow> Declared = signedIntegerWindow(
        Context, Specialization->getTemplateArgs()[0].getAsType());
    if (!Declared)
      return std::nullopt;

    SignedWindow Window = *Declared;
    clang::SourceManager &SM = Context.getSourceManager();
    clang::SourceRange UseRange(UseLoc, UseLoc);
    auto dominatesUse = [&](const clang::Stmt *S) {
      return S->getSourceRange().fullyContains(UseRange);
    };
    auto precedesUse = [&](const clang::Stmt *S) {
      return SM.isBeforeInTranslationUnit(S->getEndLoc(), UseLoc);
    };

    for (const clang::Stmt *S : Body->body()) {
      const auto *If = clang::dyn_cast<clang::IfStmt>(S);
      if (!If || !If->getCond())
        continue;
      if (If->getThen() && dominatesUse(If->getThen())) {
        narrowDurationWindowByCondition(If->getCond(), Param, *Ratio, Window,
                                        /*Truth=*/true);
        continue;
      }
      if (!If->getElse() && If->getThen() &&
          thenAlwaysReturns(If->getThen()) && precedesUse(If)) {
        // Falling through past an early-return guard proves the guard's
        // own condition FALSE on every statement after it — the same
        // reading applyEarlyReturnFallThroughBound (WindowNarrowing.cpp)
        // takes for a scalar parameter, applied here to a duration
        // comparison via narrowDurationWindowByCondition's own
        // Truth=false side.
        narrowDurationWindowByCondition(If->getCond(), Param, *Ratio, Window,
                                        /*Truth=*/false);
      }
    }
    return DurationWindow{Window, Ratio->first, Ratio->second};
  }

  /// Narrows Window (Param's own Rep count, at ParamRatio) by every
  /// leaf comparison Cond proves TRUE (Truth) or FALSE (!Truth) about
  /// Param — `&&`/`||` compose the same way narrowWindowByCondition/
  /// narrowWindowByConditionFalse do for a scalar parameter (a
  /// conjunction under truth narrows by EITHER leaf that reads; under
  /// falsity narrows nothing, since either conjunct alone could have
  /// failed — De Morgan's own asymmetry, mirrored here rather than
  /// re-derived). `!` flips to the opposite reading. `d.count()` bare
  /// as a condition is duration truthiness ([time.duration]'s own
  /// explicit operator bool is not defined for duration itself, but
  /// `d.count()` as an int IS `!= 0` by [conv.bool] — read directly as
  /// the int leaf, not a duration comparison). A leaf comparing Param
  /// against a recognized duration-window expression (a literal
  /// construction — the only shape a guard literal takes in every
  /// fixture this unit reads) converts that operand's window into
  /// ParamRatio before applying the bound ([time.duration.comparisons]:
  /// CT(lhs).count() <op> CT(rhs).count(), CT the common_type — here
  /// always Param's own type, since the fixtures' guard literals are
  /// always constructed at Param's own Period).
  void narrowDurationWindowByCondition(
      const clang::Expr *Cond, const clang::ParmVarDecl &Param,
      std::pair<int64_t, int64_t> ParamRatio, SignedWindow &Window,
      bool Truth) {
    const clang::Expr *Stripped =
        peelFunctionalCast(Cond->IgnoreParenImpCasts());

    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
      if (BO->getOpcode() == clang::BO_LAnd) {
        if (Truth) {
          narrowDurationWindowByCondition(BO->getLHS(), Param, ParamRatio,
                                          Window, Truth);
          narrowDurationWindowByCondition(BO->getRHS(), Param, ParamRatio,
                                          Window, Truth);
        }
        return;
      }
      if (BO->getOpcode() == clang::BO_LOr) {
        if (!Truth) {
          narrowDurationWindowByCondition(BO->getLHS(), Param, ParamRatio,
                                          Window, Truth);
          narrowDurationWindowByCondition(BO->getRHS(), Param, ParamRatio,
                                          Window, Truth);
        }
        return;
      }
    }
    if (const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped)) {
      if (Not->getOpcode() == clang::UO_LNot) {
        narrowDurationWindowByCondition(Not->getSubExpr(), Param, ParamRatio,
                                        Window, !Truth);
        return;
      }
    }

    // `d.count()` bare (truthy guard): int truthiness, [conv.bool].
    if (const auto *Member =
            clang::dyn_cast<clang::CXXMemberCallExpr>(Stripped)) {
      const auto *Method = Member->getMethodDecl();
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Member->getImplicitObjectArgument()->IgnoreParenImpCasts());
      if (Method && simpleName(Method) == "count" && Ref &&
          Ref->getDecl() == &Param) {
        if (Truth) {
          if (Window.Lo == 0) Window.Lo = 1;
          else if (Window.Hi == 0) Window.Hi = -1;
        } else {
          Window.Lo = std::max(Window.Lo, static_cast<int64_t>(0));
          Window.Hi = std::min(Window.Hi, static_cast<int64_t>(0));
        }
        return;
      }
    }

    const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped);
    if (!OpCall || OpCall->getNumArgs() != 2)
      return;
    clang::OverloadedOperatorKind Op = OpCall->getOperator();
    bool ParamOnLeft;
    const clang::Expr *OtherSide;
    const auto *LeftRef = clang::dyn_cast<clang::DeclRefExpr>(
        OpCall->getArg(0)->IgnoreParenImpCasts());
    const auto *RightRef = clang::dyn_cast<clang::DeclRefExpr>(
        OpCall->getArg(1)->IgnoreParenImpCasts());
    if (LeftRef && LeftRef->getDecl() == &Param) {
      ParamOnLeft = true;
      OtherSide = OpCall->getArg(1);
    } else if (RightRef && RightRef->getDecl() == &Param) {
      ParamOnLeft = false;
      OtherSide = OpCall->getArg(0);
    } else {
      return;
    }

    std::optional<DurationWindow> OtherWindow =
        sourceWindowOf(OtherSide, Cond->getBeginLoc());
    if (!OtherWindow || OtherWindow->Window.Lo != OtherWindow->Window.Hi)
      return; // a guard literal is always a singleton; a range operand
              // is not a bound this reader states.
    std::optional<SignedWindow> Converted =
        scaledWindow(OtherWindow->Window, OtherWindow->Num, OtherWindow->Den,
                    ParamRatio.first, ParamRatio.second);
    if (!Converted)
      return;
    int64_t Bound = Converted->Lo;

    // Normalize to `Param <op> Bound`, mirroring applyComparisonBound's
    // own mirrored-spelling swap.
    clang::BinaryOperatorKind Op2;
    switch (Op) {
    case clang::OO_Less: Op2 = clang::BO_LT; break;
    case clang::OO_LessEqual: Op2 = clang::BO_LE; break;
    case clang::OO_Greater: Op2 = clang::BO_GT; break;
    case clang::OO_GreaterEqual: Op2 = clang::BO_GE; break;
    case clang::OO_EqualEqual: Op2 = clang::BO_EQ; break;
    case clang::OO_ExclaimEqual: Op2 = clang::BO_NE; break;
    default: return;
    }
    if (!ParamOnLeft) {
      switch (Op2) {
      case clang::BO_LT: Op2 = clang::BO_GT; break;
      case clang::BO_LE: Op2 = clang::BO_GE; break;
      case clang::BO_GT: Op2 = clang::BO_LT; break;
      case clang::BO_GE: Op2 = clang::BO_LE; break;
      default: break;
      }
    }
    if (!Truth) {
      switch (Op2) {
      case clang::BO_LT: Op2 = clang::BO_GE; break;
      case clang::BO_LE: Op2 = clang::BO_GT; break;
      case clang::BO_GT: Op2 = clang::BO_LE; break;
      case clang::BO_GE: Op2 = clang::BO_LT; break;
      case clang::BO_EQ: Op2 = clang::BO_NE; break;
      case clang::BO_NE: Op2 = clang::BO_EQ; break;
      default: break;
      }
    }
    switch (Op2) {
    case clang::BO_GT: Window.Lo = std::max(Window.Lo, Bound + 1); break;
    case clang::BO_GE: Window.Lo = std::max(Window.Lo, Bound); break;
    case clang::BO_LT: Window.Hi = std::min(Window.Hi, Bound - 1); break;
    case clang::BO_LE: Window.Hi = std::min(Window.Hi, Bound); break;
    case clang::BO_EQ:
      Window.Lo = std::max(Window.Lo, Bound);
      Window.Hi = std::min(Window.Hi, Bound);
      break;
    case clang::BO_NE:
      if (Window.Lo == Bound) Window.Lo++;
      else if (Window.Hi == Bound) Window.Hi--;
      break;
    default: break;
    }
  }

  clang::ASTContext &Context;
  const clang::CompoundStmt *Body;
  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
  llvm::DenseMap<const clang::VarDecl *, std::optional<DurationWindow>>
      Windows;
  /// Every expression sourceWindowOf classified as the recognized `+`/
  /// `-` shape whose own operand windows it could not both derive —
  /// isArithmeticSource's own lookup table, keyed by the SAME peeled
  /// expression pointer sourceWindowOf itself classified (Clang's own
  /// AST nodes are stable for the lifetime of one TraverseStmt walk).
  llvm::DenseSet<const clang::Expr *> ArithmeticRoots;
};

} // namespace

void checkChronoDurationWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  ChronoDurationCollector Collector(Function->getASTContext(), Body, Report);
  Collector.TraverseStmt(Function->getBody());
}

std::optional<SignedWindow>
chronoDurationCountWindow(clang::ASTContext &Context,
                          const clang::Expr *Receiver,
                          const clang::CompoundStmt *Body) {
  if (!Receiver || !isChronoDuration(Receiver->getType()))
    return std::nullopt;
  // No-op Report: this export names nothing itself (WindowNarrowing.cpp's
  // own caller already reports its own decline sentence when this
  // returns std::nullopt) — the SAME "derivation half, no diagnostic
  // either way" posture callResultWindowOf (CallResultWindow.h) already
  // takes for the identical reason.
  static const std::function<void(clang::SourceLocation, llvm::StringRef)>
      NoReport = [](clang::SourceLocation, llvm::StringRef) {};
  ChronoDurationCollector Collector(Context, Body, NoReport);
  // VisitVarDecl populates Collector's own Windows cache for every local
  // duration variable in Body FIRST (the same order checkChronoDurationWindows
  // itself takes — TraverseStmt over the whole body before any `.count()`
  // read), so a receiver naming a LOCAL (`seconds` in A13.xfer.convert's
  // `duration_cast<...>(total)` chain assigned to a local, then
  // `seconds.count()`) resolves through the cache rather than
  // sourceWindowOf's own DeclRefExpr-to-local fallback re-deriving it
  // from scratch (that fallback exists for a forward-walk edge case, not
  // the normal path — matching it here keeps this export's own behavior
  // identical to checkChronoDurationWindows' rather than a narrower
  // reading of the same class).
  if (Body)
    Collector.TraverseStmt(const_cast<clang::CompoundStmt *>(Body));
  std::optional<DurationWindow> Source =
      Collector.sourceWindowOf(Receiver, Receiver->getBeginLoc());
  if (!Source)
    return std::nullopt;
  return Source->Window;
}

} // namespace clang::tidy::refined
