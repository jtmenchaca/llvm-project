#include "ChronoDurationWindow.h"
#include "DeclNames.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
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
#include <vector>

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

/// True when T IS a std::chrono::duration specialization — its OWN
/// class template, read off the canonical type's record rather than
/// searched for in the type's printed spelling. Every named alias
/// (seconds, milliseconds, sys_days' own days, ...) is this same
/// template and resolves identically once the canonical type is taken.
///
/// The record is what must be read, not the string. A
/// `time_point<Clock, Duration>` prints its OWN Duration argument
/// inside its spelling — `time_point<system_clock, duration<long long,
/// ratio<1, 1000000000>>>` — so a substring test for "duration<"
/// answered TRUE for every time_point. That made the duration `a - b`
/// branch below match `t - REFERENCE`, recurse into two time_point
/// operands it cannot read, and return nothing, so the instant
/// difference — which is recognized further down — was never reached at
/// all and every `duration_cast<ms>(t - REFERENCE).count()` row
/// declined as an underivable source.
/// A REFERENCE is stripped first. A declared parameter type can be
/// `const milliseconds&`, whose canonical form is a reference type and
/// resolves to no record at all — the old string test matched it and
/// this must too, or a by-reference duration parameter stops being read
/// as a duration.
bool isChronoDuration(clang::QualType T) {
  const auto *Record =
      T.getCanonicalType().getNonReferenceType()->getAsCXXRecordDecl();
  return Record && Record->getName() == "duration" &&
         clang::isa<clang::ClassTemplateSpecializationDecl>(Record);
}

/// True when T IS a std::chrono::time_point specialization — its OWN
/// class template, read off the canonical type's record exactly the way
/// isChronoDuration just above reads a duration. Every clock's own
/// alias (system_clock::time_point, sys_days, sys_seconds) is this same
/// template and resolves identically.
/// A reference is stripped first, for the reason isChronoDuration's own
/// doc states.
bool isChronoTimePoint(clang::QualType T) {
  const auto *Record =
      T.getCanonicalType().getNonReferenceType()->getAsCXXRecordDecl();
  return Record && Record->getName() == "time_point" &&
         clang::isa<clang::ClassTemplateSpecializationDecl>(Record);
}

/// The Clock a `time_point<Clock, Duration>` counts from — its FIRST
/// template argument ([time.point.general]'s own `Clock` parameter),
/// returned as the canonical clock type so two instants' clocks compare
/// by type identity. An empty QualType when T does not resolve to a
/// time_point specialization at all.
///
/// This is the identity the epoch cancellation below turns on:
/// [time.point.general] states that a time_point holds a duration
/// measured from `Clock`'s OWN epoch, so two time_points of the SAME
/// Clock are two counts from ONE origin — whatever that origin's
/// unspecified value is, it appears once positively and once negatively
/// in their difference and cancels. Two time_points of DIFFERENT clocks
/// share no origin, and their difference does not even compile
/// ([time.point.nonmember]'s own operator- requires one Clock), so this
/// only ever separates the recognized case from a shape that is not a
/// time_point.
clang::QualType instantClock(clang::QualType InstantType) {
  clang::QualType Canonical = InstantType.getCanonicalType();
  const auto *Record = Canonical->getAsCXXRecordDecl();
  if (!Record)
    return {};
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization)
    return {};
  const clang::TemplateArgumentList &Args = Specialization->getTemplateArgs();
  if (Args.size() != 2 || Args[0].getKind() != clang::TemplateArgument::Type)
    return {};
  return Args[0].getAsType().getCanonicalType();
}

/// The Duration a `time_point<Clock, Duration>` counts in — its SECOND
/// template argument ([time.point.general]'s own `Duration` parameter).
/// An empty QualType when T does not resolve to a time_point
/// specialization at all. The tick unit `floor<Unit>(tp)` truncated to,
/// read off the floor call's own RESULT type rather than from the
/// written template argument, so an alias spelling (`sys_days`) reads
/// the same as the underlying one.
clang::QualType instantDuration(clang::QualType InstantType) {
  clang::QualType Canonical = InstantType.getCanonicalType();
  const auto *Record = Canonical->getAsCXXRecordDecl();
  if (!Record)
    return {};
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization)
    return {};
  const clang::TemplateArgumentList &Args = Specialization->getTemplateArgs();
  if (Args.size() != 2 || Args[1].getKind() != clang::TemplateArgument::Type)
    return {};
  return Args[1].getAsType().getCanonicalType();
}

/// True when E is a call to `std::chrono::steady_clock::now()` — the
/// one clock read whose two results the standard ORDERS.
/// [time.clock.steady] (specifications/cpp/source/time.tex line 3490):
/// "values of time_point never decrease as physical time advances ...
/// the clock may not be adjusted."
///
/// Read as a static call the same way ChronoInstant.cpp's own
/// isStdChronoStaticCall reads it — the class name is pinned, since
/// this ordering is steady_clock's alone: system_clock carries no such
/// clause (it may be adjusted backwards), and high_resolution_clock's
/// own `is_steady` is unspecified ([time.clock.hires]), so neither is
/// admitted here.
bool isSteadyClockNow(const clang::Expr *E) {
  const auto *Call = clang::dyn_cast<clang::CallExpr>(E->IgnoreParenImpCasts());
  if (!Call)
    return false;
  const auto *Callee =
      clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
  if (!Callee || simpleName(Callee) != "now" || !Callee->isStatic())
    return false;
  const auto *Record = clang::dyn_cast<clang::CXXRecordDecl>(
      Callee->getDeclContext());
  if (!Record || Record->getName() != "steady_clock")
    return false;
  const auto *ChronoNs = clang::dyn_cast<clang::NamespaceDecl>(
      Record->getDeclContext());
  if (!ChronoNs || ChronoNs->getName() != "chrono")
    return false;
  const auto *StdNs =
      clang::dyn_cast<clang::NamespaceDecl>(ChronoNs->getDeclContext());
  return StdNs && StdNs->isStdNamespace();
}

/// True when Callee is the free function named FunctionName declared
/// directly in namespace `std::chrono` — the recognition every chrono
/// free function in this file goes through, read off the DECL CONTEXT
/// chain rather than off getQualifiedNameAsString().
///
/// The string form is not usable here, and the reason is measured.
/// libc++ declares the whole library inside an INLINE ABI namespace, so
/// `duration_cast` really lives in `std::__1::chrono`. Whether
/// getQualifiedNameAsString() prints that inline `__1` is decided by
/// NamespaceDecl::isRedundantInlineQualifierFor (Decl.h:663-672), which
/// the printer consults for every inline context (Decl.cpp:1757-1768)
/// under the default PrintingPolicy's own `Redundant` mode
/// (PrettyPrinter.h:77-78). That predicate counts the lookups of the
/// INNER context's own name on both sides: `std::__1`'s lookup of
/// `chrono` against `std`'s lookup of `chrono`. In an ordinary
/// translation unit both are 1, the `__1` is suppressed as redundant,
/// and the printed name is `std::chrono::duration_cast`.
///
/// A translation unit that writes `namespace std::chrono { ... }` —
/// which four fixtures do, as a documented stand-in for [time.parse],
/// this toolchain's <chrono> not implementing it (A6.edge.json.cpp
/// lines 10-29, and the same block in A6.edge.process, A6.seed.boundary,
/// A6.seed.literal, A6.seed.conversion) — declares a SECOND namespace
/// named `chrono`, this one directly inside `std` rather than inside
/// `std::__1`. Now `std`'s lookup of `chrono` finds two and
/// `std::__1`'s finds one, the counts differ, the qualifier stops being
/// redundant, and every name in the library prints as
/// `std::__1::chrono::...` instead. Every `== "std::chrono::..."` test
/// in this file then answered FALSE for the real library function, with
/// nothing in the fixture's own `.count()` receiver changed at all.
///
/// So the context chain is walked instead: the callee's own enclosing
/// namespace must be named `chrono` and must itself be in std, which
/// Decl::isInStdNamespace() recurses through an inline `std::__1` to
/// decide. That is the identical one-level-outward walk
/// IsoDatetimeOutput.cpp's own isInStdChronoNamespace performs for a
/// record, and it does not care how many times, or from where, the
/// namespace was reopened — a redeclaration is still the same namespace
/// and still has `std` above it.
bool isStdChronoFunction(const clang::FunctionDecl *Callee,
                         llvm::StringRef FunctionName) {
  if (!Callee || simpleName(Callee) != FunctionName)
    return false;
  const auto *ChronoNs = clang::dyn_cast_or_null<clang::NamespaceDecl>(
      Callee->getDeclContext()->getEnclosingNamespaceContext());
  return ChronoNs && ChronoNs->getName() == "chrono" &&
         ChronoNs->isInStdNamespace();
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

/// A time_point expression's own position, read as a SYMBOLIC ANCHOR
/// plus an offset window measured from it. [time.point.observer]'s
/// `time_since_epoch()` returns the stored `d_` — a count from the
/// clock's own epoch — but an epoch-absolute count is not what these
/// fixtures ever pin: a `const` global anchor initialized from
/// `sys_days{year{2024}/1/1}` has no window this walk can read (its
/// epoch day is a calendar fact ChronoCalendar.cpp asks the kernel
/// for, and a guard never states it), while the DIFFERENCE the
/// fixtures actually take cancels that unknown epoch value exactly.
///
/// So an instant is carried as (Anchor, Offset): Anchor is the VarDecl
/// of the named time_point the position is stated relative to
/// (nullptr when the position is epoch-absolute — a `time_point{dur}`
/// construction, whose own [time.point.cons] \effects "Initializes d_
/// with d" makes the epoch itself the anchor), and Offset is the
/// duration window from that anchor, at Num/Den's Period.
///
/// [time.point.nonmember]'s `operator-(time_point, time_point)`
/// \returns "lhs.time_since_epoch() - rhs.time_since_epoch()" — when
/// both sides share one Anchor, the anchor's own unknown epoch count
/// appears once positively and once negatively and cancels, leaving
/// exactly the difference of the two Offsets. That cancellation is the
/// whole reason the symbolic form is carried instead of an absolute
/// one: it makes `t - REFERENCE` derivable with no epoch value at all.
struct InstantWindow {
  const clang::VarDecl *Anchor;
  SignedWindow Offset;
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

/// The ONE peel every reader in this file applies before classifying a
/// duration- or instant-typed expression: ExprWithCleanups and
/// MaterializeTemporaryExpr to exhaustion, then peelFunctionalCast
/// twice.
///
/// A class-typed prvalue bound to a `const&` parameter — which is what
/// `restored - REFERENCE` is when it is written as the argument of
/// `duration_cast<milliseconds>(...)` — arrives wrapped in
/// MaterializeTemporaryExpr, and a full-expression holding such a
/// temporary arrives wrapped in ExprWithCleanups. Neither is stripped
/// by IgnoreParenImpCasts, so a reader that peels only the functional
/// cast sees a wrapper node where the operator call is and classifies
/// the whole source as unrecognized.
///
/// The functional-cast peel keeps its FIXED two applications rather
/// than joining the loop: peeling it to exhaustion strips past a
/// `seconds(1)` construct and loses the Period that construct's own
/// type carries.
const clang::Expr *peelToClassifiable(const clang::Expr *E) {
  for (bool Peeled = true; Peeled;) {
    Peeled = false;
    E = E->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E)) {
      E = Cleanups->getSubExpr();
      Peeled = true;
      continue;
    }
    if (const auto *Materialized =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(E)) {
      E = Materialized->getSubExpr();
      Peeled = true;
    }
  }
  E = peelFunctionalCast(E->IgnoreParenImpCasts());
  return peelFunctionalCast(E);
}

/// True when two expressions name the SAME instant by the same bare
/// name — `t` and `t`, through the shared peel. A time-of-day remainder
/// is a fact about ONE instant minus its OWN truncation, so a floor of a
/// different instant states nothing about this difference; only the
/// bare-name spelling is read, since two arbitrary expressions being
/// equal is not something this walk decides.
bool namesSameInstant(const clang::Expr *Lhs, const clang::Expr *Rhs) {
  const auto *LhsRef =
      clang::dyn_cast<clang::DeclRefExpr>(peelToClassifiable(Lhs));
  const auto *RhsRef =
      clang::dyn_cast<clang::DeclRefExpr>(peelToClassifiable(Rhs));
  return LhsRef && RhsRef && LhsRef->getDecl() == RhsRef->getDecl();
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

/// The Period ratio a `time_point<Clock, Duration>`'s own stored
/// duration rides on — durationPeriodRatio applied to the time_point's
/// SECOND template argument ([time.point.general]'s own `Duration`
/// parameter, the type of the exposition-only `d_`). Falls back to 1/1
/// only when the type does not resolve to a specialization at all,
/// which no chrono instant this walk reads ever is.
std::pair<int64_t, int64_t> instantPeriod(clang::QualType InstantType) {
  clang::QualType Canonical = InstantType.getCanonicalType();
  if (const auto *Record = Canonical->getAsCXXRecordDecl()) {
    if (const auto *Specialization =
            clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record)) {
      const clang::TemplateArgumentList &Args =
          Specialization->getTemplateArgs();
      if (Args.size() == 2 &&
          Args[1].getKind() == clang::TemplateArgument::Type) {
        if (std::optional<std::pair<int64_t, int64_t>> Ratio =
                durationPeriodRatio(Args[1].getAsType()))
          return *Ratio;
      }
    }
  }
  return {1, 1};
}

/// Endpoint arithmetic that saturates at the int64 extremes instead of
/// overflowing. A window endpoint can sit AT an extreme — that is how a
/// one-sided guard's own open side is carried (see scaledWindow's own
/// clamp just below) — and adding or subtracting another endpoint from
/// it would otherwise be signed overflow, which is undefined. Saturating
/// keeps the result AT LEAST as wide on that side as the true one, so
/// no value is dropped and no false positive can follow.
int64_t saturatingAdd(int64_t A, int64_t B) {
  __int128 Sum = static_cast<__int128>(A) + B;
  if (Sum < std::numeric_limits<int64_t>::min())
    return std::numeric_limits<int64_t>::min();
  if (Sum > std::numeric_limits<int64_t>::max())
    return std::numeric_limits<int64_t>::max();
  return static_cast<int64_t>(Sum);
}

int64_t saturatingSub(int64_t A, int64_t B) {
  __int128 Difference = static_cast<__int128>(A) - B;
  if (Difference < std::numeric_limits<int64_t>::min())
    return std::numeric_limits<int64_t>::min();
  if (Difference > std::numeric_limits<int64_t>::max())
    return std::numeric_limits<int64_t>::max();
  return static_cast<int64_t>(Difference);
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
  // An endpoint whose exact scaled value does not fit in int64 is an
  // endpoint already past every value the Rep can hold — a one-sided
  // guard's own open side (`t < END` bounds t above and leaves it
  // unbounded below, and that open side is carried as an extreme
  // sentinel). Clamping such an endpoint to the int64 extreme keeps the
  // window AT LEAST as wide as the true one on that side, so no value
  // is ever dropped from it and no false positive can follow; declining
  // instead threw the whole window away, which is why every ORDERING
  // guard on an instant (`START <= t`, `t < END`) declined while `t ==
  // END` — whose two endpoints collapse to one in-range value — did
  // not. The exact-scaling floor still holds for every endpoint that
  // DOES fit: a value that scales inexactly (Product % CfDen != 0)
  // still declines, since that is a rounding this unit does not claim.
  auto Scale = [&](int64_t Value) -> std::optional<int64_t> {
    // An endpoint sitting AT an int64 extreme is an OPEN side, not a
    // count: it is how a one-sided guard's own unbounded direction is
    // carried, and it stays open in every Period. Passing it straight
    // through — rather than through the exact-scaling test below, which
    // an extreme never satisfies — is what lets an ORDERING guard on an
    // instant survive a Period conversion at all.
    if (Value == std::numeric_limits<int64_t>::min() ||
        Value == std::numeric_limits<int64_t>::max())
      return Value;
    __int128 Product = static_cast<__int128>(Value) * CfNum;
    if (Product % CfDen != 0)
      return std::nullopt;
    __int128 Result = Product / CfDen;
    if (Result < std::numeric_limits<int64_t>::min())
      return std::numeric_limits<int64_t>::min();
    if (Result > std::numeric_limits<int64_t>::max())
      return std::numeric_limits<int64_t>::max();
    return static_cast<int64_t>(Result);
  };
  std::optional<int64_t> Lo = Scale(Window.Lo);
  std::optional<int64_t> Hi = Scale(Window.Hi);
  if (!Lo || !Hi)
    return std::nullopt;
  return SignedWindow{*Lo, *Hi};
}

/// Scales Window into Period ToNum/ToDen the way a `duration_cast`
/// ACTUALLY converts it — with the division truncated, not required to
/// come out even. [time.duration.cast]'s own \returns clause computes
/// `d.count() * CF::num / CF::den` on an INTEGER representation CR, and
/// [expr.mul]/4 makes that `/` the algebraic quotient with any
/// fractional part discarded — truncation toward zero. scaledWindow
/// just above declines such a conversion because it claims only an
/// EXACT re-expression of one window in another Period; that is the
/// right floor where the conversion is an internal re-statement (into a
/// common_type Period, which [time.traits.specializations] guarantees
/// both operands reach "without requiring a division operation", so the
/// exact test never fails there), and the wrong one at a written
/// duration_cast, where truncation IS the operation's own semantics.
///
/// Applied endpoint-wise, which is exact for a contiguous window rather
/// than a widening of it: CfNum and CfDen are both positive (a Period's
/// own [ratio.general] constraint on num/den), and truncation toward
/// zero by a positive divisor is non-decreasing in the dividend — it is
/// the floor of the quotient where the dividend is non-negative and the
/// ceiling where it is negative, and it stays non-decreasing across
/// zero because every negative dividend's quotient is <= 0 and every
/// non-negative one's is >= 0. So the image of [Lo, Hi] under the
/// conversion is exactly [f(Lo), f(Hi)], with no value admitted that
/// the conversion does not actually produce and none dropped.
///
/// `[0, 150999]` microseconds cast to milliseconds is `[0, 150]` — the
/// window an ordering guard on an instant leaves (`START <= t && t <
/// END` bounds t's offset to a genuine interval, whose upper endpoint
/// is one tick below the bound and therefore never even in the coarser
/// Period), which is why every such row declined here while an equality
/// guard, landing on an endpoint that happens to divide evenly, did
/// not.
std::optional<SignedWindow> truncatedWindow(SignedWindow Window,
                                            int64_t FromNum, int64_t FromDen,
                                            int64_t ToNum, int64_t ToDen) {
  // CF::num / CF::den = (FromNum * ToDen) / (FromDen * ToNum) — the same
  // ratio_divide<From, To> scaledWindow forms, read the same way.
  __int128 CfNum = static_cast<__int128>(FromNum) * ToDen;
  __int128 CfDen = static_cast<__int128>(FromDen) * ToNum;
  if (CfDen == 0)
    return std::nullopt;
  auto Scale = [&](int64_t Value) -> int64_t {
    // An endpoint sitting AT an int64 extreme is an OPEN side, not a
    // count — a one-sided guard's own unbounded direction — and it
    // stays open in every Period, so it passes through rather than
    // being scaled. Identical to scaledWindow's own reading of an
    // extreme, for the identical reason.
    if (Value == std::numeric_limits<int64_t>::min() ||
        Value == std::numeric_limits<int64_t>::max())
      return Value;
    // Carried in the widest representation and converted only at the
    // final step, per [time.duration.cast]'s own trailing note. C++'s
    // own `/` on the __int128 intermediate truncates toward zero, which
    // is the operation being modeled, so no rounding is applied on top
    // of it.
    __int128 Result = static_cast<__int128>(Value) * CfNum / CfDen;
    if (Result < std::numeric_limits<int64_t>::min())
      return std::numeric_limits<int64_t>::min();
    if (Result > std::numeric_limits<int64_t>::max())
      return std::numeric_limits<int64_t>::max();
    return static_cast<int64_t>(Result);
  };
  SignedWindow Converted{Scale(Window.Lo), Scale(Window.Hi)};
  // A fully-known source owes a fully-known result: the conversion is a
  // function, so the image of a closed member list is that list's own
  // members converted one by one, sorted and deduplicated (two source
  // ticks can land on one destination tick — 90s and 91s are both 1min
  // — which is why the duplicates are removed rather than assumed
  // absent). Lo/Hi stay the members' hull, the same relation every
  // other producer of an Exact scatter keeps.
  if (Window.Exact) {
    std::vector<int64_t> Members;
    Members.reserve(Window.Exact->size());
    for (int64_t Member : *Window.Exact)
      Members.push_back(Scale(Member));
    std::sort(Members.begin(), Members.end());
    Members.erase(std::unique(Members.begin(), Members.end()), Members.end());
    Converted.Exact = std::move(Members);
  }
  return Converted;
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
          &Report,
      llvm::ArrayRef<const clang::Expr *> SiteConditions = {})
      : Context(Context), Body(Body), Report(Report),
        SiteConditions(SiteConditions) {}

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
    // The one shared peel. Without the temporary-wrapper half of it,
    // `duration_cast<milliseconds>(restored - REFERENCE)` recursed into
    // an argument whose `restored - REFERENCE` operator call sat under
    // a MaterializeTemporaryExpr, so the instant-difference branch
    // below never matched and the whole source declined as
    // unrecognized.
    const clang::Expr *E = peelToClassifiable(Root);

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
          // Any integer COMPILE-TIME CONSTANT argument folds to its one
          // value — `milliseconds{epoch_ms + 100}` with `const int64_t
          // epoch_ms = 1704067200000` (A6.xfer.epoch), a constexpr
          // arithmetic chain, a named constant. [expr.const]'s own
          // evaluation, asked of clang directly rather than re-derived,
          // the SAME fold WindowNarrowing/LocalWindow.cpp's own
          // assignedValueWindow performs for a scalar initializer.
          //
          // Read at the CONSTRUCT's own Period, exactly like the literal
          // arm above and for the identical reason: the argument is a
          // plain scalar with no Period of its own. Without this arm the
          // argument fell through to the generic recursion below, which
          // has no reader for a plain integer BinaryOperator, and the
          // whole construction declined — so `built.time_since_epoch()`
          // carried nothing and the difference against `epoch_ms` was
          // never derived.
          if (!Arg->isValueDependent() && Arg->getType()->isIntegerType()) {
            clang::Expr::EvalResult Folded;
            if (Arg->EvaluateAsInt(Folded, Context)) {
              const llvm::APSInt &Value = Folded.Val.getInt();
              if (Value.isSigned() ? Value.isSignedIntN(64)
                                   : Value.isIntN(63)) {
                int64_t Count = Value.getExtValue();
                return DurationWindow{SignedWindow{Count, Count}, Ratio->first,
                                      Ratio->second};
              }
            }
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
                    ? SignedWindow{saturatingAdd(LhsScaled->Lo, RhsScaled->Lo),
                                   saturatingAdd(LhsScaled->Hi, RhsScaled->Hi)}
                    : SignedWindow{saturatingSub(LhsScaled->Lo, RhsScaled->Hi),
                                   saturatingSub(LhsScaled->Hi, RhsScaled->Lo)};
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

    // `t - floor<Unit>(t)` — the TIME-OF-DAY REMAINDER, one instant
    // minus its own truncation to a coarser Unit. Recognized before the
    // general instant difference below because it states a window with
    // NO position on t at all: the remainder is bounded by the clauses
    // themselves, whatever instant t is.
    //
    // [time.point.nonmember]'s operator- gives the difference as
    // `t.time_since_epoch() - floor<Unit>(t).time_since_epoch()`, and
    // [time.point.cast]'s floor (specifications/cpp/source/time.tex line
    // 2586) gives `floor<Unit>(t)` as
    // `time_point<Clock, Unit>(floor<Unit>(t.time_since_epoch()))` — the
    // duration floor, which truncates toward NEGATIVE INFINITY. So for
    // e = t.time_since_epoch(), the difference is `e - floor<Unit>(e)`,
    // which is exactly the non-negative remainder of e by one Unit tick:
    // at least zero (the floor never exceeds its argument) and strictly
    // less than one Unit (or the floor would have taken the next tick
    // up). With Unit = days that is [0, 24h), the "provably in [0, 24h)"
    // fact A6.xfer.component's own hour rows rest on.
    //
    // The upper endpoint is stated as one Unit MINUS ONE TICK of the
    // result's own Period, since the result is an integer count in that
    // Period and the open bound excludes the full tick exactly.
    //
    // Both sides must name the SAME instant expression — a floor of a
    // DIFFERENT instant states no remainder about this one.
    if (const auto *TpOp = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
      if (TpOp->getOperator() == clang::OO_Minus && TpOp->getNumArgs() == 2 &&
          isChronoTimePoint(TpOp->getArg(0)->getType()) &&
          isChronoTimePoint(TpOp->getArg(1)->getType())) {
        if (const auto *FloorCall = clang::dyn_cast<clang::CallExpr>(
                peelToClassifiable(TpOp->getArg(1)))) {
          const clang::FunctionDecl *Callee = FloorCall->getDirectCallee();
          if (isStdChronoFunction(Callee, "floor") &&
              FloorCall->getNumArgs() == 1 &&
              namesSameInstant(TpOp->getArg(0), FloorCall->getArg(0))) {
            // The Unit is the floor RESULT's own duration; the window is
            // stated in the DIFFERENCE's own Period, which the two sides'
            // common_type gives and which is never coarser than the Unit.
            std::optional<std::pair<int64_t, int64_t>> UnitRatio =
                durationPeriodRatio(instantDuration(FloorCall->getType()));
            std::optional<std::pair<int64_t, int64_t>> ResultRatio =
                durationPeriodRatio(TpOp->getType());
            if (UnitRatio && ResultRatio) {
              // One Unit tick counted in the result's own Period:
              // (UnitNum/UnitDen) / (ResNum/ResDen).
              __int128 TicksNum = static_cast<__int128>(UnitRatio->first) *
                                  ResultRatio->second;
              __int128 TicksDen = static_cast<__int128>(UnitRatio->second) *
                                  ResultRatio->first;
              if (TicksDen != 0 && TicksNum % TicksDen == 0) {
                __int128 Ticks = TicksNum / TicksDen;
                if (Ticks > 0 && Ticks <= static_cast<__int128>(
                                              std::numeric_limits<int64_t>::max()))
                  return DurationWindow{
                      SignedWindow{0, static_cast<int64_t>(Ticks) - 1},
                      ResultRatio->first, ResultRatio->second};
              }
            }
          }
        }
      }
    }

    // `tp1 - tp2` between two time_points ([time.point.nonmember]'s own
    // `operator-(const time_point<Clock, Duration1>&, const
    // time_point<Clock, Duration2>&)`, whose \returns clause is exactly
    // "lhs.time_since_epoch() - rhs.time_since_epoch()") — the
    // difference of the two instants' own stored durations, each read
    // by instantWindowOf below, then subtracted endpoint-wise in their
    // common_type's own Period, the IDENTICAL arithmetic the duration
    // `a - b` branch just above performs (the standard states this
    // operator by reducing it to that one, so this reads the same rule
    // rather than a second one). Recognized here, before the
    // CXXMemberCallExpr/CallExpr branches, because the operands are
    // TIME_POINTS — the duration `+`/`-` branch above requires both
    // operands to satisfy isChronoDuration and therefore never matches
    // this shape, which is why an unrecognized time_point difference
    // used to fall all the way through to the source-not-literal
    // decline.
    if (const auto *TpOp = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
      if (TpOp->getOperator() == clang::OO_Minus && TpOp->getNumArgs() == 2 &&
          isChronoTimePoint(TpOp->getArg(0)->getType()) &&
          isChronoTimePoint(TpOp->getArg(1)->getType())) {
        std::optional<InstantWindow> Lhs =
            instantWindowOf(TpOp->getArg(0), UseLoc);
        std::optional<InstantWindow> Rhs =
            instantWindowOf(TpOp->getArg(1), UseLoc);
        // The two positions must be stated against the SAME anchor for
        // the unknown epoch count to cancel. Different anchors (or one
        // anchored and one epoch-absolute) leave a difference this walk
        // cannot state without an epoch value it does not have.
        if (Lhs && Rhs && Lhs->Anchor == Rhs->Anchor) {
          bool LhsFiner = static_cast<__int128>(Lhs->Num) * Rhs->Den <=
                          static_cast<__int128>(Lhs->Den) * Rhs->Num;
          int64_t CdNum = LhsFiner ? Lhs->Num : Rhs->Num;
          int64_t CdDen = LhsFiner ? Lhs->Den : Rhs->Den;
          std::optional<SignedWindow> LhsScaled =
              scaledWindow(Lhs->Offset, Lhs->Num, Lhs->Den, CdNum, CdDen);
          std::optional<SignedWindow> RhsScaled =
              scaledWindow(Rhs->Offset, Rhs->Num, Rhs->Den, CdNum, CdDen);
          if (LhsScaled && RhsScaled)
            return DurationWindow{
                SignedWindow{saturatingSub(LhsScaled->Lo, RhsScaled->Hi),
                             saturatingSub(LhsScaled->Hi, RhsScaled->Lo)},
                CdNum, CdDen};
        }
        // Two STEADY-CLOCK reads taken in program order. Neither is
        // anchored — a clock read has no position this walk states — but
        // their DIFFERENCE is ordered by the standard even so:
        // [time.clock.steady] (specifications/cpp/source/time.tex line
        // 3490) states "values of time_point never decrease as physical
        // time advances ... the clock may not be adjusted", so a read
        // taken LATER is never less than one taken EARLIER, and the
        // later-minus-earlier difference is never negative.
        //
        // Program order is read the only way this straight-line walk
        // can state it: both operands name locals of Body whose
        // initializers are steady_clock::now() calls, and the subtracted
        // one is DECLARED FIRST. That makes the standard's "as physical
        // time advances" concrete — the earlier declaration's read
        // happens first — without any claim about how far apart they
        // are, which is why only the LOWER bound is stated and the upper
        // stays open.
        //
        // No claim at all is made about a single read's own
        // time_since_epoch(): [time.clock.steady] orders two time_points
        // against each other and says NOTHING about where the epoch
        // sits, so a lone `t.time_since_epoch()` is not a non-negative
        // count on this clause's authority and is left to decline.
        if (std::optional<DurationWindow> Ordered =
                steadyOrderedDifference(TpOp))
          return *Ordered;

        // SAME CLOCK, DIFFERENT ANCHORS. The two positions are stated
        // against two different reference points, so their offsets do
        // not subtract against each other — but the difference is still
        // a DETERMINED set, and the set is every value the result's own
        // Rep admits.
        //
        // [time.point.general]: a `time_point<Clock, Duration>` holds a
        // duration measured from Clock's OWN epoch, and
        // [time.point.nonmember]'s operator- \returns
        // "lhs.time_since_epoch() - rhs.time_since_epoch()" — two counts
        // from ONE origin, subtracted. That the origin's value is
        // unspecified does not make the difference unread: it makes the
        // difference unconstrained. An unconstrained count of a
        // fixed-width Rep is the FULL Rep window, exactly the way any
        // other reader answers an unconstrained int32_t as
        // [-2147483648, 2147483647] rather than declining it.
        //
        // Both operands necessarily share one Clock — operator- is
        // declared only for a matching Clock pair, so a mismatched
        // spelling is ill-formed and never reaches this walk — but the
        // clock types are compared rather than assumed, so this states
        // the premise it relies on instead of inheriting it from the
        // frontend.
        //
        // This is the WIDEST true claim, never a substitute for a
        // narrower one: it is reached only after the shared-anchor path
        // above (which subtracts the offsets exactly) and the
        // steady-clock ordering path have both declined, so a guard that
        // does position both sides still produces its own tighter
        // window. A guard that positions ONE side narrows this full
        // window through the ordinary scalar-narrowing path the sink
        // already runs.
        //
        // Neither side's own POSITION is required. The cancellation is a
        // fact about the two operands' shared origin, not about either
        // offset, so a side whose position this reader never established
        // (`Lhs`/`Rhs` empty — an unreadable construction, a live clock
        // read) is covered by the same clause: it is still a count from
        // this Clock's epoch, and the difference of two such counts is
        // still a value of the result's own Rep. Requiring a position
        // here would decline exactly the operands the clause is about.
        //
        // steady_clock is left out. Its own premise — how far apart two
        // of its reads can sit — is the open question
        // steadyOrderedDifference just above answers only for the ORDERED
        // pair it recognizes, and widening the rest of its differences to
        // the full Rep here would answer past that reader rather than
        // through it.
        clang::QualType LhsClock = instantClock(TpOp->getArg(0)->getType());
        clang::QualType RhsClock = instantClock(TpOp->getArg(1)->getType());
        if (!LhsClock.isNull() && LhsClock == RhsClock &&
            LhsClock.getAsString().find("steady_clock") == std::string::npos) {
          std::optional<std::pair<int64_t, int64_t>> Period =
              durationPeriodRatio(TpOp->getType());
          std::optional<SignedWindow> RepWindow =
              differenceRepWindow(TpOp->getType());
          if (Period && RepWindow)
            return DurationWindow{*RepWindow, Period->first, Period->second};
        }

        // The instant difference is RECOGNIZED and still states no
        // window. Naming the gate here rather than letting the caller
        // report its generic "source is not an integer literal" is what
        // keeps the leaf on the operand that actually blocked: the
        // difference's own side whose position no guard established.
        // Which side, and why, is the resume brief for the ordering
        // rows — a `t == END` leaf pins one instant exactly, while an
        // ordering leaf leaves the offset open on the side the guard
        // does not state.
        declineInstantDifference(E, TpOp, Lhs, Rhs);
        ArithmeticRoots.insert(E);
        return std::nullopt;
      }
    }

    // `tp.time_since_epoch()` ([time.point.observer]: "Returns: d_",
    // the time_point's own stored duration, exactly) — the count FROM
    // THE EPOCH, so this observer reads a window only when the
    // receiver's own position is anchored AT the epoch (Anchor ==
    // nullptr — a `time_point{dur}` construction, whose
    // [time.point.cons] \effects "Initializes d_ with d" makes the
    // stored duration exactly that argument). A position stated
    // relative to a NAMED anchor carries no epoch-absolute count for
    // this observer to return, so it declines rather than reporting
    // the offset as if it were the epoch count. Recognized BEFORE the
    // duration_cast CallExpr branch below because a CXXMemberCallExpr
    // IS-A CallExpr and would otherwise fall past it to the
    // unrecognized-source decline.
    // `split.hours()` on a named `hh_mm_ss<Duration>` — the class's own
    // stored hour field. [time.hms.members]
    // (specifications/cpp/source/time.tex line 8581) states the observer
    // as "Returns: h_", and the CONSTRUCTOR
    // (time.tex lines 8537-8542) states what h_ holds: is-neg is
    // `d < Duration::zero()`, ABS_D is `-d` when that holds and `d`
    // otherwise, and `h_` is initialized with
    // `duration_cast<chrono::hours>(ABS_D)`.
    //
    // So the hour field is NOT bounded to [0, 23] on its own — a
    // twenty-six-hour duration gives 26. Its window is exactly the
    // constructor argument's own window, made non-negative by the ABS_D
    // step, then truncated to hours. A genuine time-of-day remainder is
    // where [0, 23] comes from, and it comes from the ARGUMENT (the
    // floor-remainder reader above states [0, 24h)), not from this
    // observer — which is why this reads the argument rather than
    // asserting a range of its own.
    if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(E)) {
      const auto *Method = Member->getMethodDecl();
      if (Method && simpleName(Method) == "hours" &&
          Member->getNumArgs() == 0) {
        if (const clang::Expr *Argument =
                hhMmSsConstructorArgument(Member->getImplicitObjectArgument())) {
          std::optional<DurationWindow> Source =
              sourceWindowOf(Argument, UseLoc);
          std::optional<std::pair<int64_t, int64_t>> ToRatio =
              durationPeriodRatio(Member->getType());
          if (Source && ToRatio) {
            // ABS_D: every value the argument admits, absolute. The
            // absolute-value image of [Lo, Hi] is [0, max(|Lo|, |Hi|)]
            // when the window straddles zero, and the endpoints
            // themselves swapped when it does not.
            int64_t Lo = Source->Window.Lo;
            int64_t Hi = Source->Window.Hi;
            SignedWindow Abs =
                Lo >= 0 ? SignedWindow{Lo, Hi}
                : Hi <= 0
                    ? SignedWindow{-Hi, -Lo}
                    : SignedWindow{0, std::max(-Lo, Hi)};
            // duration_cast<hours>: the truncated conversion
            // [time.duration.cast] states, the same one the
            // duration_cast arm below reads.
            if (std::optional<SignedWindow> Cast =
                    truncatedWindow(Abs, Source->Num, Source->Den,
                                    ToRatio->first, ToRatio->second))
              return DurationWindow{*Cast, ToRatio->first, ToRatio->second};
          }
        }
        return std::nullopt;
      }
      if (Method && simpleName(Method) == "time_since_epoch") {
        const clang::Expr *Receiver = Member->getImplicitObjectArgument();
        std::optional<InstantWindow> Instant =
            instantWindowOf(Receiver, UseLoc);
        if (Instant && Instant->Anchor == nullptr)
          return DurationWindow{Instant->Offset, Instant->Num, Instant->Den};

        // The receiver is positioned against a NAMED anchor (or against
        // nothing at all), so this observer has no epoch-absolute count
        // to hand back exactly. The count is still a count: [time.point.
        // observer] returns the stored `d_`, a duration<Rep, Period>
        // whose Rep holds it, so the value is UNCONSTRAINED over that
        // Rep rather than unread — the same reading the difference site
        // above gives two same-clock instants, applied to the one-sided
        // observer.
        //
        // steady_clock is deliberately excluded. [time.clock.steady]
        // orders two of its time_points against each other and states
        // NOTHING about where its epoch sits, and this file's own
        // difference reader already records that a lone
        // `t.time_since_epoch()` is not a non-negative count on that
        // clause's authority. Widening it to the full Rep here would
        // answer a question that clause leaves open, so the steady-clock
        // receiver keeps its decline exactly as it was.
        clang::QualType Clock = instantClock(Receiver->getType());
        if (!Clock.isNull() &&
            Clock.getAsString().find("steady_clock") == std::string::npos) {
          std::optional<std::pair<int64_t, int64_t>> Period =
              durationPeriodRatio(Member->getType());
          std::optional<SignedWindow> RepWindow =
              differenceRepWindow(Member->getType());
          if (Period && RepWindow)
            return DurationWindow{*RepWindow, Period->first, Period->second};
        }
        return std::nullopt;
      }
    }

    // `duration_cast<ToDuration>(source)` ([time.duration.cast]): the
    // source's own window, scaled by CF = ratio_divide<Period,
    // ToDuration::period> with the division TRUNCATED, which is what
    // that clause's own \returns computes on an integer representation
    // ([expr.mul]/4 — the algebraic quotient with any fractional part
    // discarded). truncatedWindow models that; scaledWindow is the
    // exact-only re-expression used where the conversion is internal to
    // this reader rather than written in the source, and requiring
    // exactness HERE threw away every window whose endpoints do not
    // divide evenly into the coarser Period — which is every window an
    // ordering guard on an instant leaves. Recognized by callee name
    // (the template's own instantiation always names duration_cast in
    // std::chrono regardless of which alias ToDuration sugars as), read
    // through isStdChronoFunction's DeclContext walk rather than a
    // printed qualified name — see that helper's own doc for what a
    // translation unit reopening `namespace std::chrono` does to the
    // printed form.
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(E)) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      if (isStdChronoFunction(Callee, "duration_cast") &&
          Call->getNumArgs() == 1) {
        std::optional<DurationWindow> Source =
            sourceWindowOf(Call->getArg(0), UseLoc);
        std::optional<std::pair<int64_t, int64_t>> ToRatio =
            durationPeriodRatio(Call->getType());
        if (Source && ToRatio) {
          std::optional<SignedWindow> Scaled =
              truncatedWindow(Source->Window, Source->Num, Source->Den,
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
        // A SOURCE-WRITTEN initializer only — an implicit
        // default-construct Init states no source (hasWrittenInitializer
        // below states the AST quirk).
        if (hasWrittenInitializer(*Var))
          return sourceWindowOf(Var->getInit(), UseLoc);
      }
    }

    return std::nullopt;
  }

  /// The sole argument a named `hh_mm_ss<Duration>` was CONSTRUCTED
  /// from, or nullptr. [time.hms.overview]'s class has one converting
  /// constructor, `constexpr explicit hh_mm_ss(Duration d)`
  /// (specifications/cpp/source/time.tex line 8527), so the object's
  /// whole content is a function of that one argument — which is what
  /// makes reading it here a derivation of the observers rather than a
  /// guess at their ranges.
  ///
  /// Only a LOCAL with an initializer is read: the construction has to
  /// be in view for its argument to be. A parameter, or a member, states
  /// no argument this walk can see, and declines.
  const clang::Expr *hhMmSsConstructorArgument(const clang::Expr *Receiver) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(peelToClassifiable(Receiver));
    if (!Ref)
      return nullptr;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->hasInit())
      return nullptr;
    const clang::Expr *Init = peelToClassifiable(Var->getInit());
    const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
    if (!Construct || Construct->getNumArgs() != 1)
      return nullptr;
    const clang::CXXRecordDecl *Record =
        Construct->getConstructor()->getParent();
    if (!Record || Record->getName() != "hh_mm_ss")
      return nullptr;
    return Construct->getArg(0);
  }

  /// A time_point expression's own position as an (Anchor, Offset)
  /// pair — see InstantWindow's own doc for why the anchor is symbolic.
  /// Reads exactly the shapes the standard states a position by:
  ///
  ///  - `time_point{dur}` ([time.point.cons]: "Initializes d_ with d")
  ///    — epoch-anchored (Anchor nullptr), Offset the argument's own
  ///    duration window.
  ///  - `tp + dur` / `dur + tp` / `tp - dur` ([time.point.nonmember]'s
  ///    own three overloads, each \returns
  ///    `CT(lhs.time_since_epoch() ± rhs)`) — the operand instant's own
  ///    Anchor unchanged, its Offset shifted by the duration's window.
  ///  - a DeclRefExpr to a time_point PARAMETER or a named time_point
  ///    (a `const` global anchor, a local): the name itself becomes the
  ///    Anchor at Offset zero — the position "exactly this instant" —
  ///    and every dominating guard comparing it against another
  ///    time_point expression then narrows that Offset
  ///    (instantParamOffsetAtUse below).
  ///
  /// Declines (std::nullopt) for every other shape — a live clock read
  /// (`system_clock::now()`, whose own instant no static window pins),
  /// a call result, a floor/round conversion this unit does not read.
  std::optional<InstantWindow> instantWindowOf(const clang::Expr *Root,
                                               clang::SourceLocation UseLoc) {
    if (!Root)
      return std::nullopt;
    // The one shared peel — a namespace-scope `const` instant's own
    // initializer arrives wrapped in ExprWithCleanups (the temporaries a
    // `sys_days{...}`/`REFERENCE + dur` initializer materializes need
    // destruction at the end of the full-expression), with
    // MaterializeTemporaryExpr around each such temporary in turn.
    const clang::Expr *E = peelToClassifiable(Root);

    // `tp ± dur` ([time.point.nonmember]) — the instant operand's own
    // position shifted by the duration operand's own window, both read
    // at the finer of the two Periods so the shift is exact.
    if (const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
      clang::OverloadedOperatorKind Op = OpCall->getOperator();
      if ((Op == clang::OO_Plus || Op == clang::OO_Minus) &&
          OpCall->getNumArgs() == 2) {
        bool LhsIsInstant = isChronoTimePoint(OpCall->getArg(0)->getType());
        bool RhsIsInstant = isChronoTimePoint(OpCall->getArg(1)->getType());
        // `dur + tp` is [time.point.nonmember]'s own second operator+
        // overload, whose \returns is literally "rhs + lhs" — the same
        // shift with the operands read the other way round. `dur - tp`
        // is not an operator the standard declares at all, so only the
        // instant-on-the-left spelling is read for OO_Minus.
        if (LhsIsInstant != RhsIsInstant &&
            (Op == clang::OO_Plus || LhsIsInstant)) {
          const clang::Expr *InstantArg =
              LhsIsInstant ? OpCall->getArg(0) : OpCall->getArg(1);
          const clang::Expr *DurationArg =
              LhsIsInstant ? OpCall->getArg(1) : OpCall->getArg(0);
          std::optional<InstantWindow> Base =
              instantWindowOf(InstantArg, UseLoc);
          std::optional<DurationWindow> Shift =
              sourceWindowOf(DurationArg, UseLoc);
          if (Base && Shift) {
            bool BaseFiner = static_cast<__int128>(Base->Num) * Shift->Den <=
                             static_cast<__int128>(Base->Den) * Shift->Num;
            int64_t CdNum = BaseFiner ? Base->Num : Shift->Num;
            int64_t CdDen = BaseFiner ? Base->Den : Shift->Den;
            std::optional<SignedWindow> BaseScaled = scaledWindow(
                Base->Offset, Base->Num, Base->Den, CdNum, CdDen);
            std::optional<SignedWindow> ShiftScaled = scaledWindow(
                Shift->Window, Shift->Num, Shift->Den, CdNum, CdDen);
            if (BaseScaled && ShiftScaled) {
              SignedWindow Moved =
                  Op == clang::OO_Plus
                      ? SignedWindow{
                            saturatingAdd(BaseScaled->Lo, ShiftScaled->Lo),
                            saturatingAdd(BaseScaled->Hi, ShiftScaled->Hi)}
                      : SignedWindow{
                            saturatingSub(BaseScaled->Lo, ShiftScaled->Hi),
                            saturatingSub(BaseScaled->Hi, ShiftScaled->Lo)};
              return InstantWindow{Base->Anchor, Moved, CdNum, CdDen};
            }
          }
        }
        return std::nullopt;
      }
    }

    // `time_point{dur}` ([time.point.cons]'s own `explicit
    // time_point(const duration& d)`, \effects "Initializes d_ with d")
    // — epoch-anchored, the argument's own window read directly. The
    // copy/converting constructor ([time.point.cons]'s own
    // `time_point(const time_point<clock, Duration2>&)`, \effects
    // "Initializes d_ with t.time_since_epoch()") passes the operand's
    // own position through unchanged, anchor included.
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E)) {
      if (Construct->getNumArgs() == 1) {
        const clang::Expr *Arg = Construct->getArg(0);
        if (isChronoTimePoint(Arg->getType()))
          return instantWindowOf(Arg, UseLoc);
        if (isChronoDuration(Arg->getType())) {
          std::optional<DurationWindow> Stored = sourceWindowOf(Arg, UseLoc);
          if (Stored)
            return InstantWindow{nullptr, Stored->Window, Stored->Num,
                                 Stored->Den};
        }
        return std::nullopt;
      }
    }

    // A named time_point — a parameter, a `const` global anchor, or a
    // local. The name IS the anchor, at offset zero; a local with a
    // time_point initializer resolves to that initializer's own
    // position instead, so a local spelled `auto end = REFERENCE +
    // milliseconds{151}` carries REFERENCE's anchor and the shifted
    // offset rather than becoming a second, unrelated anchor. Every
    // dominating guard comparing the name against another time_point
    // expression then narrows the offset.
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
      const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
      if (!Var || !isChronoTimePoint(Var->getType()))
        return std::nullopt;
      auto Cached = Instants.find(Var);
      if (Cached != Instants.end())
        return Cached->second;
      // A non-parameter with a READABLE initializer takes that
      // initializer's own position, so `END = REFERENCE +
      // milliseconds{151}` carries REFERENCE's anchor and the shifted
      // offset rather than becoming a second, unrelated anchor. An
      // initializer this walk cannot read — the anchor global's own
      // `sys_days{year{2024}/1/1}`, whose epoch count is a calendar
      // fact ChronoCalendar.cpp asks the kernel for and no duration
      // window here states — is NOT a decline: the name simply stays
      // its own anchor, which is exactly what a reference point is and
      // exactly what `t - REFERENCE` needs of it. That fall-through is
      // why this reads the initializer opportunistically rather than
      // requiring it.
      // A SOURCE-WRITTEN initializer only. `system_clock::time_point t;`
      // carries an implicit default-construct Init (hasWrittenInitializer
      // above states the AST quirk), which states no position and, read
      // here, made the whole arm decline instead of falling through to
      // the self-anchor reading below.
      if (!clang::isa<clang::ParmVarDecl>(Var) && hasWrittenInitializer(*Var)) {
        std::optional<InstantWindow> FromInit =
            instantWindowOf(Var->getInit(), UseLoc);
        if (FromInit)
          return FromInit;
      }
      // A guard comparing this name against ANOTHER instant restates
      // the name's position against THAT instant's own anchor —
      // `t == END`, with END itself at REFERENCE + 151ms, puts t at
      // (REFERENCE, [151, 151]). That RE-ANCHORING is what makes two
      // positions comparable at all, and it is the only way a
      // parameter — which has no anchor of its own — ever acquires one.
      // instantOffsetAtUse below performs it.
      if (std::optional<InstantWindow> Guarded =
              instantOffsetAtUse(*Var, UseLoc))
        return *Guarded;
      // No guard restates it, so the name is its OWN anchor at offset
      // zero: "exactly this instant". That is what a reference point
      // like REFERENCE is, and it is exactly what makes
      // `t - REFERENCE` derivable once t re-anchors onto REFERENCE.
      //
      // The Period is the time_point's OWN stored duration's period,
      // read off its second template argument — never a hardcoded 1/1.
      // A zero offset scales to zero in any period, so the value is
      // unaffected, but the RATIO is what every later comparison and
      // difference converts against, and stating seconds where the
      // type holds microseconds makes those conversions wrong.
      std::pair<int64_t, int64_t> Period = instantPeriod(Var->getType());
      return InstantWindow{Var, SignedWindow{0, 0}, Period.first,
                           Period.second};
    }

    return std::nullopt;
  }

  /// True when Var carries an initializer the SOURCE actually wrote.
  ///
  /// A class-typed local declared with no initializer at all —
  /// `std::chrono::system_clock::time_point t;`, whose value is filled
  /// later by `in >> std::chrono::parse(...)` — still carries an Init in
  /// the AST: clang builds an IMPLICIT zero-argument CXXConstructExpr for
  /// the default constructor. `hasInit()` is therefore true for a
  /// declaration that states no source of its own, and reading that
  /// implicit construct as an initializer derives nothing and then
  /// CACHES the nothing.
  ///
  /// The test is the same one DeclaredJudgment/Pattern/Derive.cpp's own
  /// hasSourceWrittenInitializer applies, for the same AST quirk: a
  /// non-CXXConstructExpr Init is source-written by construction, a
  /// construct with arguments is written, and a zero-argument construct
  /// is written only when the source spelled `()`/`{}` (a valid parens
  /// or brace range).
  static bool hasWrittenInitializer(const clang::VarDecl &Var) {
    if (!Var.hasInit())
      return false;
    const auto *Construct =
        clang::dyn_cast<clang::CXXConstructExpr>(Var.getInit());
    if (!Construct)
      return true;
    if (Construct->getNumArgs() > 0)
      return true;
    return Construct->getParenOrBraceRange().isValid();
  }

  bool VisitVarDecl(clang::VarDecl *Var) {
    // A declaration with no SOURCE-WRITTEN initializer states no source
    // for this walk to read, and caching a decline against it is worse
    // than not visiting it: instantWindowOf's own DeclRefExpr arm
    // consults Instants FIRST, so a cached nothing shadows the
    // self-anchor reading a name with no derivable position is entitled
    // to — "exactly this instant", at offset zero against itself, which
    // is what makes `t - REFERENCE` a difference of two positioned
    // operands at all. The name is left uncached so that reading applies.
    if (!Var->isLocalVarDecl() || !hasWrittenInitializer(*Var))
      return true;
    if (isChronoDuration(Var->getType())) {
      Windows[Var] = sourceWindowOf(Var->getInit(), Var->getBeginLoc());
      return true;
    }
    if (isChronoTimePoint(Var->getType()))
      Instants[Var] = instantWindowOf(Var->getInit(), Var->getBeginLoc());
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
    // The SAME peel sourceWindowOf ran when it recorded into
    // ArithmeticRoots — the set is keyed by the peeled pointer, so any
    // weaker peel here looks the wrong expression up and misses.
    const clang::Expr *E = peelToClassifiable(Root);
    if (ArithmeticRoots.contains(E))
      return true;
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
        if (hasWrittenInitializer(*Var))
          return isArithmeticSource(Var->getInit());
      }
    }
    return false;
  }

  /// True when Root's own source IS, or wraps, a subtraction between
  /// two time_points — the `t - REFERENCE` shape, whether written bare
  /// or inside the `duration_cast<milliseconds>(...)` every fixture
  /// spells it inside.
  ///
  /// isArithmeticSource just above cannot answer this: it matches the
  /// EXACT expression the classifier recorded, and what it recorded for
  /// these rows is the inner difference, while the `.count()` receiver
  /// is the duration_cast around it. So this looks through that one
  /// call and through a local's initializer, the same two peels
  /// sourceWindowOf itself takes.
  bool namesInstantDifference(const clang::Expr *Root) {
    // The SAME peel sourceWindowOf takes. The temporary-wrapper half is
    // what makes this true at a `duration_cast<...>(t - REFERENCE)`
    // receiver: the difference sits under a MaterializeTemporaryExpr
    // inside that call, and without peeling it this answered false and
    // the printed sentence fell through to the constructor-argument one
    // while the trace named the instant gate.
    const clang::Expr *E = peelToClassifiable(Root);
    if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
      if (Op->getOperator() == clang::OO_Minus && Op->getNumArgs() == 2 &&
          isChronoTimePoint(Op->getArg(0)->getType()) &&
          isChronoTimePoint(Op->getArg(1)->getType()))
        return true;
    }
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(E)) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      if (isStdChronoFunction(Callee, "duration_cast") &&
          Call->getNumArgs() == 1)
        return namesInstantDifference(Call->getArg(0));
    }
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        if (hasWrittenInitializer(*Var))
          return namesInstantDifference(Var->getInit());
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

    // The DISPATCH seam for this in-file walk's own answer about this
    // `.count()` call, mirroring ChronoInstant.cpp's checkChronoInstants:
    // opened per call rather than per function, since without a span
    // open declineSpan writes onto no span at all — the
    // chrono-duration-source-not-literal Report below (and its sibling
    // gates) then reported an undetermined whose trace carried no
    // declined span, a reported undetermined always naming a blocking
    // construct that this span is where it gets written down.
    SpanScope Span("chrono-duration-window", Call);

    std::optional<DurationWindow> Source =
        sourceWindowOf(Base, Call->getBeginLoc());
    // An instant source is positioned by a guard on the INSTANT, and
    // that guard encloses where the count is USED, never where it is
    // computed. `int32_t offset_ms = duration_cast<milliseconds>(d -
    // REFERENCE).count();` sits ABOVE `if (offset_ms >= 0 && d <
    // CUTOFF) { ... offset_ms ... }` — A6.guard.lt's own shape — so
    // reading this call at its own position finds no guard at all and
    // the difference states nothing, while the very same difference read
    // under the guards enclosing the use re-anchors `d` onto REFERENCE
    // and states the offset exactly.
    //
    // The export chronoDurationCountWindow already takes the sink's own
    // enclosing conditions for exactly this reason (its SiteConditions
    // parameter). This in-file walk had no such list and so reported
    // undetermined at a position the sink derivation resolves — two
    // readers of one construct disagreeing. So when the plain read finds
    // nothing, it is retried under the guards enclosing the uses of the
    // local this count initializes, the same conditions the sink reader
    // would hand in.
    //
    // Only the in-file walk retries. The export already receives the
    // sink's own conditions from its caller, and swapping them out here
    // would drop the very list it was handed.
    if (!Source && SiteConditions.empty()) {
      SiteConditionsRetry = conditionsAroundUsesOfCountResult(Call);
      if (!SiteConditionsRetry.empty()) {
        SiteConditions = SiteConditionsRetry;
        Source = sourceWindowOf(Base, Call->getBeginLoc());
        SiteConditions = {};
      }
      SiteConditionsRetry.clear();
    }
    if (Source) {
      // The determined path: count() returns rep_ exactly
      // ([time.duration.observer]) — Source->Window is that count,
      // already in the receiver's own Period (every derivation above
      // that changes Period — duration_cast, a `+`/`-` sum's own CD —
      // returns the window already converted, so no further scaling
      // happens here).
      Span.answered(declared_judgment::windowSpelling(Source->Window));
      recordRefinedWindow(Call->getSourceRange(), Source->Window,
                          Base->getType().getAsString());
      return true;
    }

    // Both sentences go through projectedSentence: a step BELOW this
    // reporter — the instant difference, which names which operand's
    // position was open and why — recorded a deeper span, and the
    // specification makes the deepest declined span's projection the
    // printed sentence so the two carriers cannot drift. Untraced, the
    // projection is empty and each site's own sentence stands.
    // An instant difference (`t - REFERENCE`) is checked FIRST, ahead
    // of the duration-arithmetic and constructor sentences below.
    // Neither of those describes it: it holds no constructor argument at
    // all, and its operands are time_points rather than the two
    // durations the arithmetic sentence names — yet it lands in
    // ArithmeticRoots alongside them, so without this check it took the
    // duration sentence, and through the duration_cast the fixtures
    // spell it inside, the constructor one.
    //
    // The gate has to be named at THIS site rather than left to the
    // deeper span the difference already recorded, because
    // projectedSentence reads that deeper leaf only when a trace is
    // installed: an untraced run — which is what the printed
    // diagnostics come from — returns this site's own sentence
    // untouched. So the two carriers disagreed at every one of these
    // positions, the trace naming the instant gate and the diagnostic
    // naming a constructor argument that does not exist. Naming the
    // shape here makes the printed sentence true with or without a
    // trace.
    if (namesInstantDifference(Base)) {
      Report(Call->getBeginLoc(),
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "chrono-instant-difference-not-positioned", Call,
                     Base,
                     "a difference of two instants whose positions this "
                     "reader could not state against one anchor")));
      return true;
    }
    if (isArithmeticSource(Base)) {
      Report(Call->getBeginLoc(),
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "chrono-duration-arithmetic-not-derived", Call,
                     Base,
                     "a +/- between two durations, at least one of "
                     "whose own windows this unit could not derive")));
      return true;
    }
    Report(Call->getBeginLoc(),
           "undetermined: " +
               projectedSentence(declineSpan(
                   Context, "chrono-duration-source-not-literal", Call, Base,
                   "a constructor argument that is not an integer "
                   "literal")));
    return true;
  }

private:
  /// The full window a duration type's own Rep admits — the set an
  /// UNCONSTRAINED count of that duration ranges over.
  ///
  /// [time.duration.general]'s `duration<Rep, Period>` stores its count
  /// in Rep, so a count this reader holds no bound on is exactly every
  /// value Rep holds — read off the FIRST template argument the same
  /// way durationParamWindowAtUse below reads a parameter's declared
  /// Rep window, through the one signedIntegerWindow the rest of the
  /// tree reads any other integer type's window with. std::nullopt when
  /// the type is not a duration specialization with a fixed-width
  /// signed Rep, which leaves the caller's decline exactly as it was.
  std::optional<SignedWindow> differenceRepWindow(clang::QualType DurationType) {
    clang::QualType Canonical = DurationType.getCanonicalType();
    const auto *Record = Canonical->getAsCXXRecordDecl();
    const auto *Specialization =
        Record ? clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record)
               : nullptr;
    if (!Specialization || Specialization->getTemplateArgs().size() != 2 ||
        Specialization->getTemplateArgs()[0].getKind() !=
            clang::TemplateArgument::Type)
      return std::nullopt;
    return signedIntegerWindow(
        Context, Specialization->getTemplateArgs()[0].getAsType());
  }

  /// `later - earlier` between two steady_clock reads taken in program
  /// order — the ONE instant difference this walk states without either
  /// side carrying a position.
  ///
  /// [time.clock.steady] (specifications/cpp/source/time.tex line 3490)
  /// states that a steady_clock's time_points never decrease as
  /// physical time advances and that the clock may not be adjusted.
  /// Both operands must therefore name locals of Body initialized
  /// directly by `std::chrono::steady_clock::now()`, with the
  /// SUBTRACTED one declared first — its read happens earlier, so the
  /// difference is at least zero.
  ///
  /// The window is [0, open]: the clause bounds the difference BELOW
  /// and states nothing about how much time passed, so the upper side
  /// stays the int64 extreme the rest of this file spells an open side
  /// with. Neither local may be reassigned anywhere in Body, or the
  /// value subtracted is not the one the declaration order speaks
  /// about. Returns nothing for every other shape, leaving the decline
  /// exactly as it was.
  std::optional<DurationWindow>
  steadyOrderedDifference(const clang::CXXOperatorCallExpr *TpOp) {
    if (!Body)
      return std::nullopt;

    auto steadyLocal = [&](const clang::Expr *Side) -> const clang::VarDecl * {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Side->IgnoreParenImpCasts());
      if (!Ref)
        return nullptr;
      const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
      if (!Var || !Var->isLocalVarDecl() || !Var->hasInit())
        return nullptr;
      return isSteadyClockNow(Var->getInit()) ? Var : nullptr;
    };

    const clang::VarDecl *Later = steadyLocal(TpOp->getArg(0));
    const clang::VarDecl *Earlier = steadyLocal(TpOp->getArg(1));
    if (!Later || !Earlier || Later == Earlier)
      return std::nullopt;

    // Program order: the SUBTRACTED read must be declared first.
    clang::SourceManager &SM = Context.getSourceManager();
    if (!SM.isBeforeInTranslationUnit(Earlier->getBeginLoc(),
                                      Later->getBeginLoc()))
      return std::nullopt;

    // Neither name may be written after its declaration, or the values
    // being subtracted are not the two ordered reads.
    llvm::DenseSet<const clang::VarDecl *> Both{Later, Earlier};
    NamesWrittenVisitor Writes(Both);
    Writes.TraverseStmt(const_cast<clang::CompoundStmt *>(Body));
    if (Writes.Written)
      return std::nullopt;

    std::optional<std::pair<int64_t, int64_t>> Period =
        durationPeriodRatio(TpOp->getType());
    if (!Period)
      return std::nullopt;
    return DurationWindow{
        SignedWindow{0, std::numeric_limits<int64_t>::max()}, Period->first,
        Period->second};
  }

  /// The conditions of every top-level `if` in Body whose THEN-branch
  /// contains a READ of the local this `.count()` call initializes.
  ///
  /// A `.count()` on an instant difference is computed at the
  /// declaration and CONSUMED under a guard: `int32_t offset_ms = ...
  /// (d - REFERENCE).count();` then `if (offset_ms >= 0 && d < CUTOFF)
  /// { ... offset_ms ... }`. The guard states `d`'s position, which is
  /// what the difference needs, and it holds at the read even though it
  /// does not enclose the declaration. Sound for the same reason
  /// LocalWindow.cpp's own localVarWindowAtUse states: the initializer
  /// is a function of the names it read, so a fact true of those names
  /// at the read is true of the value bound from them — and the names
  /// here (a by-value time_point parameter, a `const` global anchor)
  /// are checked unwritten below before any condition is returned.
  ///
  /// Empty whenever the call does not initialize a local, whenever no
  /// such guard exists, or whenever any name the receiver reads is
  /// assigned anywhere in Body — each of which leaves the walk reading
  /// exactly as it did before.
  std::vector<const clang::Expr *>
  conditionsAroundUsesOfCountResult(const clang::CXXMemberCallExpr *Call) {
    std::vector<const clang::Expr *> Conditions;
    if (!Body)
      return Conditions;

    // The local this count initializes — the declaration whose
    // initializer contains this very call.
    const clang::VarDecl *Bound = nullptr;
    for (const clang::Stmt *S : Body->body()) {
      const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
      if (!DS || !DS->isSingleDecl())
        continue;
      const auto *Var = clang::dyn_cast<clang::VarDecl>(DS->getSingleDecl());
      if (!Var || !Var->hasInit())
        continue;
      if (containsExpr(Var->getInit(), Call)) {
        Bound = Var;
        break;
      }
    }
    if (!Bound)
      return Conditions;

    // Every name the receiver reads must be unwritten across the whole
    // body, or the value bound at the declaration is not the value the
    // guard speaks about.
    NamesReadVisitor Reads;
    Reads.TraverseStmt(
        const_cast<clang::Expr *>(Call->getImplicitObjectArgument()));
    if (!Reads.Names.empty()) {
      NamesWrittenVisitor Writes(Reads.Names);
      Writes.TraverseStmt(const_cast<clang::CompoundStmt *>(Body));
      if (Writes.Written)
        return Conditions;
    }

    for (const clang::Stmt *S : Body->body()) {
      const auto *If = clang::dyn_cast<clang::IfStmt>(S);
      if (!If || !If->getCond() || !If->getThen())
        continue;
      if (readsName(If->getThen(), Bound))
        Conditions.push_back(If->getCond());
    }
    return Conditions;
  }

  /// True when Needle occurs anywhere under Root.
  static bool containsExpr(const clang::Stmt *Root, const clang::Stmt *Needle) {
    if (!Root)
      return false;
    if (Root == Needle)
      return true;
    for (const clang::Stmt *Child : Root->children())
      if (containsExpr(Child, Needle))
        return true;
    return false;
  }

  /// True when Root reads the name Var anywhere under it.
  static bool readsName(const clang::Stmt *Root, const clang::VarDecl *Var) {
    if (!Root)
      return false;
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Root))
      if (Ref->getDecl() == Var)
        return true;
    for (const clang::Stmt *Child : Root->children())
      if (readsName(Child, Var))
        return true;
    return false;
  }

  /// Every VarDecl an expression reads — the twin of LocalWindow.cpp's
  /// own ReadNamesVisitor, spelled here rather than exported across the
  /// two units the same way this file already duplicates the small
  /// std::stoi fact its header doc names.
  class NamesReadVisitor
      : public clang::RecursiveASTVisitor<NamesReadVisitor> {
  public:
    bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        Names.insert(Var);
      return true;
    }
    llvm::DenseSet<const clang::VarDecl *> Names;
  };

  /// True when any name in Names is assigned, compound-assigned,
  /// incremented, decremented, or has its address taken.
  class NamesWrittenVisitor
      : public clang::RecursiveASTVisitor<NamesWrittenVisitor> {
  public:
    explicit NamesWrittenVisitor(
        const llvm::DenseSet<const clang::VarDecl *> &Names)
        : Names(Names) {}

    bool VisitBinaryOperator(clang::BinaryOperator *BO) {
      if (BO->isAssignmentOp())
        noteIfNamed(BO->getLHS());
      return true;
    }
    bool VisitUnaryOperator(clang::UnaryOperator *UO) {
      if (UO->isIncrementDecrementOp() || UO->getOpcode() == clang::UO_AddrOf)
        noteIfNamed(UO->getSubExpr());
      return true;
    }

    bool Written = false;

  private:
    void noteIfNamed(const clang::Expr *E) {
      const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
      if (!Ref)
        return;
      const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
      if (Var && Names.contains(Var))
        Written = true;
    }

    const llvm::DenseSet<const clang::VarDecl *> &Names;
  };

  /// Names the gate a RECOGNIZED time_point difference failed, on the
  /// side that failed it. `a - b` reduces to the two positions'
  /// `time_since_epoch()` counts ([time.point.arithmetic]), so it states
  /// a window only when both sides are positioned against ONE anchor and
  /// each side's offset converts into their common Period. Three ways it
  /// is not, each named separately — a generic "the source is not an
  /// integer literal" at the caller localizes to the whole `.count()`
  /// call and says nothing about which instant was unread.
  ///
  /// An INTERVAL offset is not one of them. An ordering guard (`START <=
  /// t && t < END`) leaves a genuine interval where an equality guard
  /// (`t == END`) leaves a zero-width one, and both subtract
  /// endpoint-wise: the difference of [a, b] and [c, d] is [a-d, b-c],
  /// which is exactly what the pair above computes. What remains is a
  /// side whose offset does not convert into the common Period — the
  /// two sides' Periods are the finer of the pair, which
  /// [time.traits.specializations] reaches "without requiring a division
  /// operation", so this is a Period one side did not resolve at all
  /// rather than a rounding.
  void declineInstantDifference(const clang::Expr *Site,
                                const clang::CXXOperatorCallExpr *TpOp,
                                const std::optional<InstantWindow> &Lhs,
                                const std::optional<InstantWindow> &Rhs) {
    const clang::Expr *LhsArg = TpOp->getArg(0);
    const clang::Expr *RhsArg = TpOp->getArg(1);
    // The difference is a STEP of the derivation, below the dispatcher
    // that opened the enclosing span, so it records its own span: a
    // decline written onto the enclosing span would replace the
    // dispatcher's own reading instead of deepening it, and the leaf the
    // projection reads must be this step, not its parent.
    SpanScope Step("chrono-instant-difference", Site);
    if (!Lhs) {
      declineSpan(Context, "instant-position-not-established", Site, LhsArg,
                  "no position — the instant is anchored by no guard this "
                  "reader read");
      return;
    }
    if (!Rhs) {
      declineSpan(Context, "instant-position-not-established", Site, RhsArg,
                  "no position — the instant is anchored by no guard this "
                  "reader read");
      return;
    }
    if (Lhs->Anchor != Rhs->Anchor) {
      declineSpan(Context, "instant-anchors-differ", Site, RhsArg,
                  "a position against a different anchor than the left "
                  "operand's — the unknown epoch count cancels only "
                  "between two offsets from ONE anchor");
      return;
    }
    // Both anchored on one instant, and still no window: one side's
    // offset does not convert into the two sides' common Period. That
    // Period is the finer of the pair, which both sides reach with no
    // division at all ([time.traits.specializations]), so the side that
    // failed is one whose own Period this reader did not resolve —
    // recomputed here the same way the pair above computes it, so the
    // sentence names the operand that actually blocked rather than
    // guessing at one.
    const bool LhsFiner = static_cast<__int128>(Lhs->Num) * Rhs->Den <=
                          static_cast<__int128>(Lhs->Den) * Rhs->Num;
    const int64_t CdNum = LhsFiner ? Lhs->Num : Rhs->Num;
    const int64_t CdDen = LhsFiner ? Lhs->Den : Rhs->Den;
    const bool LhsBlocked =
        !scaledWindow(Lhs->Offset, Lhs->Num, Lhs->Den, CdNum, CdDen);
    const clang::Expr *Blocked = LhsBlocked ? LhsArg : RhsArg;
    const InstantWindow &BlockedSide = LhsBlocked ? *Lhs : *Rhs;
    declineSpan(Context, "instant-offset-period-not-converted", Site, Blocked,
                "the offset window " +
                    declared_judgment::windowSpelling(BlockedSide.Offset) +
                    " — this side's own tick period does not convert into "
                    "the period the two sides share, which the difference "
                    "is stated in");
  }

  /// Narrows Position — a named instant's own offset from its anchor,
  /// entering at the zero-width [0, 0] "exactly this instant" the
  /// caller seeds — by every dominating guard comparing that name
  /// against another time_point expression. [time.point.comparisons]
  /// states each such comparison as the SAME comparison on the two
  /// `time_since_epoch()` durations, so a guard `START <= t && t < END`
  /// bounds t's own offset from START's anchor by START's and END's own
  /// offsets from the same anchor — the anchor's unknown epoch count
  /// cancelling out of each bound exactly the way it cancels out of a
  /// difference.
  ///
  /// Reads the same two guard shapes durationParamWindowAtUse reads
  /// (THEN-branch enclosure, and a top-level early-return guard whose
  /// fall-through proves the condition false), over the same nested
  /// descent, so an instant guard and a duration guard are narrowed by
  /// one discipline rather than two.
  std::optional<InstantWindow>
  instantOffsetAtUse(const clang::VarDecl &Named,
                     clang::SourceLocation UseLoc) {
    // Guard against a name re-entering its own resolution: reading a
    // guard leaf calls instantWindowOf on the OTHER side, which may
    // name this same variable again through a chain of `const`
    // initializers. The set is unwound on the way out.
    if (!ResolvingInstants.insert(&Named).second)
      return std::nullopt;
    struct Unwind {
      llvm::DenseSet<const clang::VarDecl *> &Set;
      const clang::VarDecl *Key;
      ~Unwind() { Set.erase(Key); }
    } Unwinder{ResolvingInstants, &Named};

    // Every guard leaf that restates Named's position, collected first
    // and reconciled after: a leaf gives BOTH an anchor (the other
    // side's own) and a bound, and only leaves agreeing on one anchor
    // can be combined — a `START <= t` and a `t < END` stated against
    // the same REFERENCE compose into one window, while a leaf against
    // an unrelated instant states nothing this reader can join.
    std::optional<InstantWindow> Found;
    auto readLeaf = [&](const clang::Expr *Cond, bool Truth) {
      narrowInstantByCondition(Cond, Named, Found, Truth);
    };

    clang::SourceManager &SM = Context.getSourceManager();
    clang::SourceRange UseRange(UseLoc, UseLoc);
    auto dominatesUse = [&](const clang::Stmt *S) {
      return S->getSourceRange().fullyContains(UseRange);
    };
    auto precedesUse = [&](const clang::Stmt *S) {
      return SM.isBeforeInTranslationUnit(S->getEndLoc(), UseLoc);
    };
    if (Body) {
      std::function<void(const clang::CompoundStmt *)> narrowFromBlock =
          [&](const clang::CompoundStmt *Block) {
            for (const clang::Stmt *S : Block->body()) {
              const auto *If = clang::dyn_cast<clang::IfStmt>(S);
              if (!If || !If->getCond())
                continue;
              if (If->getThen() && dominatesUse(If->getThen())) {
                readLeaf(If->getCond(), /*Truth=*/true);
                if (const auto *Nested =
                        clang::dyn_cast<clang::CompoundStmt>(If->getThen()))
                  narrowFromBlock(Nested);
                continue;
              }
              if (!If->getElse() && If->getThen() &&
                  thenAlwaysReturns(If->getThen()) && precedesUse(If))
                readLeaf(If->getCond(), /*Truth=*/false);
            }
          };
      narrowFromBlock(Body);
    }

    // The guards enclosing the SINK, handed in by the caller. A local
    // whose initializer computes an instant difference is DECLARED
    // before the guard that bounds it (`offset_ms` at line 18,
    // `if (START <= t && t < END)` at line 20 — A6.guard.band's own
    // shape), so the body walk above, which reads only guards enclosing
    // the INITIALIZER, sees none of them. The caller's own enclosing-
    // condition list is the sink's position stated directly, the same
    // list assignedValueWindow (WindowNarrowing/LocalWindow.cpp)
    // already threads for a scalar RHS.
    for (const clang::Expr *Cond : SiteConditions)
      readLeaf(Cond, /*Truth=*/true);
    return Found;
  }

  /// Restates Named's own position from every leaf comparison Cond
  /// proves TRUE (Truth) or FALSE (!Truth) about it, accumulating into
  /// Found. `&&`/`||`/`!` compose exactly the way
  /// narrowDurationWindowByCondition composes them (a conjunction under
  /// truth narrows by either leaf; under falsity narrows nothing) — the
  /// same De Morgan asymmetry, not a second reading of it.
  ///
  /// A leaf `Named <op> Other` does TWO things at once, because a
  /// time_point comparison is [time.point.comparisons]'s own reduction
  /// to the two `time_since_epoch()` counts: it ANCHORS Named onto
  /// Other's own anchor (this is the only way a parameter, which has no
  /// anchor of its own, ever acquires one), and it BOUNDS Named's
  /// offset from that anchor by Other's own offset. The first leaf
  /// therefore seeds Found — the anchor it names, at the full width the
  /// Rep admits — and every later leaf agreeing on that same anchor
  /// tightens the offset. A leaf naming a DIFFERENT anchor states a
  /// relation this reader cannot join to the ones already held, so it
  /// is left unread rather than overwriting them.
  void narrowInstantByCondition(const clang::Expr *Cond,
                                const clang::VarDecl &Named,
                                std::optional<InstantWindow> &Found,
                                bool Truth) {
    const clang::Expr *Stripped =
        peelFunctionalCast(Cond->IgnoreParenImpCasts());

    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
      if (BO->getOpcode() == clang::BO_LAnd) {
        if (Truth) {
          narrowInstantByCondition(BO->getLHS(), Named, Found, Truth);
          narrowInstantByCondition(BO->getRHS(), Named, Found, Truth);
        }
        return;
      }
      if (BO->getOpcode() == clang::BO_LOr) {
        if (!Truth) {
          narrowInstantByCondition(BO->getLHS(), Named, Found, Truth);
          narrowInstantByCondition(BO->getRHS(), Named, Found, Truth);
        }
        return;
      }
    }
    if (const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped)) {
      if (Not->getOpcode() == clang::UO_LNot) {
        narrowInstantByCondition(Not->getSubExpr(), Named, Found, !Truth);
        return;
      }
    }

    // A time_point ORDERING comparison in C++20 is a
    // CXXRewrittenBinaryOperator: [time.point.comparisons] declares
    // `operator<=>` for time_point, so `a < b` is REWRITTEN as
    // `(a <=> b) < 0` ([over.match.oper]'s own rewritten-candidate
    // rule). The AST node is therefore an outer CXXOperatorCallExpr for
    // the `< 0` against a strong_ordering, wrapping the real `<=>`
    // CXXOperatorCallExpr on the two instants. getSemanticForm()
    // returns exactly that outer shape, and getDecomposedForm() hands
    // back the ORIGINAL spelling's operator and its two operands
    // directly — the shape this reader wants — so the rewritten node is
    // decomposed here rather than the `<=>`-against-zero pair being
    // re-derived. `==`/`!=` are rewritten too (from `operator==`), and
    // decompose the same way.
    clang::OverloadedOperatorKind SpelledOp = clang::OO_None;
    const clang::Expr *LeftArg = nullptr;
    const clang::Expr *RightArg = nullptr;
    if (const auto *Rewritten =
            clang::dyn_cast<clang::CXXRewrittenBinaryOperator>(Stripped)) {
      clang::CXXRewrittenBinaryOperator::DecomposedForm Decomposed =
          Rewritten->getDecomposedForm();
      switch (Decomposed.Opcode) {
      case clang::BO_LT: SpelledOp = clang::OO_Less; break;
      case clang::BO_LE: SpelledOp = clang::OO_LessEqual; break;
      case clang::BO_GT: SpelledOp = clang::OO_Greater; break;
      case clang::BO_GE: SpelledOp = clang::OO_GreaterEqual; break;
      case clang::BO_EQ: SpelledOp = clang::OO_EqualEqual; break;
      case clang::BO_NE: SpelledOp = clang::OO_ExclaimEqual; break;
      default: return;
      }
      LeftArg = const_cast<clang::Expr *>(Decomposed.LHS);
      RightArg = const_cast<clang::Expr *>(Decomposed.RHS);
    } else if (const auto *Direct =
                   clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped)) {
      // A non-rewritten spelling (`==` where the class declares it
      // directly) is a plain CXXOperatorCallExpr on the two operands.
      if (Direct->getNumArgs() != 2)
        return;
      SpelledOp = Direct->getOperator();
      LeftArg = Direct->getArg(0);
      RightArg = Direct->getArg(1);
    } else {
      return;
    }
    if (!LeftArg || !RightArg)
      return;

    bool NamedOnLeft;
    const clang::Expr *OtherSide;
    const auto *LeftRef = clang::dyn_cast<clang::DeclRefExpr>(
        LeftArg->IgnoreParenImpCasts());
    const auto *RightRef = clang::dyn_cast<clang::DeclRefExpr>(
        RightArg->IgnoreParenImpCasts());
    if (LeftRef && LeftRef->getDecl() == &Named) {
      NamedOnLeft = true;
      OtherSide = RightArg;
    } else if (RightRef && RightRef->getDecl() == &Named) {
      NamedOnLeft = false;
      OtherSide = LeftArg;
    } else {
      return;
    }
    if (!isChronoTimePoint(OtherSide->getType()))
      return;

    std::optional<InstantWindow> Other =
        instantWindowOf(OtherSide, Cond->getBeginLoc());
    // A windowed other side states no ONE bound to apply.
    if (!Other || Other->Offset.Lo != Other->Offset.Hi)
      return;
    // The other side must not be anchored on a name whose own position
    // is still being resolved further up this call chain. Such a name
    // reached its self-anchored fallback only because the re-entrancy
    // guard cut its guard reading short, so it names a position that is
    // not yet established — anchoring onto it would fix Named against a
    // reference point the walk has not actually derived. (`REFERENCE <=
    // t` read while resolving t: the leaf resolves REFERENCE, whose own
    // guard reading names t, which is mid-resolution and falls back to
    // self-anchoring — so REFERENCE would come back anchored on t
    // rather than on itself.)
    if (Other->Anchor && ResolvingInstants.contains(Other->Anchor))
      return;

    // Seed on the first readable leaf: Named sits at Other's own
    // anchor, UNBOUNDED in both directions, and the bound below then
    // narrows whichever side the leaf states. The Period is Other's, so
    // both sides of every later comparison are already stated in one
    // unit.
    //
    // The open sides are spelled as the int64 EXTREMES, not a fraction
    // of them: scaledWindow reads an extreme as "open in every Period"
    // and passes it through, while any other sentinel is a count it
    // must scale exactly — and a scaled-down sentinel is never exact,
    // which silently declined every one-sided instant guard.
    if (!Found)
      Found = InstantWindow{Other->Anchor,
                            SignedWindow{std::numeric_limits<int64_t>::min(),
                                         std::numeric_limits<int64_t>::max()},
                            Other->Num, Other->Den};
    // A later leaf against a DIFFERENT anchor relates Named to an
    // instant this reader holds no position for — unread, never
    // overwriting the anchor already established.
    if (Found->Anchor != Other->Anchor)
      return;
    std::optional<SignedWindow> Converted = scaledWindow(
        Other->Offset, Other->Num, Other->Den, Found->Num, Found->Den);
    if (!Converted)
      return;

    clang::BinaryOperatorKind Op2;
    switch (SpelledOp) {
    case clang::OO_Less: Op2 = clang::BO_LT; break;
    case clang::OO_LessEqual: Op2 = clang::BO_LE; break;
    case clang::OO_Greater: Op2 = clang::BO_GT; break;
    case clang::OO_GreaterEqual: Op2 = clang::BO_GE; break;
    case clang::OO_EqualEqual: Op2 = clang::BO_EQ; break;
    case clang::OO_ExclaimEqual: Op2 = clang::BO_NE; break;
    default: return;
    }
    applyScalarBound(Found->Offset, Op2, Converted->Lo, NamedOnLeft, Truth);
  }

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

    // Walks one statement list, then DESCENDS into the then-branch of
    // every guard that encloses the use. A fixture's own guards nest —
    // `if (d.count()) { if (d.count() == 175) { ... } }` (A6.guard.
    // truthy's shape) puts the bound that actually pins the value on
    // the INNER if, which a single pass over Body's top-level list
    // never visits. Every enclosing then-branch's condition holds at
    // the use, so each contributes its own narrowing.
    std::function<void(const clang::CompoundStmt *)> narrowFromBlock =
        [&](const clang::CompoundStmt *Block) {
          for (const clang::Stmt *S : Block->body()) {
            const auto *If = clang::dyn_cast<clang::IfStmt>(S);
            if (!If || !If->getCond())
              continue;
            if (If->getThen() && dominatesUse(If->getThen())) {
              narrowDurationWindowByCondition(If->getCond(), Param, *Ratio,
                                              Window, /*Truth=*/true);
              if (const auto *Nested =
                      clang::dyn_cast<clang::CompoundStmt>(If->getThen()))
                narrowFromBlock(Nested);
              continue;
            }
            if (!If->getElse() && If->getThen() &&
                thenAlwaysReturns(If->getThen()) && precedesUse(If)) {
              // Falling through past an early-return guard proves the
              // guard's own condition FALSE on every statement after it
              // — the same reading applyEarlyReturnFallThroughBound
              // (WindowNarrowing.cpp) takes for a scalar parameter,
              // applied here to a duration comparison via
              // narrowDurationWindowByCondition's own Truth=false side.
              narrowDurationWindowByCondition(If->getCond(), Param, *Ratio,
                                              Window, /*Truth=*/false);
            }
          }
        };
    narrowFromBlock(Body);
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

    // `Param.count() <op> LITERAL` — the guard spelling every A6
    // fixture uses (`minutes.count() == 1`, `s.count() == 90`).
    // `count()` returns the Rep, a plain integer
    // ([time.duration.observer]: "Returns: rep_"), so this comparison
    // is a BUILT-IN operator on two scalars and lowers to a plain
    // clang::BinaryOperator — NOT the CXXOperatorCallExpr an operand-
    // level duration comparison (`d < seconds(151)`) produces. The
    // bound applies to Param's own count at ITS OWN Period with no
    // conversion: count() reads rep_ directly, so the literal is
    // already stated in the same units the Window holds.
    if (const auto *Cmp = clang::dyn_cast<clang::BinaryOperator>(Stripped)) {
      if (Cmp->isComparisonOp()) {
        const clang::Expr *Lhs = Cmp->getLHS()->IgnoreParenImpCasts();
        const clang::Expr *Rhs = Cmp->getRHS()->IgnoreParenImpCasts();
        auto isParamCount = [&](const clang::Expr *E) {
          const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(E);
          if (!Member)
            return false;
          const auto *Method = Member->getMethodDecl();
          const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
              Member->getImplicitObjectArgument()->IgnoreParenImpCasts());
          return Method && simpleName(Method) == "count" && Ref &&
                 Ref->getDecl() == &Param;
        };
        bool CountOnLeft = isParamCount(Lhs);
        bool CountOnRight = isParamCount(Rhs);
        if (CountOnLeft != CountOnRight) {
          std::optional<int64_t> Literal =
              integerLiteralValue(CountOnLeft ? Rhs : Lhs);
          if (Literal) {
            applyScalarBound(Window, Cmp->getOpcode(), *Literal,
                             /*ParamOnLeft=*/CountOnLeft, Truth);
          }
          return;
        }
      }
    }

    // A duration ORDERING comparison in C++20 is a
    // CXXRewrittenBinaryOperator, not a bare CXXOperatorCallExpr:
    // [time.duration.comparisons] declares `operator<=>` for duration,
    // so `d >= seconds(1)` is REWRITTEN as `(d <=> seconds(1)) >= 0`
    // ([over.match.oper]'s own rewritten-candidate rule) and the outer
    // node compares a strong_ordering against zero. getDecomposedForm()
    // hands back the ORIGINAL spelling's operator and its two operands,
    // which is what this reader wants — the identical decomposition
    // narrowInstantByCondition performs for a time_point comparison one
    // function up, for the same C++20 reason.
    clang::OverloadedOperatorKind Op = clang::OO_None;
    const clang::Expr *LeftArg = nullptr;
    const clang::Expr *RightArg = nullptr;
    if (const auto *Rewritten =
            clang::dyn_cast<clang::CXXRewrittenBinaryOperator>(Stripped)) {
      clang::CXXRewrittenBinaryOperator::DecomposedForm Decomposed =
          Rewritten->getDecomposedForm();
      switch (Decomposed.Opcode) {
      case clang::BO_LT: Op = clang::OO_Less; break;
      case clang::BO_LE: Op = clang::OO_LessEqual; break;
      case clang::BO_GT: Op = clang::OO_Greater; break;
      case clang::BO_GE: Op = clang::OO_GreaterEqual; break;
      case clang::BO_EQ: Op = clang::OO_EqualEqual; break;
      case clang::BO_NE: Op = clang::OO_ExclaimEqual; break;
      default: return;
      }
      LeftArg = Decomposed.LHS;
      RightArg = Decomposed.RHS;
    } else if (const auto *OpCall =
                   clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped)) {
      if (OpCall->getNumArgs() != 2)
        return;
      Op = OpCall->getOperator();
      LeftArg = OpCall->getArg(0);
      RightArg = OpCall->getArg(1);
    } else {
      return;
    }
    if (!LeftArg || !RightArg)
      return;
    bool ParamOnLeft;
    const clang::Expr *OtherSide;
    const auto *LeftRef = clang::dyn_cast<clang::DeclRefExpr>(
        LeftArg->IgnoreParenImpCasts());
    const auto *RightRef = clang::dyn_cast<clang::DeclRefExpr>(
        RightArg->IgnoreParenImpCasts());
    if (LeftRef && LeftRef->getDecl() == &Param) {
      ParamOnLeft = true;
      OtherSide = RightArg;
    } else if (RightRef && RightRef->getDecl() == &Param) {
      ParamOnLeft = false;
      OtherSide = LeftArg;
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
    applyScalarBound(Window, Op2, Bound, ParamOnLeft, Truth);
  }

  /// Narrows Window by `Param <Op> Bound`, with Op stated in Param-on-
  /// the-left form when ParamOnLeft, mirrored otherwise, and negated
  /// when !Truth. Shared by the two guard leaves above — a duration-
  /// operand comparison (a CXXOperatorCallExpr, its OverloadedOperator
  /// already mapped to the BinaryOperatorKind twin) and a
  /// `Param.count() <op> literal` scalar comparison (a plain
  /// BinaryOperator) — so both spellings of the same bound apply it
  /// identically rather than through two copies of this switch.
  static void applyScalarBound(SignedWindow &Window,
                               clang::BinaryOperatorKind Op2, int64_t Bound,
                               bool ParamOnLeft, bool Truth) {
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
    case clang::BO_GT:
      Window.Lo = std::max(Window.Lo, saturatingAdd(Bound, 1));
      break;
    case clang::BO_GE: Window.Lo = std::max(Window.Lo, Bound); break;
    case clang::BO_LT:
      Window.Hi = std::min(Window.Hi, saturatingSub(Bound, 1));
      break;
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
  /// The guards enclosing the SINK the caller is judging, when the
  /// caller has them (the export below threads assignedValueWindow's
  /// own Conditions list). Empty for the in-file walk, whose own
  /// `.count()` sites are read at their own position with the body walk
  /// alone.
  llvm::ArrayRef<const clang::Expr *> SiteConditions;
  /// Storage for the conditions the in-file walk collects around a
  /// count's own uses, kept alive while SiteConditions points at it for
  /// the one retried read (an ArrayRef owns nothing).
  std::vector<const clang::Expr *> SiteConditionsRetry;
  llvm::DenseMap<const clang::VarDecl *, std::optional<DurationWindow>>
      Windows;
  /// Every LOCAL time_point's own already-classified position, the
  /// instant twin of Windows just above — so a local named repeatedly
  /// resolves once rather than re-walking its initializer per read.
  llvm::DenseMap<const clang::VarDecl *, std::optional<InstantWindow>>
      Instants;
  /// Names whose own position is mid-resolution — reading a guard leaf
  /// resolves the OTHER side, which can name the same variable again
  /// through a chain of `const` initializers. Entering a name already
  /// in this set declines rather than recursing forever.
  llvm::DenseSet<const clang::VarDecl *> ResolvingInstants;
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
                          const clang::CompoundStmt *Body,
                          llvm::ArrayRef<const clang::Expr *> SiteConditions) {
  if (!Receiver || !isChronoDuration(Receiver->getType()))
    return std::nullopt;
  // The DISPATCH seam for a duration receiver's own count window. Every
  // sub-read below — the instant-offset narrowing a `t - REFERENCE`
  // difference runs through, the duration_cast chain, the local cache —
  // records into this span rather than opening its own.
  SpanScope Span("chrono-duration-count-window", Receiver);
  // No-op Report: this export names nothing itself (WindowNarrowing.cpp's
  // own caller already reports its own decline sentence when this
  // returns std::nullopt) — the SAME "derivation half, no diagnostic
  // either way" posture callResultWindowOf (CallResultWindow.h) already
  // takes for the identical reason.
  static const std::function<void(clang::SourceLocation, llvm::StringRef)>
      NoReport = [](clang::SourceLocation, llvm::StringRef) {};
  ChronoDurationCollector Collector(Context, Body, NoReport, SiteConditions);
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
  if (!Source) {
    // This export names nothing to the user — its caller reports — but
    // the span it opened must still carry the gate it failed, or the
    // leaf keeps whatever attributes the body traversal happened to
    // write onto it. The receiver is its own operand here: this reader
    // read the whole source expression and derived no window from it.
    //
    // The gate is CLASSIFIED the same way, and in the same order, as
    // VisitCXXMemberCallExpr's own message selection just above — the
    // instant difference first, then the duration arithmetic, then the
    // unrecognized source. One construct read by two readers has to name
    // ONE gate: this export's span is always deeper than the in-file
    // walk's report site, so the traced projection is whatever this
    // records, while the printed sentence is whatever that site selects.
    // Naming a flat catch-all here made those two carriers disagree at
    // every `.count()` sink whose source is a recognized shape — the
    // trace saying "none of the shapes this reader derives" while the
    // diagnostic named the instant difference or the duration
    // arithmetic it had in fact recognized.
    if (Collector.namesInstantDifference(Receiver)) {
      declineSpan(Context, "chrono-instant-difference-not-positioned", Receiver,
                  Receiver,
                  "a difference of two instants whose positions this "
                  "reader could not state against one anchor");
      return std::nullopt;
    }
    if (Collector.isArithmeticSource(Receiver)) {
      declineSpan(Context, "chrono-duration-arithmetic-not-derived", Receiver,
                  Receiver,
                  "a +/- between two durations, at least one of "
                  "whose own windows this unit could not derive");
      return std::nullopt;
    }
    declineSpan(Context, "chrono-duration-source-not-literal", Receiver,
                Receiver,
                "a constructor argument that is not an integer "
                "literal");
    return std::nullopt;
  }
  Span.answered(declared_judgment::windowSpelling(Source->Window));
  return Source->Window;
}

} // namespace clang::tidy::refined
