//
// The float-sort guard-family composition: every enclosing guard fact at
// a construction site folded into ONE carrier describing the set a
// `double`/`float` parameter flows there.
//
// FloatPremise.h's own guardedFloatParamWindow reads the FOUR ordering
// comparisons (`<`, `<=`, `>`, `>=`) on the true side only, and answers a
// closed [Lo, Hi] whose endpoints must both be finite. The membership
// corpus's A2.guard.* rows state six more guard families over the same
// parameter, and each one states something a closed finite interval
// cannot carry:
//
//   - equality (`x == 0.5`): an EXACT member, not an interval.
//   - self-equality (`x == x`): NaN exclusion with no bound at all.
//   - inequality (`x != 1.5`): one member subtracted from an exact set;
//     over an interval with no exact set it subtracts nothing, and NaN
//     survives it ([expr.eq]: NaN != k reads true).
//   - bare truthiness (`if (x)`): ±0 excluded, NaN kept ([conv.bool]
//     converts every nonzero value, NaN included, to true).
//   - membership (`std::ranges::find(allowed, x) != allowed.end()`): the
//     array's own literal members as an exact set.
//   - the sort predicates (`std::isfinite`, `std::isnan`,
//     `std::signbit`): NaN and ±∞ exclusions, and the sign-bit bound.
//
// and every one of them can be read on the FALSE side too — an
// `if (C) return;`'s fall-through carries {C, false} in
// ConstructionSite::EnclosingConditions exactly the way an else-branch
// does.
//
// FloatFacts is the carrier that holds all of it: an interval with
// per-side strictness, an AdmitsNaN bit, an optional exact member list,
// and an ExcludesZero bit for the truthiness family. floatGuardFacts
// folds a site's whole EnclosingConditions list into one, and DECLINES
// the whole composition (std::nullopt) the moment any leaf that names
// the parameter is a shape this unit does not read — a wrong refusal
// costs more than an undetermined, so an unread leaf never silently
// contributes nothing.
//
// The NaN discipline this rests on, stated once: IEEE 754 makes every
// ORDERING comparison (`<`, `<=`, `>`, `>=`) and `==` read FALSE when
// either operand is NaN, and `!=` read TRUE. So a TRUE ordering or
// equality leaf proves the parameter is not NaN on that branch; a FALSE
// one proves nothing about NaN, because NaN is exactly what takes the
// fall-through. A2.guard.exit's claim is that difference and nothing
// else.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_FLOATGUARDS_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_FLOATGUARDS_H

#include "DeclaredJudgment/ConstructionSite.h"
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang {
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {
namespace declared_judgment {

/// The set one `double`/`float` parameter flows at a construction site,
/// as every enclosing guard fact proves it.
///
/// Lo/Hi are the interval's endpoints and may be ±infinity, which is the
/// one thing FloatPremise.h's FloatWindow forbids — a fall-through window
/// like A2.guard.exit's `[0, inf)` is a real, statable answer here even
/// though no arithmetic member can enclose it. LoStrict/HiStrict say
/// whether the endpoint itself is admitted (`x < 1` gives Hi = 1 with
/// HiStrict set — over the reals there is no adjacent value to step to
/// the way the integer axis steps to `k - 1`).
///
/// AdmitsNaN starts TRUE (the seed is the whole binary64 domain: every
/// finite double, both infinities, and NaN) and is cleared only by a
/// leaf that PROVES NaN absent. ExcludesZero records the truthiness
/// family's own subtraction of ±0, which no interval endpoint can state.
///
/// Exact, when present, is the sorted, deduplicated member list a fully
/// known construction proved — an equality guard's single member, or a
/// membership guard's array. Lo/Hi stay the members' own hull, so every
/// reader of the interval stays correct; Exact is the extra, tighter
/// claim, the same shape SignedWindow::Exact keeps beside Lo/Hi.
struct FloatFacts {
  /// The unbounded seed: the whole binary64 domain, before any guard
  /// narrows it.
  double Lo = -std::numeric_limits<double>::infinity();
  double Hi = std::numeric_limits<double>::infinity();
  bool LoStrict = false;
  bool HiStrict = false;
  bool AdmitsNaN = true;
  bool ExcludesZero = false;
  std::optional<std::vector<double>> Exact;
};

/// The facts every enclosing guard at Site proves about Param, or
/// std::nullopt when any leaf naming Param is a shape this unit does not
/// read.
///
/// Each GuardFact is folded on the side it records: Truth true reads the
/// condition as holding, Truth false reads it as having failed (an
/// else-branch, or the statements after an early-exit `if (C) return;`).
/// A leaf that does not name Param at all contributes nothing and is not
/// a decline — it constrains some other value.
///
/// Param is any VarDecl, a local as readily as a parameter: a guard
/// states the same thing about either, and the fold reads it by identity.
std::optional<FloatFacts>
floatGuardFacts(const clang::VarDecl &Param,
                const std::vector<GuardFact> &EnclosingConditions);

/// The set Facts describes, in the vocabulary the membership corpus's
/// own claims are written in: `{0.5, 1.5}` for an exact member list,
/// `[0, inf)` / `(-inf, 1)` for a one-sided interval, `ℝ ∪ {±∞}` for a
/// not-NaN-only fact, `(ℝ ∪ {NaN, ±∞}) ∖ {0, −0}` for a
/// truthiness-only one, and the plain sort name (SortName, "double" or
/// "float") when no guard proved anything at all.
std::string floatFactsSpelling(const FloatFacts &Facts,
                               const std::string &SortName);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
