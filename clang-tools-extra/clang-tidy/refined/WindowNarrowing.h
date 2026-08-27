//
// The shared window-narrowing helpers GuardedDivide.cpp,
// SignedOverflow.cpp, GuardedIndex.cpp, EnumWindow.cpp, and
// SwitchEnumWindow.cpp all need: reading a fixed-width signed integer
// type's exact representable window, peeling an expression down to a
// ParmVarDecl of such a type, narrowing a window by the comparisons an
// enclosing `if` condition proves true, and the wire builders that
// spell a window (or a window minus a value list) as a kernel-askable
// set literal. The window-reading helpers lived in GuardedDivide.cpp's
// anonymous namespace as the guarded-divide unit's own machinery, and
// the wire builders as GuardedDivide.cpp's own file-local functions;
// both moved here verbatim (names and doc comments unchanged) once
// later units needed the same window arithmetic and wire shapes.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_WINDOWNARROWING_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_WINDOWNARROWING_H

#include "clang/Basic/LLVM.h"
#include "clang/Basic/SourceLocation.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang {
class ASTContext;
class CompoundStmt;
class Expr;
class ParmVarDecl;
class QualType;
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {

/// A fixed-width signed integer window, [-2^(Width-1), 2^(Width-1)-1],
/// as PLAN.md's "plain types seed" section states for every
/// fixed-width integer type: "int32_t seeds the 32-bit signed
/// window." Width comes from ASTContext::getIntWidth, not a hardcoded
/// 32 — the same shape serves int16_t divisors alongside int32_t,
/// bounded to widths an int64_t can hold exactly (up to 64 bits) so
/// the boundary values need no arbitrary-precision string building.
///
/// Exact carries the SCATTER a fully-known construction proves, when
/// one is known — a membership guard over a local const array of
/// integer literals (`find(allowed, x) != allowed.end()`) proves x is
/// one of the array's own members, not merely inside their hull, so
/// Exact holds the sorted, deduplicated member list alongside Lo/Hi
/// (which stay the members' hull, the same window every OTHER reader
/// of this struct already consults). std::nullopt whenever no guard
/// along the way proved a closed member list — the ordinary case,
/// where Lo/Hi is the whole claim. A construct that is fully known
/// owes its exact set, not just its hull.
///
/// Excluded carries the values an inequality guard REMOVED from the
/// interior of [Lo, Hi]. An `x != 175` under a `[0, 200]` window states
/// a real set — [0, 200] \ {175} — that neither Lo/Hi nor Exact can
/// hold: the bounds still describe the hull, and Exact is a closed
/// member list a `!=` guard never proves. Dropping the exclusion made
/// the reported set WIDER than the derived one, which is why it is
/// carried rather than discarded. Sorted and deduplicated, and every
/// member sits strictly inside (Lo, Hi) — an exclusion AT an edge moves
/// that edge instead (the narrowing below already does this), so an
/// edge value never appears here. Empty in the ordinary case.
struct SignedWindow {
  int64_t Lo;
  int64_t Hi;
  std::optional<std::vector<int64_t>> Exact;
  std::vector<int64_t> Excluded;
};

/// Recognizes T as a fixed-width SIGNED integer type and returns its
/// exact representable window. Declines (returns std::nullopt) for
/// unsigned types, bool, non-integer types, and any width an int64_t
/// cannot represent exactly (128-bit extensions) — this unit's first
/// determination is scoped to the signed-divisor shape the fixture
/// states (int32_t), the same narrowing PLAN.md's own "no invention"
/// discipline asks for.
std::optional<SignedWindow> signedIntegerWindow(clang::ASTContext &Context,
                                                 clang::QualType T);

/// Peels casts/parens down to a DeclRefExpr naming a ParmVarDecl, or
/// nullptr — the same "read the parameter a set rides on" shape
/// PLAN.md's no-notation path assumes (a plain type IS the seed, no
/// notation needed). Named generically here (not `divisorParam`) since
/// three units now peel this same shape for three different
/// positions: a division's divisor, an addition's operand, an array
/// subscript's index.
const clang::ParmVarDecl *signedParam(const clang::Expr *E);

/// The same peel widened to ANY named variable — a parameter or a
/// LOCAL. The narrowing readers below key on this, so a guard stating
/// literal bounds on a local (`if (decoded >= 0 && decoded <= 150)`)
/// narrows that local's window through the same table a guard on a
/// parameter narrows a parameter's. A ParmVarDecl IS-A VarDecl, so a
/// caller holding a parameter compares equal exactly as before.
const clang::VarDecl *namedVar(const clang::Expr *E);

/// The integer literal an expression names, or nothing.
std::optional<int64_t> integerLiteralValue(const clang::Expr *E);

/// The integer members of a local const sequence's own brace
/// initializer — a C array, `std::array allowed{1, 2, 3}`, and the
/// `std::vector<int32_t> v{1, 2, 3}` construction wrapping alike.
/// std::nullopt the moment any element is not a plain integer literal
/// — all-or-nothing, never a partial member list.
std::optional<std::vector<int64_t>>
localArrayLiteralMembers(const clang::Expr *E);

/// One comparison of Param against an integer literal, read as the
/// bound it puts on Param's window when the comparison is TRUE.
/// `param >= 1` lifts the low bound to 1, `param <= 100` drops the
/// high bound to 100, and the mirrored spellings (`1 <= param`) say
/// the same thing with the sides swapped. Returns false when the
/// comparison is not one this reads, leaving Window untouched. Truth
/// selects which side of the comparison is read: true narrows by the
/// condition itself, false narrows by its complement
/// (narrowWindowByConditionFalse's own reading).
bool applyComparisonBound(const clang::Expr *Cond,
                          const clang::VarDecl *Param,
                          SignedWindow &Window, bool Truth);

/// The window a THEN-branch condition proves for Param, when every leaf
/// of that condition is a comparison against an integer literal joined
/// by `&&`. `param >= 1 && param <= 100` narrows the plain type
/// window to [1, 100], and a lone `param > 0` narrows it to [1, Hi] —
/// both windows the plain `windowWire` spelling already states, so the
/// same disjointness question the exact-equality guard asks is asked of
/// them. An `||`, a comparison against a non-literal, or any other
/// shape answers nothing rather than a partial narrowing.
bool narrowWindowByCondition(const clang::Expr *Cond,
                             const clang::VarDecl *Param,
                             SignedWindow &Window);

/// The FALSE side of the same reading: what Cond being false proves
/// about Param's window. De Morgan over `||` (¬(a || b) proves both
/// complements — [expr.log.or]), `!` flips back to the true side, and a
/// single comparison narrows by its complemented operator (`x < lo`
/// false proves `x >= lo`). `&&` under falsity proves no single window
/// (either conjunct alone could have failed) and narrows nothing.
bool narrowWindowByConditionFalse(const clang::Expr *Cond,
                                  const clang::VarDecl *Param,
                                  SignedWindow &Window);

/// Derives a LOCAL VarDecl's SignedWindow at a use site by reading its
/// declaration initializer and every reaching assignment inside Body
/// (the enclosing function's own top-level CompoundStmt — the same
/// "mirrors the fixture's own shape, not a general dominance
/// computation" scope hasDominatingZeroGuard (GuardedDivide.cpp)
/// already takes) that textually precedes UseLoc. Each contributed
/// value is the RHS's own literal (integerLiteralValue), or — when the
/// RHS is itself a DeclRefExpr naming a ParmVarDecl signedIntegerWindow
/// accepts — that parameter's window, narrowed by any comparisons an
/// enclosing single-level if-guard proves on it
/// (narrowWindowByCondition), the same read SignedOverflow.cpp's
/// operand-reading already performs for a bare parameter. An
/// assignment (or the declaration's own initializer) sitting directly
/// in Body's statement list REPLACES every value contributed before
/// it (sequential reassignment: a later plain assignment supersedes,
/// it does not join with, an earlier one). An assignment sitting
/// inside a single-level `if`'s THEN-branch (no nested if, no loop
/// inside that branch) JOINS with the value the declaration/prior
/// assignment already carries: the branch may or may not run, so the
/// use site's window is the hull of the pre-if value and the
/// then-branch's assigned value ([min(Lo,Lo'), max(Hi,Hi')]) — an
/// `else` branch, if present, replaces the same way a plain assignment
/// does rather than joining a second time. Nothing after UseLoc is
/// read.
///
/// Declines (returns std::nullopt), naming exactly the shapes this
/// does not attempt rather than approximating them:
///   - Var has no initializer at its declaration (an uninitialized
///     local's value is not a window this can derive).
///   - Var is declared or assigned inside a loop (for/while/do), or
///     inside an if nested two levels deep, or inside a nested
///     function/lambda — this reads straight-line code and a single
///     level of if-branching only, the shape narrow_sum's own row
///     states, not a general control-flow join.
///   - Var's address is ever taken (`&Var`) anywhere in Body — an
///     aliased local's value may change through the alias between any
///     two statements this walk reads as sequential, so no assignment
///     list read here is trustworthy.
///   - Any assignment's RHS is neither an integer literal nor a bare
///     signed-integer ParmVarDecl read (e.g. a call result, another
///     local, a compound expression) — the value such an assignment
///     contributes is not one of the two shapes this reads.
///   - A compound assignment (`b += 1`) or increment/decrement
///     (`b++`) — only plain `=` assignment is read.
std::optional<SignedWindow>
localVarWindowAtUse(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                     const clang::VarDecl &Var, clang::SourceLocation UseLoc);

/// A fixed-width signed integer PARAMETER's window at one use site
/// inside Body — the parameter-operand analogue of localVarWindowAtUse
/// (which reads a LOCAL's window instead). Starts from Param's declared
/// type window (signedIntegerWindow) and narrows it by every guard that
/// DOMINATES Use, in the same two shapes GuardedDivide.cpp's own guard
/// search and LoopWalk.cpp's dominatingLowerBoundGuard each already
/// read on their own terms, composed here into one two-sided window:
///
///   - THEN-BRANCH ENCLOSURE: every `if` whose condition is a
///     `narrowWindowByCondition`-readable comparison (or `&&` of them)
///     and whose THEN-branch's source range contains Use — the same
///     "top-level if, use inside the then-branch" shape
///     GuardedDivide.cpp's DivisionCollector::TraverseIfStmt collects
///     as EnclosingConditions while walking down to a division. Each
///     such condition holds wherever Use sits, so each narrows Param's
///     running window via narrowWindowByCondition.
///   - EARLY-RETURN GUARD: every top-level `if (Param <op> literal) {
///     return ...; }` (no `else`) preceding Use in Body's own statement
///     list — LoopWalk.cpp's dominatingLowerBoundGuard/
///     earlyReturnContributionOf shape, generalized here from a
///     lower-bound-only fold to the full two-sided narrowing
///     applyComparisonBound already knows: the guard's own condition
///     reading FALSE on the fall-through is the same bound as the
///     NEGATED comparison reading TRUE, so the negated opcode is fed
///     through the same applyComparisonBound table
///     StatementWalk.cpp's own loop-exit reading already uses for
///     exactly this negation.
///
/// Both shapes are read over Body's own top-level statement list only
/// (mirrors the fixture's own shape, not a general dominance
/// computation — the same scope hasDominatingZeroGuard and
/// dominatingLowerBoundGuard already take): a guard nested inside
/// another block does not contribute, and neither does one appearing
/// AFTER Use. Returns std::nullopt only when Param's own declared type
/// is not a fixed-width signed integer (signedIntegerWindow's own
/// decline) — an UNGUARDED parameter still returns its full declared
/// type window, exactly as it does today, so every existing caller's
/// behavior is unchanged for a bare parameter with no dominating guard.
std::optional<SignedWindow>
guardedParamWindowAtUse(const clang::ParmVarDecl &Param,
                         const clang::CompoundStmt &Body,
                         clang::SourceLocation Use);

/// The same reading for ANY fixed-width signed integer variable — the
/// generalization guardedParamWindowAtUse is now a thin name over.
/// Seeds from the variable's own declared type window and narrows it by
/// every guard dominating Use, in the identical three shapes documented
/// above (then-branch enclosure, same-condition left conjuncts,
/// early-return fall-through). Reads a LOCAL the same way, which is what
/// a callee returning a guarded local needs: `int32_t result = value +
/// delta; if (result >= 0 && result <= 150) { return result; }` states
/// [0, 150] for that return, a window localVarWindowAtUse itself
/// declines (its RHS is a compound expression, not one of the two
/// value-origin shapes it reads).
std::optional<SignedWindow>
guardedVariableWindowAtUse(const clang::VarDecl &Var,
                           const clang::CompoundStmt &Body,
                           clang::SourceLocation Use);

/// The wire literal for the window Lo..Hi, integer, as an
/// atLeast/atMost/integer conjunction — encodeEnclosure's own shape
/// in boundary/encode_sets.lean, spelled directly since this check
/// module has no Lean-side encoder to call into. Numbers wire as
/// {"num": N, "exp": 0} — an exact integer at exponent 0, the same
/// {num,exp} pair encodeNumber's .fin case writes. Moved here
/// (verbatim) from GuardedDivide.cpp's own anonymous namespace once
/// EnumWindow.cpp needed the same wire shape.
std::string windowWire(int64_t Lo, int64_t Hi);

/// The wire literal for the single-element set {Value} — a `oneOf`
/// singleton (encodeForm's `.OneOf w` ⇒ `{"form":"oneOf","w":[...]}`
/// spelling, boundary/encode_sets.lean).
std::string oneOfWire(int64_t Value);

/// The wire literal for the set {Values[0], Values[1], ...} — a
/// `oneOf` over every value in Values, generalizing the single-value
/// oneOfWire to an arbitrary list (the enumerator set a switch's case
/// labels name, e.g.).
std::string oneOfWire(const std::vector<int64_t> &Values);

/// The wire literal for Lo..Hi MINUS the oneOf over Values — the
/// `difference` form wrapping the plain window and a oneOf over
/// Values (encodeForm's `.Difference A B` ⇒
/// `{"form":"difference","A":...,"B":...}` spelling,
/// boundary/encode_sets.lean). GuardedDivide.cpp's windowMinusZeroWire
/// is this generalized to the single-value case ({0}).
std::string windowMinusOneOfWire(int64_t Lo, int64_t Hi,
                                  const std::vector<int64_t> &Values);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_WINDOWNARROWING_H
