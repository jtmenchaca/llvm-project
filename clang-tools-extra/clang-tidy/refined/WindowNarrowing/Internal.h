//
// Helpers WindowNarrowing.cpp's own anonymous namespace used to hold
// privately, needed by more than one of its split files once the file
// separated by concern: filterExactToWindow (Bounds.cpp's own writer,
// read again by Condition.cpp and GuardedParam.cpp to keep a window's
// Exact scatter in sync with each bound that narrows Lo/Hi after it),
// and applyMembershipGuard (Membership.cpp's own membership-guard
// reader, called from Condition.cpp's narrowWindowByCondition).
// Declared once here and defined once in their owning .cpp, never
// copy-pasted into each caller.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_WINDOWNARROWING_INTERNAL_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_WINDOWNARROWING_INTERNAL_H

#include "WindowNarrowing.h"
#include "llvm/ADT/ArrayRef.h"

namespace clang {
class Expr;
class ParmVarDecl;
class ValueDecl;
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Drops every value from Window.Exact that no longer sits inside
/// Window's own [Lo, Hi] — called after any bound tightens the
/// window, so a scatter set a membership guard proved stays in sync
/// with whatever ordinary bound narrowing runs after it (a later
/// conjunct's `x >= 2` trims {1, 3} down to {3}). A no-op when
/// Window.Exact is unset. An Exact set that filters down to nothing
/// is kept as an empty (not reset to nullopt) vector — the arm is
/// dead, the same "no window claim owed" reading Window.Lo > Window.Hi
/// already carries for an emptied hull.
void filterExactToWindow(SignedWindow &Window);

/// A MEMBERSHIP guard's "is a member" reading: `find(collection, param)
/// != collection.end()` (or the `== end()` spelling on the false side)
/// over a local const array of integer literals proves param is one of
/// the members exactly — Window.Exact carries that sorted, deduplicated
/// member list (intersected with whatever window stood before this
/// guard), while Window.Lo/Hi still narrow to the members' own HULL
/// [min, max], the same window every OTHER reader of Window already
/// consults. A construction this fully known owes its exact set, not
/// just its hull. Recognized on: a `!=` whose one side is a call whose
/// callee's qualified name contains "find" (std::find, and
/// std::ranges::find's own CPO
/// operator() alike) carrying the array and the parameter among its
/// arguments, and whose other side is `.end()` on the SAME array.
///
/// Also recognized: the ASSOCIATIVE spelling of the same question —
/// `s.contains(param)`, `s.count(param)`, or `s.count(param) > 0` on a
/// local whose braced initializer is fully known integer literals.
/// [associative.reqmts] specifies `b.contains(k)` as "Equivalent to:
/// return b.find(k) != b.end();" — the very shape above — and
/// `b.count(k)` as "The number of elements with key equivalent to k".
/// So a true test proves param is one of those elements: the same
/// exact member list, proved the same way.
/// Anything else narrows nothing.
bool applyMembershipGuard(const clang::Expr *Cond,
                          const clang::VarDecl *Param,
                          SignedWindow &Window);

/// True when EVERY leaf of Cond that bears on Param's own value is one
/// this unit's readers can state a bound from.
///
/// narrowWindowByCondition returns true when it read ANY leaf, which is
/// the right answer for narrowing (each conjunct alone is a true bound,
/// so a partly-read `&&` still yields a correct, merely wider window).
/// It is the wrong answer for REFUSING: a window that is wider than the
/// guard actually proves is the checker's own ignorance, and refusing a
/// value against it reports an error the program does not contain. A
/// caller that turns a window into a verdict asks this first, and
/// leaves the site undetermined when it answers false.
///
/// Sources names the decls Param's own value was derived from, so a
/// guard that bounds Param WITHOUT naming it — `d < CUTOFF` where
/// `offset_ms` came from `d` — is recognized as an unread bound rather
/// than mistaken for an unrelated leaf.
bool conditionFullyRead(const clang::Expr *Cond, const clang::VarDecl *Param,
                        llvm::ArrayRef<const clang::ValueDecl *> Sources);

/// True when Target's name appears anywhere in E's subtree.
bool leafMentionsDecl(const clang::Expr *E, const clang::ValueDecl *Target);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_WINDOWNARROWING_INTERNAL_H
