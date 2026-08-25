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

namespace clang {
class Expr;
class ParmVarDecl;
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
/// Anything else narrows nothing.
bool applyMembershipGuard(const clang::Expr *Cond,
                          const clang::VarDecl *Param,
                          SignedWindow &Window);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_WINDOWNARROWING_INTERNAL_H
