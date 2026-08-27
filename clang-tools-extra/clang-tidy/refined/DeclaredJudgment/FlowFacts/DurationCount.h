//
// A chrono duration's own COUNT read — `d.count()`.
//
// [time.duration.observer] states `count()` as "Returns: rep_", the
// duration's own stored representation, exactly. So the read is a PURE
// function of the named duration: two `d.count()` reads of one unwritten
// `d` name the same value, which is what makes a guard on one of them a
// guard on the other.
//
// That is the whole gap this reader closes. `if (d.count() == 100) {
// p.age = static_cast<int32_t>(d.count()); }` states the sink's value
// exactly, but the guard names an EXPRESSION rather than a variable, so
// every window reader keyed on a named variable read nothing from it and
// the sink went undetermined. Read here the same two-step way
// sequenceLengthWindow reads `v.size()`: seed from the read's own Rep,
// then narrow by every enclosing conjunct naming the SAME read.
//
// The receiver must be UNWRITTEN between the guard and the use. A
// duration reassigned in between is a different value at the two reads,
// and the guard says nothing about the second.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_DURATIONCOUNT_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_DURATIONCOUNT_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// The duration a `d.count()` read names, or nullptr when E is not that
/// shape. Read through WRITTEN casts as well as implicit ones: a Rep
/// result reaches an int32_t declared position through a `static_cast`,
/// which IgnoreParenImpCasts leaves in place.
const clang::ValueDecl *durationCountTarget(const clang::Expr *E);

/// `Duration.count()`'s flowing window: the duration's own Rep range
/// ([time.duration.general] — a `duration<Rep, Period>` stores its count
/// in Rep; [time.duration.observer] — `count()` returns that rep_
/// exactly), narrowed by every enclosing `Duration.count() <op> literal`
/// conjunct among the TRUE facts.
///
/// Returns nothing when the duration is written anywhere in Body — a
/// reassigned receiver makes the guard's read and this one two different
/// values, so no guard carries across.
std::optional<SignedWindow>
durationCountWindow(clang::ASTContext &Context,
                    const clang::ValueDecl *Duration,
                    const std::vector<GuardFact> &EnclosingConditions,
                    const clang::CompoundStmt *Body);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
