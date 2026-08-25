//
// Canonical counted-loop induction window and post-loop accumulator join.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_LOOPWINDOWS_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_LOOPWINDOWS_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceLocation.h"
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// `for (T i = <literal>; i </> <bound>; ++i)` puts i in
/// [<literal>, boundHi − 1] (or boundHi for `<=`) inside the body.
std::optional<SignedWindow>
loopCounterWindowAt(clang::ASTContext &Context, const clang::Stmt &Scope,
                    const clang::VarDecl &Var, clang::SourceLocation UseLoc,
                    const std::vector<GuardFact> &EnclosingConditions,
                    const std::vector<CaseArmContext> &EnclosingCaseArms);

/// Accumulator after a canonical counted loop whose sole body statement
/// copies the induction variable — join of seed and counter window.
std::optional<SignedWindow>
loopAccumulatorWindowAfter(clang::ASTContext &Context, const clang::Stmt &Scope,
                           const clang::VarDecl &Var,
                           clang::SourceLocation UseLoc,
                           const std::vector<GuardFact> &EnclosingConditions,
                           const std::vector<CaseArmContext> &EnclosingCaseArms);

/// The LENGTH of a std::string a canonical counted loop appended one
/// literal to, read at UseLoc: `std::string s; for (T i = 0; i < n; ++i)
/// s += "AB";` leaves s holding the literal repeated once per iteration,
/// so its length is (iteration count) × (the literal's own byte count).
/// [string.op.append]'s `operator+=` appends the whole operand and
/// changes nothing else, so each iteration adds exactly that many bytes.
///
/// The iteration count is the counter window the loop's own condition
/// states (the same read loopCounterWindowAt takes), enumerated rather
/// than hulled: a bounded count names a FINITE list of trip counts, so
/// the length is the exact scatter {0, k, 2k, …} and the returned
/// window carries it in Exact alongside the hull. A count with no
/// bounded window, or a body that does anything but the one append,
/// answers nothing.
std::optional<SignedWindow> appendLoopStringLengthAt(
    clang::ASTContext &Context, const clang::Stmt &Scope,
    const clang::VarDecl &Var, clang::SourceLocation UseLoc,
    const std::vector<GuardFact> &EnclosingConditions,
    const std::vector<CaseArmContext> &EnclosingCaseArms);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
