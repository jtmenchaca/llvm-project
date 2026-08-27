//
// Deep Module: read a flowing expression as a SignedWindow — literal,
// null-excluded raw deref, guarded parameter (with relational ledger,
// compound-assign fold, switch-arm narrowing), or decline.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_FLOWINGWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_FLOWINGWINDOW_H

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

/// Reads Init as an integer literal or a windowed ParmVarDecl (guards,
/// switch arms, compound assigns, relational ledger). std::nullopt for
/// unread shapes.
std::optional<SignedWindow>
flowingWindow(clang::ASTContext &Context, const clang::Expr *Init,
              const std::vector<GuardFact> &EnclosingConditions,
              const std::vector<CaseArmContext> &EnclosingCaseArms,
              const clang::CompoundStmt *Body = nullptr);

/// True when E reads a MEMBER whose declared type is an integer
/// refinement — `p.a` or `p.a.value_` for `struct P { Age a; }`.
///
/// [class.mem] makes the member declaration the statement about what the
/// object holds, so such a member carries its refinement's set on every
/// well-formed object. flowingWindow answers that set; this predicate is
/// what lets the judgment's own shape gate admit the read in the first
/// place, the same way it admits a sequence element or a tuple slot.
bool isRefinedMemberRead(clang::ASTContext &Context, const clang::Expr *E);

/// A LOCAL's window at a use site, read from the guards enclosing that
/// use. Seeds from the local's own declared type — a fixed-width signed
/// integer local holds a value in that type's range wherever it was
/// assigned from ([basic.fundamental]) — and narrows by every enclosing
/// GuardFact naming the local, through the same
/// narrowWindowByCondition/narrowWindowByConditionFalse pair a
/// parameter's window is narrowed by. `if (decoded >= 0 && decoded <=
/// 150)` therefore answers [0, 150] for `decoded` inside the arm, the
/// same window the identical guard on a parameter answers.
///
/// std::nullopt when Var's declared type is not a fixed-width signed
/// integer type. Never consulted ahead of the derivations that read
/// where the local's value CAME FROM (localVarWindowAtUse, the loop
/// windows, the single-assignment initializer pass) — those answer a
/// tighter window when they answer at all; this one is the floor
/// underneath them, the claim the declared type alone already carries.
/// A guard relating the local to another NAME rather than to a literal
/// (`decoded == v`) is read too: the same relational ledger
/// (RelationalFacts.h) the parameter path already folds, over the same
/// facts, so a local equated to a windowed parameter inherits that
/// parameter's window. Body/UseLoc scope the reassignment check that
/// forgets a relation whose right-hand name was written between the
/// guard and this use.
///
/// An enclosing switch ARM narrows the local the same way an enclosing
/// `if` does, when the switch's own condition IS this local:
/// [stmt.switch] transfers control to the label whose constant matches
/// the promoted condition, so inside `case 175:` the scrutinee holds
/// exactly 175. EnclosingCaseArms carries those arms; the parameter
/// path above reads the identical facts for a parameter scrutinee.
std::optional<SignedWindow>
guardedLocalWindow(clang::ASTContext &Context, const clang::VarDecl &Var,
                   const std::vector<GuardFact> &EnclosingConditions,
                   const std::vector<CaseArmContext> &EnclosingCaseArms,
                   const clang::CompoundStmt *Body,
                   clang::SourceLocation UseLoc);

/// Window narrowed by every enclosing switch ARM whose scrutinee IS
/// Var. [stmt.switch] transfers control to the label whose
/// constant-expression equals the promoted condition, so inside a case
/// arm the scrutinee holds one of exactly that arm's stacked label
/// values, and the arm's labels are a FULLY KNOWN member list — Exact
/// carries them.
///
/// This applies to a window from ANY derivation, not only the
/// type-seeded one guardedLocalWindow builds. A local whose value a
/// reader DID derive — `unsigned day = w.c_encoding();`, answered as
/// the return type's own range — is narrowed by the arm exactly the
/// same way, and the arm's fact is lost if the derived window reaches
/// the sink unnarrowed: A6.guard.arm's own `case 6:` then judges the
/// full unsigned range where the program proves {6}.
///
/// std::nullopt when an arm empties the window — an unreachable path,
/// left to the caller to read as such.
std::optional<SignedWindow>
windowNarrowedByCaseArms(const SignedWindow &Window, const clang::VarDecl &Var,
                         const std::vector<CaseArmContext> &EnclosingCaseArms);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
