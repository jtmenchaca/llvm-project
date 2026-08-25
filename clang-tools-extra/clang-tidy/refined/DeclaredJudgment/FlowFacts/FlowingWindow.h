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
std::optional<SignedWindow>
guardedLocalWindow(clang::ASTContext &Context, const clang::VarDecl &Var,
                   const std::vector<GuardFact> &EnclosingConditions,
                   const clang::CompoundStmt *Body,
                   clang::SourceLocation UseLoc);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
