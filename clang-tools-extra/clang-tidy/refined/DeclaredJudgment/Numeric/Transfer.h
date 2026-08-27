//
// Deep Module: arithmetic / call / ternary / index TRANSFER of a flowing
// expression into a SignedWindow. Mutual recursion between operand
// windows and the transfer ladder stays inside this Module.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRANSFER_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRANSFER_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

using OperandWindowFn =
    std::function<std::optional<SignedWindow>(const clang::Expr *)>;

struct TransferredImage {
  std::optional<SignedWindow> Window;
  /// Set only by the bodiless-callee arm — return TYPE NAME spelling.
  std::optional<std::string> TypeName;
};

/// Transfer Root through the arithmetic/call/ternary/index ladder.
TransferredImage computeTransferred(clang::ASTContext &Context,
                                    const ConstructionSite &Site,
                                    const clang::Expr *Root);

/// The same ladder, run over a local's own INITIALIZER — a binding
/// derivation, so the span it opens is recorded in the binding ledger
/// against Var. A read that later stops at Var's bare name reclaims this
/// walk into the document's `chain`. Identical to computeTransferred in
/// every derived value; the only difference is the ledger note.
TransferredImage computeTransferredForBinding(clang::ASTContext &Context,
                                              const ConstructionSite &Site,
                                              const clang::Expr *Root,
                                              const clang::VarDecl *Var);

/// What ONE element read — `v[K]`, `v.at(K)`, `v.front()`, `v.back()` —
/// answers, derived from what the container's own construction and the
/// statements that WROTE it state ([sequence.reqmts] gives the read the
/// element at that position; [alg.fill], [numeric.iota], [alg.transform],
/// [alg.sort] and a `v[K] = x` assignment each state what is there).
///
/// This is the derivation the flowing path already takes, exported so the
/// BINDING path takes the same one. `int32_t first = doubled[0];` is a
/// local whose initializer is an element read, and the assigned-value
/// reader that derives local initializers had no arm for a subscript at
/// all — so the name carried nothing into its uses even where the write
/// that filled the container states its contents exactly. Two readers
/// answering one construct differently is the defect; one reader, asked
/// from both places, is the fix.
///
/// operandWindow is how a sub-expression of the read (the index, an
/// element of the construction, the value a `v[K] = x` wrote) is
/// derived — the caller's own reader, so the guards in scope there apply
/// here too.
std::optional<SignedWindow>
elementReadWindow(const clang::Expr *Read, const OperandWindowFn &operandWindow,
                  const std::vector<GuardFact> &EnclosingConditions,
                  const clang::CompoundStmt *Body);

/// True when E names a STRUCTURED BINDING — one of the identifiers in an
/// `auto [a, b, c] = ...` decomposition. [dcl.struct.bind] binds the i-th
/// name to the i-th element of the decomposed value, so the construction
/// that built it states what the name holds.
///
/// A BindingDecl is NOT a VarDecl, so every gate testing for a local
/// variable looks straight past one; this names the shape so such a gate
/// can admit it.
bool isStructuredBindingName(const clang::Expr *E);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
