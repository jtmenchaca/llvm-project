//
// Length / equality / regex_match / starts_with guard readers for the
// string-image ladder. Private helpers stay file-local.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_LENGTHGUARDS_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_LENGTHGUARDS_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

void narrowLengthByConditions(const clang::ValueDecl *Str,
                              const std::vector<GuardFact> &Conditions,
                              int64_t &Lo, std::optional<int64_t> &Hi);

const clang::ValueDecl *stringValueDecl(const clang::Expr *E);

std::optional<std::string>
regexMatchGuardGrammar(const clang::ValueDecl *Str,
                       const std::vector<GuardFact> &Conditions);

/// The grammar a run of per-position character guards proves for a
/// string whose length the same guards already pinned to exactly
/// Length: `text.size() == 2 && text[0] >= 'A' && text[0] <= 'Z' &&
/// text[1] >= 'A' && text[1] <= 'Z'` states, position by position, the
/// byte window each character falls in ([string.access] gives
/// `operator[](pos)` the character at that position), so the whole
/// value's set is the concatenation of those windows — `^[A-Z][A-Z]$`.
///
/// Nothing unless EVERY position of the pinned length carries a
/// narrowed, non-empty window. A position the guards left alone admits
/// any byte, which is this unit having read nothing there rather than a
/// fact derived about it; returning a `.` for it would hand the judge a
/// set it never determined and let it refute a value wrongly (the same
/// reasoning deriveStringImage's own "any string is not a fact" tail
/// already carries).
std::optional<std::string>
characterClassGuardGrammar(const clang::ValueDecl *Str,
                           const std::vector<GuardFact> &Conditions,
                           int64_t Length);

std::optional<std::string>
startsWithGuardGrammar(const clang::ValueDecl *Str,
                       const std::vector<GuardFact> &Conditions);

std::optional<std::vector<std::string>>
equalityGuardLiterals(const clang::ValueDecl *Str,
                      const std::vector<GuardFact> &Conditions);

/// The literal text a single `Str == "..."` leaf compares against, read
/// out of either spelling of the comparison (a BinaryOperator, or the
/// CXXOperatorCallExpr an overloaded operator== on std::string produces).
/// Nothing for any other condition shape. Exposed for the dead-guard
/// reader, which asks whether that literal is a member of the grammar
/// the enclosing guards already proved.
std::optional<std::string>
stringEqualityLeafLiteral(const clang::Expr *Cond, const clang::ValueDecl *Str);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
