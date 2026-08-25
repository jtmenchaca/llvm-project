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
