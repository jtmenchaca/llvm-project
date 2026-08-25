//
// Content window a held `!Opt.has_value() || <*Opt comparisons>` guard
// proves for the non-empty case. Deref comparison helpers stay private.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_OPTIONALDEREF_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_OPTIONALDEREF_H

#include "WindowNarrowing.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

/// The content window a held `!Opt.has_value() || <conjunction of
/// *Opt comparisons>` guard proves for the NON-EMPTY case. std::nullopt
/// when Cond is not that shape or no conjunct reads.
std::optional<SignedWindow>
optionalContentWindowOf(const clang::Expr *Cond, const clang::ValueDecl *Opt,
                        SignedWindow Base);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
