//
// Collects dereference sites (unary `*`, `->`, array subscript, and
// recognized smart-pointer operator*()/operator->() calls) inside a
// function body.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_COLLECT_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_COLLECT_H

#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace null_dereference {

/// {the dereferencing expression, its base expression (not yet peeled
/// to a ValueDecl — the caller decides recognized vs.
/// named-construct-decline)}.
using DerefSite =
    std::pair<const clang::Expr *, const clang::Expr *>;

/// Walks Body and returns every collected dereference site. Bases
/// rooted at `this`, weak_ptr `.lock()` results, non-smart-pointer
/// overloaded operators, and the outer MemberExpr of a smart-pointer
/// `sp->field` desugar are excluded at collection time.
std::vector<DerefSite> collectDereferenceSites(clang::Stmt *Body);

} // namespace null_dereference
} // namespace clang::tidy::refined

#endif
