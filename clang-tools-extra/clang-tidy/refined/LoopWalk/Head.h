//
// The canonical counted-for head: T i = <int-literal>; i <op> n; ++i.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_LOOPWALK_HEAD_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_LOOPWALK_HEAD_H

#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include <cstdint>
#include <optional>

namespace clang {
class ForStmt;
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {
namespace loop_walk {

/// One canonical counted-loop head: the loop variable's own Decl, its
/// start value (an int literal, mirroring StatementWalk.cpp's own
/// integerLiteralValue-gated seed reading), the comparison opcode
/// against the bound, and the bound expression itself.
struct CountedHead {
  const clang::VarDecl *Counter;
  int64_t Start;
  clang::BinaryOperatorKind CondOp;
  const clang::Expr *Bound;
};

/// Reads For's head as a CountedHead, or declines. The init must be a
/// single-declarator `T i = <int literal>;`; the condition either one
/// `i <op> <bound>` leaf (either spelling, `i < n` or `n > i`) against
/// the SAME counter, or an `&&` CHAIN of leaves where AT LEAST ONE
/// conjunct is such a comparison against the counter. The increment is
/// exactly `++i`/`i++`.
std::optional<CountedHead> countedHeadOf(const clang::ForStmt *For);

} // namespace loop_walk
} // namespace clang::tidy::refined

#endif
