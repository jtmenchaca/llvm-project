//
// loop.2: the guard's own window inside the body, and the dominating
// early-return lower-bound scan shared with loop.1's len>=1 premise.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_LOOPWALK_BOUND_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_LOOPWALK_BOUND_H

#include "LoopWalk/Head.h"
#include "WindowNarrowing.h"
#include <cstdint>
#include <optional>

namespace clang {
class ASTContext;
class CompoundStmt;
class ParmVarDecl;
class Stmt;
} // namespace clang

namespace clang::tidy::refined {
namespace loop_walk {

/// Walks Body's own top-level statements strictly before Before,
/// composing EVERY dominating early-return guard's own contribution
/// into the tightest lower bound they jointly prove for Param.
std::optional<int64_t> dominatingLowerBoundGuard(const clang::CompoundStmt *Body,
                                                  const clang::Stmt *Before,
                                                  const clang::ParmVarDecl *Param);

/// The counter's window INSIDE the body: [Start, Hi] where Hi comes
/// from the condition's own bound. When Body is supplied and a
/// dominating early-return guard narrows the bound parameter's own
/// LOWER edge, that narrowed floor replaces the parameter's
/// declared-type floor.
std::optional<SignedWindow> counterWindowInBody(
    clang::ASTContext &Context, const CountedHead &Head,
    const clang::CompoundStmt *Body, const clang::Stmt *LoopStmt);

} // namespace loop_walk
} // namespace clang::tidy::refined

#endif
