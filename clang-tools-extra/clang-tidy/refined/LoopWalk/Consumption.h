//
// Consumption gates: a refusal is owed only where a VALUE is asked —
// loop.3's body-written-local gate, loop.2's counter-flow gate, and the
// StatementWalk-owned step-shape skip.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_LOOPWALK_CONSUMPTION_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_LOOPWALK_CONSUMPTION_H

#include <cstddef>
#include <vector>

namespace clang {
class ForStmt;
class Stmt;
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {
namespace loop_walk {

/// True when the loop's own body writes at least one local that some
/// LATER top-level statement (Top[StartAfter..]) reads.
bool aBodyWrittenLocalIsReadAfter(const clang::Stmt *LoopBody,
                                   const std::vector<const clang::Stmt *> &Top,
                                   size_t StartAfter);

/// True when the counter's own numeric value flows (via a direct
/// assignment RHS somewhere in LoopBody) into a local that a LATER
/// top-level statement reads.
bool counterFlowsIntoConsumedLocal(const clang::Stmt *LoopBody,
                                    const clang::VarDecl *Counter,
                                    const std::vector<const clang::Stmt *> &Top,
                                    size_t StartAfter);

/// True when For's counter is stepped by EXACTLY the shape
/// StatementWalk.cpp's loop-carried-window member reads, in either the
/// increment clause or a body statement.
bool counterMatchesStatementWalkStepShape(const clang::ForStmt *For);

} // namespace loop_walk
} // namespace clang::tidy::refined

#endif
