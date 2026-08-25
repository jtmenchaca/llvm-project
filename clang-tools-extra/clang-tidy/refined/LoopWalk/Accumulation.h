//
// loop.1: the accumulate-then-divide relational program — recognition,
// term lowering, and kernel_walk answer reading.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_LOOPWALK_ACCUMULATION_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_LOOPWALK_ACCUMULATION_H

#include "WindowNarrowing.h"
#include <optional>
#include <string>

namespace clang {
class BinaryOperator;
class CompoundAssignOperator;
class Expr;
class Stmt;
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {
namespace loop_walk {

/// A known-state wire spelling {"top":true} — the Mean slot's seed and
/// the counter-slot fallback when InBody is absent.
extern const std::string TopStateWire;

/// True when Body is exactly one statement `total += <term>;`.
const clang::CompoundAssignOperator *
singleAccumulationStatement(const clang::Stmt *Body,
                             const clang::VarDecl *Total);

/// Counts every `<Total> / <anything>` inside Expression and remembers
/// the first. Nested lambda/local-aggregate bodies are not descended
/// into. *CountOut receives the total count; the return is the FIRST
/// found, or nullptr if none.
const clang::BinaryOperator *divisionsOfTotalIn(const clang::Expr *Expression,
                                                 const clang::VarDecl *Total,
                                                 int *CountOut);

/// True when Term reads the loop counter and integer literals only.
bool termReadsCounterOnly(const clang::Expr *Term,
                          const clang::VarDecl *Counter);

/// The lowered "loopAccum" body effect for Term over the fixed slot
/// layout {total=0, counter=1, bound=2, mean=3}. Empty string when the
/// term shape has no lowering this unit builds.
std::string lowerTermEffect(const clang::Expr *Term);

/// The window a fixed-width signed integer read as a wire "set" state.
std::string stateWireOfWindow(const SignedWindow &Window);

/// Reads a kernel_walk "states" answer's slot Index back into a plain
/// [Lo, Hi] window, or nothing.
std::optional<SignedWindow> walkAnswerWindow(const std::string &Raw,
                                             int SlotIndex);

} // namespace loop_walk
} // namespace clang::tidy::refined

#endif
