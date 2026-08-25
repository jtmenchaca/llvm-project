//
// Whether a local's declaration initializer is its one and only value
// for its whole lifetime in Body — gates Numeric's second-pass transfer
// ladder. Small Interface; walker Implementation is private.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_SINGLEASSIGNMENT_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_SINGLEASSIGNMENT_H

namespace clang {
class CompoundStmt;
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {
namespace declared_judgment {

/// True when Var's own declaration initializer is provably its ONE AND
/// ONLY value for its whole lifetime inside Body — no reassignment
/// (plain or compound), no increment/decrement, never passed to a
/// non-const lvalue-reference parameter (which can store through the
/// reference), and its address is never taken anywhere in Body.
bool isSingleAssignmentLocal(const clang::VarDecl &Var,
                             const clang::CompoundStmt &Body);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
