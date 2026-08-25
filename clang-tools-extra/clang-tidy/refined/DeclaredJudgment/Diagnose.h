//
// Diagnostic spellings, converting-construction peels, and shared wire
// helpers — Implementation locality for every declare.* judge. Not an
// external Seam; Depth stays at checkDeclaredJudgments.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_DIAGNOSE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_DIAGNOSE_H

#include "DeclaredRefinement.h"
#include "FloatPremise.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// The [Lo, Hi] length window a Validator's own SizeWindow constraint
/// declares. An absent side stays std::nullopt. Returns std::nullopt
/// entirely when Constraints carries no SizeWindow.
struct LengthWindow {
  std::optional<int64_t> Lo;
  std::optional<int64_t> Hi;
};
std::optional<LengthWindow>
declaredLengthWindow(const std::vector<DeclaredConstraint> &Constraints);

std::string windowSpelling(const SignedWindow &Window);
std::string declaredTypeName(const DeclaredRefinement &Declared);
std::string exactSetSpelling(const std::vector<int64_t> &Values);
std::string floatEndpointSpelling(double Value);
std::string floatWindowSpelling(const FloatWindow &Window);

bool isLiteralExpr(const clang::Expr *Init);

/// Peels converting-constructor / cast / temporary wrappers down to the
/// expression the construction site actually flows.
const clang::Expr *peelConvertingConstruction(const clang::Expr *Init);

/// Peels Init down to the StringLiteral it flows, or nullptr.
const clang::StringLiteral *literalStringArgument(const clang::Expr *Init);

/// RefinedSet wire union(word(m0), union(word(m1), ...)) over Members.
std::string wordUnionSetWire(const std::vector<std::string> &Members);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_DIAGNOSE_H
