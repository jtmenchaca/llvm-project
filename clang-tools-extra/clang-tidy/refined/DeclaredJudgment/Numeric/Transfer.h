//
// Deep Module: arithmetic / call / ternary / index TRANSFER of a flowing
// expression into a SignedWindow. Mutual recursion between operand
// windows and the transfer ladder stays inside this Module.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRANSFER_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRANSFER_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include <functional>
#include <optional>
#include <string>
#include <utility>

namespace clang::tidy::refined {
namespace declared_judgment {

using OperandWindowFn =
    std::function<std::optional<SignedWindow>(const clang::Expr *)>;

struct TransferredImage {
  std::optional<SignedWindow> Window;
  /// Set only by the bodiless-callee arm — return TYPE NAME spelling.
  std::optional<std::string> TypeName;
};

/// Transfer Root through the arithmetic/call/ternary/index ladder.
TransferredImage computeTransferred(clang::ASTContext &Context,
                                    const ConstructionSite &Site,
                                    const clang::Expr *Root);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
