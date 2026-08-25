//
// std::string(Count, Char) fill / codepoint-repeat construction reader.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_FILL_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_FILL_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

struct FillConstruction {
  int64_t CountLo;
  /// Nothing when the count carries no upper bound this reader can state
  /// — a `size_type` position fed an unconstrained signed parameter. The
  /// image is then a length-[CountLo, ∞) sequence, which is still a set
  /// the containment judgment decides; it is not a reason to decline.
  std::optional<int64_t> CountHi;
  std::optional<char> Char;
};

std::optional<FillConstruction>
readFillConstruction(clang::ASTContext &Context, const clang::Expr *Init,
                     const ConstructionSite &Site);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
