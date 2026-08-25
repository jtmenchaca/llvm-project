//
// declare.6 absence recognition: std::nullopt / empty-braced optional.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_COLLECT_ABSENCE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_COLLECT_ABSENCE_H

namespace clang {
class Expr;
} // namespace clang

namespace clang::tidy::refined {
namespace declared_judgment {

/// True when Init (after peelConvertingConstruction) is std::nullopt or
/// an empty-braced default construction of optional / Validator.
bool isExplicitAbsence(const clang::Expr *Init);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
