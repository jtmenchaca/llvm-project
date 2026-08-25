//
// Decimal digit-count and single-nibble hex grammars for to_string /
// format("{:x}") arms of judgePatternSite.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_TOSTRINGGRAMMAR_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_TOSTRINGGRAMMAR_H

#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

int digitCount(int64_t Val);

struct HexDigitGrammar {
  std::string RegexText;
  std::string Naming;
};

std::optional<HexDigitGrammar> hexDigitGrammar(int64_t Lo, int64_t Hi);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
