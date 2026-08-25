//
// Flowing string image for declare.4/8 — ExactValue XOR GrammarSource XOR
// SetWire, plus a diagnostic Spelling.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_STRINGIMAGE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_PATTERN_STRINGIMAGE_H

#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

struct StringImage {
  std::optional<std::string> ExactValue;
  std::optional<std::string> GrammarSource;
  std::string Spelling;
  std::optional<std::string> SetWire;
};

std::string anyByteLengthGrammar(int64_t Lo, std::optional<int64_t> Hi);
std::string anchoredRegexText(const std::string &Text);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
