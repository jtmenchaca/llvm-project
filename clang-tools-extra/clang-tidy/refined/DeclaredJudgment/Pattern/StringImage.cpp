#include "DeclaredJudgment/Pattern/StringImage.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

std::string anyByteLengthGrammar(int64_t Lo, std::optional<int64_t> Hi) {
  std::string Text = "^.{" + std::to_string(Lo) + ",";
  if (Hi)
    Text += std::to_string(*Hi);
  Text += "}$";
  return Text;
}

std::string anchoredRegexText(const std::string &Text) {
  std::string Anchored = Text;
  if (Anchored.empty() || Anchored.front() != '^')
    Anchored = "^" + Anchored;
  if (Anchored.empty() || Anchored.back() != '$' ||
      (Anchored.size() >= 2 && Anchored[Anchored.size() - 2] == '\\'))
    Anchored += "$";
  return Anchored;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
