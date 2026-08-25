#include "DeclaredJudgment/Pattern/ToStringGrammar.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

int digitCount(int64_t Val) {
  int Digits = 1;
  while (Val >= 10) {
    Val /= 10;
    ++Digits;
  }
  return Digits;
}

std::optional<HexDigitGrammar> hexDigitGrammar(int64_t Lo, int64_t Hi) {
  if (Lo < 0 || Hi > 15 || Lo > Hi)
    return std::nullopt;
  if (Hi <= 9)
    return HexDigitGrammar{"^[0-9]$", "string (a decimal digit)"};
  if (Lo >= 10)
    return HexDigitGrammar{"^[a-f]$", "string (a letter in [a-f])"};
  return HexDigitGrammar{"^[0-9a-f]$", "string (a hex digit)"};
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
