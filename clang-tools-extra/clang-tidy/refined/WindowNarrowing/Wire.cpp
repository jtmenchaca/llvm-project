#include "WindowNarrowing.h"

namespace clang::tidy::refined {

std::string windowWire(int64_t Lo, int64_t Hi) {
  std::string Wire;
  Wire += R"({"forms":[)";
  Wire += R"({"form":"atLeast","a":{"num":)" + std::to_string(Lo) + R"(,"exp":0}},)";
  Wire += R"({"form":"atMost","a":{"num":)" + std::to_string(Hi) + R"(,"exp":0}},)";
  Wire += R"({"form":"integer"}]})";
  return Wire;
}

std::string oneOfWire(int64_t Value) {
  return oneOfWire(std::vector<int64_t>{Value});
}

std::string oneOfWire(const std::vector<int64_t> &Values) {
  std::string Wire;
  Wire += R"({"forms":[{"form":"oneOf","w":[)";
  for (std::size_t I = 0; I < Values.size(); ++I) {
    if (I != 0)
      Wire += ",";
    Wire += R"({"num":)" + std::to_string(Values[I]) + R"(,"exp":0})";
  }
  Wire += "]}]}";
  return Wire;
}

std::string windowMinusOneOfWire(int64_t Lo, int64_t Hi,
                                  const std::vector<int64_t> &Values) {
  std::string Wire;
  Wire += R"({"forms":[{"form":"difference","A":)";
  Wire += windowWire(Lo, Hi);
  Wire += R"(,"B":)";
  Wire += oneOfWire(Values);
  Wire += "}]}";
  return Wire;
}

} // namespace clang::tidy::refined
