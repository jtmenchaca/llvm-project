//
// The float-to-integer conversion's own image, [conv.fpint].
//
// The clause states two things and this unit reads both. The value is
// truncated — the fractional part is discarded, toward zero — AND "if the
// truncated value cannot be represented in the destination type, the
// behavior is undefined." So a conversion has three outcomes, not one:
//
//   - the operand's window is derivable and its truncation fits the
//     destination: the truncated window, an ordinary determined set;
//   - the operand's window is derivable and its truncation does NOT fit:
//     no value set exists at all, because the standard defines none;
//   - the operand's window is not derivable (an unguarded double, whose
//     set is every finite value plus both infinities and NaN): the
//     conversion's result is the destination's whole range wherever it is
//     defined at all, and undefined everywhere else — either way nothing
//     narrower than the destination type is claimable.
//
// LocalWindow.cpp's own assignedValueWindow already answers the first
// outcome inside the integer window carrier. This unit names the other
// two, which a SignedWindow cannot state.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_FLOATTOINT_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_FLOATTOINT_H

#include "DeclaredJudgment/ConstructionSite.h"
#include <optional>
#include <string>

namespace clang {
class ASTContext;
class Expr;
class VarDecl;
} // namespace clang

namespace clang::tidy::refined {
namespace declared_judgment {

/// What a float-to-integer conversion reaching a construction site
/// produces, when the truncated window arms of the ordinary integer
/// ladder have already declined it.
struct FloatToIntOutcome {
  /// True when the truncated value provably cannot be represented in the
  /// destination type — [conv.fpint]'s undefined behavior. The sentence
  /// names the operand's own value so the reader can check the claim.
  bool Undefined = false;
  /// The literal text of the operand, for the undefined-behavior
  /// sentence ("1e10").
  std::string OperandText;
  /// The destination type's own spelling, for the whole-range sentence
  /// ("int32_t").
  std::string DestinationName;
};

/// Reads Value — a construction site's flowing expression — as a
/// float-to-integer conversion whose image the ordinary integer window
/// ladder did not derive, either directly or through the single
/// straight-line local it names. std::nullopt when Value is not that
/// shape at all.
std::optional<FloatToIntOutcome>
floatToIntOutcome(clang::ASTContext &Context, const ConstructionSite &Site,
                  const clang::Expr *Value);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
