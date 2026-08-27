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
#include "clang/AST/ASTContext.h"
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

/// The declared alias AS WRITTEN — `Age`, not the lowercased spelling
/// declaredTypeName produces for the containment sentence's `type 'age'`
/// slot. The value-out-of-range family names the type as the program
/// declares it ("Age admits [0, 150]"), so it reads the alias here.
std::string declaredAliasName(const DeclaredRefinement &Declared);

std::string exactSetSpelling(const std::vector<int64_t> &Values);

/// The source text of E — the flowing expression as the program spells
/// it. The value-out-of-range sentence names the position it is about
/// ("m.at(\"a\") is 200"), which is the spelling rather than a
/// re-derived description. Empty text falls back to "the value".
std::string flowingExprSpelling(clang::ASTContext &Context,
                                const clang::Expr *E);
std::string floatEndpointSpelling(double Value);
std::string floatWindowSpelling(const FloatWindow &Window);

/// The ONE value-out-of-range sentence, for every axis that can reach a
/// singleton — integer, string, float. A derivation that named exactly
/// one value against a declared set built from compile-time constants
/// has no open question left, so the sentence names the POSITION and the
/// value it holds ("m.at(\"a\") is 200; Age admits [0, 150]") rather
/// than the containment family's set-versus-set phrasing, which states a
/// decided fact as an unresolved subset question.
///
/// ValueSpelling is the value as its own axis prints it: `200` for an
/// integer, `"aa"` with its quotes for a string, `{44}` / `{+∞}` for a
/// float set of one member. DeclaredSpelling is the declared set as the
/// program declares it — a window `[0, 150]`, a pattern `/^[A-Z]{2}$/`.
std::string valueOutOfRangeSentence(clang::ASTContext &Context,
                                    const clang::Expr *Value,
                                    const DeclaredRefinement &Declared,
                                    const std::string &ValueSpelling,
                                    const std::string &DeclaredSpelling);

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
