//
// The boolean transfer: which of {false, true} a bool-valued expression
// can be, carried as the integer set [conv.prom]/6 gives it — "A prvalue
// of type bool can be converted to a prvalue of type int, with false
// becoming zero and true becoming one" (specifications/cpp/source/
// expressions.tex lines 980-984).
//
// Every other transfer arm in this Module reads an INTEGER expression.
// A bool never reached them: signedIntegerWindow (WindowNarrowing.h)
// declines bool by name, so a bool parameter, a bool local, and every
// logical operator over them answered nothing, and the sites consuming
// them reported "no judge for" or fell back to a hull. This unit is the
// one place a bool's own two-point set is derived; the integer ladder
// then carries it unchanged, since a bool's image under [conv.prom]/6
// IS an integer set.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_BOOLEAN_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_BOOLEAN_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "DeclaredJudgment/Numeric/Transfer.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

/// The set a BOOL-VALUED expression can take, as the {0} / {1} / {0, 1}
/// integer set [conv.prom]/6 names. Answers std::nullopt when E is not
/// of type bool, or when its value is a bool this unit cannot pin
/// tighter than "either" — in which case the caller gets {0, 1}, never
/// nothing, because a bool has exactly two values and the whole sort IS
/// a true, closed answer ([basic.fundamental]/10: "Values of type bool
/// are either true or false").
///
/// Shapes read, each named by its clause:
///   - `true` / `false` — CXXBoolLiteralExpr, the value itself.
///   - `!x` — [expr.unary.op]/9: the operand contextually converted to
///     bool, the result the complement. Complements the operand's set.
///   - `a && b` / `a || b` — [expr.log.and]/[expr.log.or]: the result
///     is true iff both / either operand is true. Computed pointwise
///     over the operand sets, so `true || b` is {1} (the short-circuit
///     the clause guarantees) and `a && b` over two unknowns is {0, 1}.
///   - `a == b` / `a != b` on bool operands — the pointwise equality /
///     exclusive-or of the two sets. `true != true` is {0}; `true !=
///     b` over an unknown b is {0, 1}.
///   - a bool NAME (parameter or local) — its enclosing guards decide:
///     a guard proving the name true gives {1}, one proving it false
///     gives {0}, and an unguarded name gives the whole sort {0, 1}.
///     A local's own single-assignment initializer is read through this
///     same ladder first, so `bool a = true;` gives {1} at every use.
std::optional<SignedWindow> booleanWindow(clang::ASTContext &Context,
                                          const ConstructionSite &Site,
                                          const clang::Expr *E,
                                          const OperandWindowFn &operandWindow);

/// True when E's type is bool after the implicit conversions are
/// peeled — the test every caller uses before consulting booleanWindow,
/// since a bool reaching an int position wears an IntegralCast that
/// makes the OUTER expression's type int.
bool isBooleanValued(const clang::Expr *E);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
