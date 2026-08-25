//
// Expression peeling and std::chrono / istringstream record recognition
// shared by every ChronoCalendar recognizer.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_PEEL_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_PEEL_H

#include "llvm/ADT/StringRef.h"
#include <cstdint>
#include <optional>

namespace clang {
class CXXRecordDecl;
class Expr;
} // namespace clang

namespace clang::tidy::refined {
namespace chrono_calendar {

/// Peels E down past parens AND every "invisible" wrapper node a
/// class-typed sub-expression can carry — ImplicitCastExpr,
/// ExprWithCleanups (a FullExpr, [class.temporary]'s own destructor
/// bookkeeping around a full-expression), MaterializeTemporaryExpr
/// (the temporary materialization a class-typed prvalue gets before
/// binding), and CXXBindTemporaryExpr. `ymd + months{1}` in the
/// fixture's own spelling puts an ExprWithCleanups/
/// MaterializeTemporaryExpr around the `months{1}` temporary itself,
/// AND `months`'s own constructor takes `const int&` (measured:
/// `CXXTemporaryObjectExpr 'void (const int &)'`), which wraps its OWN
/// literal argument in a second MaterializeTemporaryExpr — neither
/// layer is stripped by IgnoreParenImpCasts (used elsewhere in this
/// unit only for a plain-cast scalar with no reference-binding
/// wrapper, e.g. an already-unwrapped literal). Every recognizer below
/// that receives a RAW sub-expression (an operator's own argument, a
/// constructor's own argument, a visitor's LHS/RHS) peels through this
/// helper first, all the way down to integerLiteralOrNegated's own
/// leaf read.
const clang::Expr *peelToRealExpr(const clang::Expr *E);

/// True when Record names ClassName inside namespace std::chrono —
/// the same two-level DeclContext walk ChronoInstant.cpp's
/// isStdChronoStaticCall takes for a method's enclosing class, applied
/// here directly to a constructed type.
bool isStdChronoRecord(const clang::CXXRecordDecl *Record,
                       llvm::StringRef ClassName);

/// True when Record is `std::basic_istringstream<char, ...>` —
/// `std::istringstream`'s own underlying template name — the receiver
/// type literalStreamSource reads a compile-time source string off.
/// Lives directly in namespace std (one level, unlike the chrono
/// types above), the same shallow check StringIndexBounds.cpp's
/// isInStdNamespace() takes for basic_string.
bool isStdIstringstreamRecord(const clang::CXXRecordDecl *Record);

/// Peels E down to the integer literal it names, or the negation of
/// one (`-N`, a UnaryOperator(UO_Minus) wrapping an IntegerLiteral) —
/// the one literal-value shape every chrono field/duration
/// single-argument constructor's own argument takes. Shared by
/// chronoFieldLiteral (a calendar field constructor's argument),
/// recognizeDurationLiteral (a duration constructor's argument), and
/// the bare-int overloads of the conventional `operator/` chain
/// ([time.cal.operators]p"operator/(const year&, int)" and its
/// siblings, which accept a plain `int` in place of a `month`/`day`
/// object).
std::optional<int64_t> integerLiteralOrNegated(const clang::Expr *E);

/// Peels E down to the integer literal a single-argument chrono
/// calendar-field constructor (`year{Y}`, `month{M}`, `day{D}`) wraps,
/// or nothing — the field constructors are all `explicit
/// TYPE(unsigned/int) noexcept` per [time.cal.day.members]/
/// [time.cal.month]/[time.cal.year.members], so each lowers to a
/// CXXConstructExpr (or, in a braced-init context, a
/// CXXTemporaryObjectExpr, which IS a CXXConstructExpr) with exactly
/// one argument, read via integerLiteralOrNegated. ALSO recognizes a
/// reference to one of [time.syn]'s own predefined month/weekday
/// constants (`June`, `February`, ...: "inline constexpr month
/// January{1};" through "...December{12};") — a DeclRefExpr to a
/// VarDecl whose OWN initializer is exactly the same
/// `month{N}`/`weekday{N}` construction this function already reads,
/// so `year{Y}/June/day{D}` (the conventional operator/ syntax's
/// month-name spelling) resolves to the identical literal value
/// `year{Y}/month{6}/day{D}` would, one peel-through further.
std::optional<int64_t> chronoFieldLiteral(const clang::Expr *E,
                                          llvm::StringRef FieldClassName);

} // namespace chrono_calendar
} // namespace clang::tidy::refined

#endif
