//
// AST collector for literal ymds, shifts, weekday constructions, and
// parse/from_stream call sites.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_COLLECT_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_COLLECT_H

#include "ChronoCalendar/LiteralYmd.h"
#include "ChronoCalendar/Parse.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include <vector>

namespace clang {
class BinaryOperator;
class CallExpr;
class CXXConstructExpr;
class CXXMemberCallExpr;
class CXXOperatorCallExpr;
class Expr;
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {
namespace chrono_calendar {

class ChronoCalendarCollector
    : public clang::RecursiveASTVisitor<ChronoCalendarCollector> {
public:
  /// date.2: every literal year_month_day construction that is NOT
  /// itself the base of a recognized shift (a bare `ok()`-relevant
  /// construction site, e.g. as an initializer). Also the entry point
  /// for date.4's `weekday{...}` recognition — CXXConstructExpr covers
  /// BOTH a braced-init VarDecl initializer (`weekday wd{sys_days{
  /// ymd}};`) and a functional-notation temporary
  /// (`weekday{sys_days{ymd}}` as a standalone expression, which
  /// RecursiveASTVisitor's WalkUpFromCXXTemporaryObjectExpr chains
  /// into this same Visit method since CXXTemporaryObjectExpr derives
  /// from CXXConstructExpr) — one recognizer for both shapes rather
  /// than a second visitor method that would double-count the
  /// temporary-object case.
  bool VisitCXXConstructExpr(clang::CXXConstructExpr *Construct);

  /// date.3: `ymd + days{N}` / `+ months{N}` / `+ years{N}`, plus
  /// `sys_days{ymd} + days{N}` (the sys_days constructor around a
  /// literal ymd peels through IgnoreParenImpCasts the same as any
  /// other conversion, since year_month_day's own `operator sys_days`
  /// is implicit).
  bool VisitBinaryOperator(clang::BinaryOperator *BO);

  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Op);

  /// date.5/date.6: `std::chrono::from_stream(is, fmt, tp, ...)` —
  /// the stream is the call's own first argument, unlike
  /// `parse(fmt,tp)`'s `is >> parse(...)` spelling, which is read at
  /// the enclosing operator>> site above instead (from_stream itself
  /// is also what operator>> calls, per [time.parse]p"parse"'s own
  /// returns clause, so recognizing both call shapes covers the same
  /// underlying [time.parse]/[time.format] surface twice, from its
  /// two different spellings).
  bool VisitCallExpr(clang::CallExpr *Call);

  /// `.ok()` on a year_month_day — the observer
  /// [time.cal.ymd.members] provides for asking whether a constructed
  /// date is a real calendar date. Records the receiver so
  /// markObservedValidity below can clear the matching construction's
  /// own report: a date whose validity the program itself reads back
  /// is being used as specified, not defectively.
  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *Call);

  /// Sets ValidityObserved on every recorded Ymd whose construction an
  /// `.ok()` call read back. Called once after the walk, since a
  /// `.ok()` on a LOCAL can be visited before or after the VarDecl
  /// whose initializer produced the construction — resolving the match
  /// at the end makes the reading order-independent.
  void markObservedValidity();

  /// Sets FailureObserved on every recorded parse call whose STREAM a
  /// failure-state observer read back — `in.fail()`, `!in`, `in.good()`,
  /// `in.rdstate()`. Called once after the walk for the same
  /// order-independence reason markObservedValidity is: the observer may
  /// be visited before or after the parse site on the same stream.
  void markObservedFailures();

  std::vector<LiteralYmd> Ymds;
  std::vector<LiteralShift> Shifts;
  std::vector<LiteralYmd> Weekdays;
  std::vector<ParseCallFound> ParseCalls;

private:
  /// Every expression an `.ok()` call was made on, peeled to the
  /// construction it names (through a local's own initializer).
  std::vector<const clang::Expr *> ValidityReads;

  /// Every stream VarDecl whose own failure state an observer read.
  std::vector<const clang::VarDecl *> FailureReads;

  /// Records Stream as failure-observed when E peels to a named stream
  /// variable. Shared by the member-call observers (`in.fail()`) and the
  /// `!in` operator spelling.
  void noteFailureRead(const clang::Expr *E);
  static bool isInStdChronoNamespace(const clang::FunctionDecl *FD);
  bool visitPossibleWeekday(const clang::Expr *E);
  void visitAddition(const clang::Expr *Whole, const clang::Expr *LHS,
                     const clang::Expr *RHS);

  /// Records one parse/from_stream call site. FormatArg is read as a
  /// compile-time literal, or this site is skipped entirely (an
  /// unreadable format string is outside what this walk was ever able
  /// to say anything about, format or no format — not a remainder to
  /// name). StreamArg is then independently read as a compile-time
  /// literal source, or the site is recorded with SourceIsLiteral
  /// false — a genuinely runtime remainder, since operator>>'s own
  /// stream is not something a literal format can make compile-time
  /// on its own.
  void visitParseSite(const clang::Expr *Whole, const clang::Expr *StreamArg,
                      const clang::Expr *FormatArg);
};

} // namespace chrono_calendar
} // namespace clang::tidy::refined

#endif
