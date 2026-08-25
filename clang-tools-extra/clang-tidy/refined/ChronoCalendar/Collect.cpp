#include "ChronoCalendar/Collect.h"
#include "ChronoCalendar/Peel.h"
#include "DeclNames.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace chrono_calendar {

bool ChronoCalendarCollector::VisitCXXConstructExpr(
    clang::CXXConstructExpr *Construct) {
  if (std::optional<LiteralYmd> Ymd = recognizeLiteralYmd(Construct)) {
    Ymds.push_back(*Ymd);
    return true;
  }
  visitPossibleWeekday(Construct);
  return true;
}

bool ChronoCalendarCollector::VisitBinaryOperator(clang::BinaryOperator *BO) {
  if (BO->getOpcode() != clang::BO_Add)
    return true;
  visitAddition(BO, BO->getLHS(), BO->getRHS());
  return true;
}

bool ChronoCalendarCollector::VisitCXXOperatorCallExpr(
    clang::CXXOperatorCallExpr *Op) {
  if (Op->getOperator() == clang::OO_Plus && Op->getNumArgs() == 2) {
    visitAddition(Op, Op->getArg(0), Op->getArg(1));
    return true;
  }
  // `is >> parse(fmt, tp)`: [time.parse]p"parse" states this
  // expression "calls from_stream(is, F, tp)" — the stream (LHS)
  // and the parse(...) call's own fmt argument (RHS's first
  // argument) are read here, at the operator>> site, since that is
  // the only AST node holding BOTH the stream and the format
  // together (parse(...) alone, as its own CallExpr, only carries
  // the format).
  if (Op->getOperator() == clang::OO_GreaterGreater &&
      Op->getNumArgs() == 2) {
    const auto *ParseCall =
        clang::dyn_cast<clang::CallExpr>(Op->getArg(1)->IgnoreParenImpCasts());
    if (ParseCall) {
      const auto *Callee = clang::dyn_cast_or_null<clang::FunctionDecl>(
          ParseCall->getCalleeDecl());
      if (Callee && simpleName(Callee) == "parse" &&
          isInStdChronoNamespace(Callee) && ParseCall->getNumArgs() >= 1) {
        visitParseSite(Op, Op->getArg(0), ParseCall->getArg(0));
      }
    }
  }
  return true;
}

bool ChronoCalendarCollector::VisitCallExpr(clang::CallExpr *Call) {
  const auto *Callee =
      clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
  if (!Callee || simpleName(Callee) != "from_stream" ||
      !isInStdChronoNamespace(Callee) || Call->getNumArgs() < 2)
    return true;
  visitParseSite(Call, Call->getArg(0), Call->getArg(1));
  return true;
}

bool ChronoCalendarCollector::isInStdChronoNamespace(
    const clang::FunctionDecl *FD) {
  const auto *ChronoNs =
      clang::dyn_cast<clang::NamespaceDecl>(FD->getDeclContext());
  if (!ChronoNs || ChronoNs->getName() != "chrono")
    return false;
  const auto *StdNs =
      clang::dyn_cast<clang::NamespaceDecl>(ChronoNs->getDeclContext());
  return StdNs && StdNs->isStdNamespace();
}

bool ChronoCalendarCollector::visitPossibleWeekday(const clang::Expr *E) {
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E);
  if (!Construct || Construct->getNumArgs() != 1)
    return true;
  if (!isStdChronoRecord(Construct->getConstructor()->getParent(), "weekday"))
    return true;
  if (std::optional<LiteralYmd> Ymd =
          recognizeLiteralYmd(Construct->getArg(0)))
    Weekdays.push_back(*Ymd);
  return true;
}

void ChronoCalendarCollector::visitAddition(const clang::Expr *Whole,
                                            const clang::Expr *LHS,
                                            const clang::Expr *RHS) {
  std::optional<LiteralYmd> Base = recognizeLiteralYmd(LHS);
  if (!Base)
    return;
  LiteralShift::ShiftUnit Unit;
  int64_t Amount;
  if (!recognizeDurationLiteral(RHS, Unit, Amount))
    return;
  Shifts.push_back({Whole, *Base, Unit, Amount});
}

void ChronoCalendarCollector::visitParseSite(const clang::Expr *Whole,
                                             const clang::Expr *StreamArg,
                                             const clang::Expr *FormatArg) {
  std::optional<std::string> Format = literalFormatString(FormatArg);
  if (!Format)
    return;
  std::optional<std::string> Source = literalStreamSource(StreamArg);
  ParseCalls.push_back(
      {Whole, *Format, Source.value_or(""), Source.has_value()});
}

} // namespace chrono_calendar
} // namespace clang::tidy::refined
