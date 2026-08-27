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
  // `!in` — [ios.base]'s own `operator!`, which returns `fail()`. One
  // of the failure-state observers a program uses to ask whether the
  // parse above succeeded.
  if (Op->getOperator() == clang::OO_Exclaim && Op->getNumArgs() == 1)
    noteFailureRead(Op->getArg(0));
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

bool ChronoCalendarCollector::VisitCXXMemberCallExpr(
    clang::CXXMemberCallExpr *Call) {
  const auto *Method = Call->getMethodDecl();
  if (!Method)
    return true;
  // [ios.base]'s own failure-state observers. `fail()` and `good()`
  // report the failbit [time.parse]p"failure" sets; `rdstate()` and
  // `operator bool` hand back the state itself. A program calling one
  // of them after a parse is asking whether that parse succeeded.
  // `operator bool` is a CXXConversionDecl, whose name is not a simple
  // identifier at all (simpleName answers empty for it), so it is
  // recognized by node kind and converted-to type rather than by name.
  if (const auto *Conversion =
          clang::dyn_cast<clang::CXXConversionDecl>(Method)) {
    if (Conversion->getConversionType()->isBooleanType())
      noteFailureRead(Call->getImplicitObjectArgument());
    return true;
  }
  llvm::StringRef Name = simpleName(Method);
  if (Name == "fail" || Name == "good" || Name == "rdstate") {
    noteFailureRead(Call->getImplicitObjectArgument());
    return true;
  }
  if (Name != "ok")
    return true;
  if (!isStdChronoRecord(Method->getParent(), "year_month_day"))
    return true;
  const clang::Expr *Receiver =
      peelToRealExpr(Call->getImplicitObjectArgument());
  // `ymd.ok()` on a LOCAL reads the construction its own initializer
  // performed — the same one-level initializer peel every other
  // recognizer in this module takes for a local.
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Receiver)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Var->hasInit())
        Receiver = peelToRealExpr(Var->getInit());
    }
  }
  ValidityReads.push_back(Receiver);
  return true;
}

void ChronoCalendarCollector::markObservedValidity() {
  for (LiteralYmd &Ymd : Ymds) {
    const clang::Expr *Construct = peelToRealExpr(Ymd.ConstructExpr);
    for (const clang::Expr *Read : ValidityReads) {
      if (Read == Construct) {
        Ymd.ValidityObserved = true;
        break;
      }
    }
  }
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
  // The stream's text may be a std::format RESULT rather than a
  // literal. That is the round-trip shape, and it decides the parse
  // without any literal text — see formatProducedStreamSource's own doc
  // for the two clauses that make it decidable.
  std::optional<std::string> Producing = formatProducedStreamSource(StreamArg);
  ParseCalls.push_back({Whole, *Format, Source.value_or(""),
                        Source.has_value(), StreamArg,
                        /*FailureObserved=*/false, Producing.value_or("")});
}

/// The stream VarDecl an expression names, peeled through the casts and
/// parens an observer call's receiver carries.
static const clang::VarDecl *namedStreamVar(const clang::Expr *E) {
  if (!E)
    return nullptr;
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
  return Ref ? clang::dyn_cast<clang::VarDecl>(Ref->getDecl()) : nullptr;
}

void ChronoCalendarCollector::noteFailureRead(const clang::Expr *E) {
  if (const clang::VarDecl *Stream = namedStreamVar(E))
    FailureReads.push_back(Stream);
}

void ChronoCalendarCollector::markObservedFailures() {
  for (ParseCallFound &Found : ParseCalls) {
    const clang::VarDecl *Stream = namedStreamVar(Found.StreamExpr);
    if (!Stream)
      continue;
    for (const clang::VarDecl *Read : FailureReads) {
      if (Read == Stream) {
        Found.FailureObserved = true;
        break;
      }
    }
  }
}

} // namespace chrono_calendar
} // namespace clang::tidy::refined
