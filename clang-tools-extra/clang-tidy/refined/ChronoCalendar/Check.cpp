//
// Orchestrator for the ChronoCalendar Module — the sole definition of
// checkChronoCalendars. External Interface stays ChronoCalendar.h.
// ChronoCalendar.cpp is left on disk as the pre-split snapshot.
//
//===----------------------------------------------------------------------===//

#include "ChronoCalendar.h"
#include "ChronoCalendar/Collect.h"
#include "ChronoCalendar/KernelAsk.h"
#include "ChronoCalendar/LiteralYmd.h"
#include "ChronoCalendar/Ok.h"
#include "ChronoCalendar/Parse.h"
#include "DerivationTrace.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include <cstdint>
#include <optional>
#include <string>

namespace clang::tidy::refined {

void checkChronoCalendars(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  using namespace chrono_calendar;
  if (!Function->hasBody())
    return;

  ChronoCalendarCollector Collector;
  Collector.TraverseStmt(Function->getBody());
  Collector.markObservedValidity();
  Collector.markObservedFailures();

  // date.2: construction and validity. Fully local — no kernel ask —
  // since [time.cal.day]/[time.cal.month]/[time.cal.year]'s ok()
  // clauses and the Gregorian month-length table are closed-form over
  // three known integers.
  for (const LiteralYmd &Ymd : Collector.Ymds) {
    clang::SourceLocation Loc = Ymd.ConstructExpr->getBeginLoc();
    // A construction whose validity the program READS BACK through
    // `.ok()` carries no error here. [time.cal.ymd.members]'s
    // three-argument constructor is noexcept and its \effects clause
    // initializes y_/m_/d_ with no validation, so building an
    // out-of-range date is well-defined; `ok()` is the observer the
    // standard supplies for asking about it. Reporting the
    // construction would refuse a program that uses the type exactly
    // as specified.
    if (Ymd.ValidityObserved)
      continue;
    if (!ymdOk(Ymd.Year, Ymd.Month, Ymd.Day)) {
      Report(Loc, "invalid-calendar-date: year_month_day{" +
                      std::to_string(Ymd.Year) + "," +
                      std::to_string(Ymd.Month) + "," +
                      std::to_string(Ymd.Day) +
                      "} fails ok() (a decided defect, not an open "
                      "question — every field is a compile-time constant)");
      continue;
    }
    // Determined valid: emits no diagnostic, the same no-diagnostic-
    // on-success shape RefinedCheck::checkBandPremises and
    // GuardedDivide.cpp's discharged-premise path already take.
    // recordRefinedWindow is NOT called here: a year_month_day is a
    // (year,month,day) triple, not a single [Lo,Hi] scalar range —
    // RefinedWindow has no field that honestly states three known
    // values as one window without fabricating a composite this
    // unit's own site does not mean. date.3's shift result below
    // records a genuine scalar (the epoch-day count) instead.
  }

  // date.3: calendar arithmetic across month/year boundaries.
  // `months{N}`/`years{N}` shifts are decided LOCALLY
  // ([time.cal.ymd.nonmembers]'s own returns clauses pin the year/
  // month roll-over and the day carry-through exactly — see
  // shiftedYmdByMonths/shiftedYmdByYears above); `days{N}` shifts
  // still need the kernel's epochDays-then-isoDate round trip, since
  // a day-count shift is not decidable from the (year,month,day)
  // fields alone the way a months/years shift is.
  for (const LiteralShift &Shift : Collector.Shifts) {
    clang::SourceLocation Loc = Shift.Expr->getBeginLoc();
    if (!ymdOk(Shift.Base.Year, Shift.Base.Month, Shift.Base.Day)) {
      Report(Loc, "invalid-calendar-date: the shift's base date fails "
                  "ok() (a decided defect, not an open question)");
      continue;
    }

    if (Shift.Unit == LiteralShift::ShiftUnit::Months ||
        Shift.Unit == LiteralShift::ShiftUnit::Years) {
      int64_t ResultYear, ResultMonth, ResultDay;
      if (Shift.Unit == LiteralShift::ShiftUnit::Months)
        shiftedYmdByMonths(Shift.Base.Year, Shift.Base.Month, Shift.Base.Day,
                           Shift.Amount, ResultYear, ResultMonth, ResultDay);
      else
        shiftedYmdByYears(Shift.Base.Year, Shift.Base.Month, Shift.Base.Day,
                          Shift.Amount, ResultYear, ResultMonth, ResultDay);
      if (!ymdOk(ResultYear, ResultMonth, ResultDay)) {
        Report(Loc, "invalid-calendar-date: shifted-result "
                    "year_month_day{" +
                        std::to_string(ResultYear) + "," +
                        std::to_string(ResultMonth) + "," +
                        std::to_string(ResultDay) +
                        "} fails ok() (a decided defect, not an open "
                        "question — [time.cal.ymd.nonmembers]'s own note "
                        "states the day carry-through can make the "
                        "shifted result invalid, and every field here is "
                        "compile-time-derived)");
        continue;
      }
      // Determined valid: no diagnostic, the same silent-on-success
      // shape date.2's own valid-construction row already takes — a
      // (year,month,day) triple still has no honest single [Lo,Hi]
      // scalar to record.
      continue;
    }

    // Shift.Unit == Days: needs the kernel — the forward map
    // (epochDays) then the self-certifying inverse (isoDate) the same
    // two-step round trip boundary/exports_calendar.lean's own
    // isoDate arm performs.
    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "calendar arithmetic axis's epoch-day conversion could "
                  "not be asked)");
      continue;
    }
    std::optional<std::string> EpochAnswer = Seam->Ask1(
        "kernel_calendar",
        epochDaysWire(Shift.Base.Year, Shift.Base.Month, Shift.Base.Day));
    std::optional<int64_t> BaseDays =
        EpochAnswer ? intField(*EpochAnswer, "days") : std::nullopt;
    if (!BaseDays) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "base date's epoch-day count could not be determined)");
      continue;
    }

    int64_t ShiftedDays = *BaseDays + Shift.Amount;
    std::optional<std::string> InverseAnswer =
        Seam->Ask1("kernel_calendar", isoDateWire(ShiftedDays));
    std::optional<int64_t> ResultYear =
        InverseAnswer ? intField(*InverseAnswer, "year") : std::nullopt;
    std::optional<int64_t> ResultMonth =
        InverseAnswer ? intField(*InverseAnswer, "month") : std::nullopt;
    std::optional<int64_t> ResultDay =
        InverseAnswer ? intField(*InverseAnswer, "day") : std::nullopt;
    if (!ResultYear || !ResultMonth || !ResultDay) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "shifted date's inverse epoch-day-to-calendar "
                  "conversion could not be determined, or the shifted "
                  "day count is outside the PlainDate range)");
      continue;
    }
    // Determined: the proved forward-then-inverse round trip named the
    // exact resulting calendar date. Recorded as the shifted epoch-day
    // count, the plain integer axis this arithmetic actually rides on.
    recordRefinedWindow(Shift.Expr->getSourceRange(),
                        SignedWindow{ShiftedDays, ShiftedDays}, "sys_days");
  }

  // date.4: weekday / ISO weeks. weekday{sys_days{ymd}} on a literal
  // date asks the kernel's isoCalendar op (the ISO year/week/weekday
  // triple) and reads its own `weekday` field — ISO Monday=1..
  // Sunday=7, the same convention weekday::iso_encoding() states
  // ([time.cal.wd.members]p"iso_encoding"), NOT Python's Monday=0
  // pyWeekday the calendar kernel's separate `weekday` op answers.
  for (const LiteralYmd &Ymd : Collector.Weekdays) {
    clang::SourceLocation Loc = Ymd.ConstructExpr->getBeginLoc();
    if (!ymdOk(Ymd.Year, Ymd.Month, Ymd.Day)) {
      Report(Loc, "invalid-calendar-date: weekday{...}'s own date fails "
                  "ok() (a decided defect, not an open question)");
      continue;
    }
    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "ISO weekday/week question could not be asked)");
      continue;
    }
    std::optional<std::string> Answer = Seam->Ask1(
        "kernel_calendar", isoCalendarWire(Ymd.Year, Ymd.Month, Ymd.Day));
    std::optional<int64_t> Weekday =
        Answer ? intField(*Answer, "weekday") : std::nullopt;
    if (!Weekday) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "ISO weekday question returned nothing)");
      continue;
    }
    recordRefinedWindow(Ymd.ConstructExpr->getSourceRange(),
                        SignedWindow{*Weekday, *Weekday}, "weekday");
  }

  // date.5/date.6: parsing. A LITERAL source string parsed by a
  // LITERAL format string is fully decidable ([time.parse]p"failure"'s
  // own failbit clause pins what a format/source mismatch means; this
  // unit's own ymdOk pins what an invalid CALENDAR value means once
  // parsing itself succeeds) — a fully-known construction owes its
  // determination the same way a literal StringLiteral index
  // (StringIndexBounds.cpp) or a literal year_month_day (date.2 above)
  // does. Only a non-literal SOURCE (the stream's own text is not
  // readable from the AST) stays a genuine runtime remainder.
  for (const ParseCallFound &Found : Collector.ParseCalls) {
    // The DISPATCH seam for this reader's own answer about Found,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // parse call rather than per function, since without a span open
    // declineSpan writes onto no span at all — the
    // parse-source-not-literal Report below then reported an
    // undetermined whose trace carried no declined span, a reported
    // undetermined always naming a blocking construct that this span
    // is where it gets written down.
    SpanScope Span("chrono-calendar-parse", Found.Expr);
    clang::SourceLocation Loc = Found.Expr->getBeginLoc();
    // ROUND TRIP: the stream's text was PRODUCED by a std::format call
    // whose own chrono-format spec is the very one this parse consumes.
    // The parse then succeeds by construction, with no literal text
    // needed on either side — [time.format.spec] states what each
    // specifier emits, [time.parse.spec] states what the same flag
    // consumes, and every non-flag character passes through both
    // unchanged, so the scan matches field for field and leaves nothing
    // over. [time.parse]'s own failbit clause cannot fire.
    //
    // Checked BEFORE the not-a-literal decline below, which is the
    // honest verdict only for a source this walk can say nothing about
    // — and a format-produced source is one it can say everything
    // about.
    if (!Found.ProducingFormatStr.empty() &&
        chronoSpecOfFormatString(Found.ProducingFormatStr) ==
            Found.FormatStr) {
      // A format string naming a flag outside the transcribed ISO
      // subset still round-trips — the emit/consume pairing is stated
      // per-flag by the two clauses and holds for every flag, not only
      // the ones scanIsoSubsetFormat reads digits for. Nothing further
      // to decide, and nothing to report: determined, the same
      // silent-on-success shape a valid literal parse takes.
      continue;
    }

    if (!Found.SourceIsLiteral) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(), "parse-source-not-literal",
                     Found.Expr, Found.Expr,
                     "the format string is a compile-time constant, but "
                     "the stream's own source text could not be traced "
                     "to a literal-initialized std::istringstream, so "
                     "the value being parsed is not read from the AST")));
      continue;
    }

    std::string ExpandedFormat = expandIsoAliasFlags(Found.FormatStr);
    ParseResult Result = scanIsoSubsetFormat(ExpandedFormat, Found.SourceStr);

    if (Result.Outcome == ParseOutcome::UnsupportedFlag) {
      Report(Loc, std::string("undetermined: parse-flag-") +
                      Result.UnsupportedFlagChar +
                      "-not-transcribed (this unit transcribes only "
                      "[time.parse.spec]'s ISO-subset flags %Y, %m, %d, "
                      "%H, %M, %S, plus the %F/%T aliases that expand to "
                      "them; every other flag's own [time.parse.spec] "
                      "semantics are not yet transcribed, so no verdict "
                      "is claimed for a format string naming one)");
      continue;
    }

    if (Result.Outcome == ParseOutcome::FormatMismatch) {
      // A parse whose failure the program READS BACK carries no error
      // here. [time.parse]p"failure" makes the mismatched parse call
      // `setstate(ios_base::failbit)` — a well-defined outcome, not
      // undefined behavior — and [ios.base] supplies fail()/good()/
      // rdstate()/operator bool as the observers for asking about it.
      // Reporting it would refuse a program that uses the interface
      // exactly as specified, which is what A6.seed.boundary's own
      // parse_invalid_fails() does: it parses unparsable text on
      // purpose and returns in.fail(). The same reading the literal
      // ymd rows above take for a construction whose ok() is read.
      if (Found.FailureObserved)
        continue;
      // [time.parse]p"failure": "If the from_stream overload fails to
      // parse everything specified by the format string... setstate
      // (ios_base::failbit) is called" — both the literal source and
      // the literal format are compile-time constants, so whether
      // this clause's condition holds is itself fully decidable, the
      // same "a fully-known construction never gets a deferred
      // answer" floor this unit's other literal rows already take.
      Report(Loc,
             "parse-fails-format-mismatch: the literal source \"" +
                 Found.SourceStr + "\" does not match the literal format "
                 "\"" + Found.FormatStr +
                 "\" (a decided defect per [time.parse]'s failure clause "
                 "— setstate(ios_base::failbit) is called — not an open "
                 "question, since both strings are compile-time "
                 "constants)");
      continue;
    }

    // Result.Outcome == Ok: the literal source matched the literal
    // format's own shape. If the format named date fields at all
    // (%Y/%m/%d, directly or via %F), decide the parsed CALENDAR
    // value's own validity via ymdOk — the same decision procedure
    // date.2's literal construction already takes, since a
    // successfully-parsed year_month_day is just as fully known as a
    // literally-constructed one once the digits are read.
    if (Result.HasYear && Result.HasMonth && Result.HasDay) {
      if (!ymdOk(Result.Year, Result.Month, Result.Day)) {
        Report(Loc,
               "parse-fails-invalid-calendar-date: the parsed "
               "year_month_day{" +
                   std::to_string(Result.Year) + "," +
                   std::to_string(Result.Month) + "," +
                   std::to_string(Result.Day) +
                   "} fails ok() (a decided defect, not an open question "
                   "— [time.parse]p\"failure\" sets failbit only for a "
                   "malformed PARSE; a well-formed parse of an invalid "
                   "calendar date is this unit's own ymdOk verdict, "
                   "decided the same way date.2's literal construction "
                   "is)");
        continue;
      }
    }
    // Determined valid (or a time-of-day-only format naming no date
    // fields to validate): no diagnostic, the same silent-on-success
    // shape date.2's own valid-construction row already takes.
  }
}

} // namespace clang::tidy::refined
