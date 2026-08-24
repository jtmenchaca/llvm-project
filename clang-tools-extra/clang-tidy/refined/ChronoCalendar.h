//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The calendar unit: date.2 through date.6 in docs/product/src/data/
// date.ts — `std::chrono::year_month_day` construction and validity
// ([time.cal.ymd]'s `ok()`), calendar arithmetic across month/year
// boundaries ([time.cal.ymd.nonmembers]'s `operator+`, `sys_days`
// day-count arithmetic), weekday/ISO-week reads ([time.cal.wd]'s
// `weekday{sys_days}`), and ISO/non-ISO-subset format-string parsing
// against a compile-time-literal source ([time.parse], [time.format]).
//
// A literal `year_month_day{year{Y}, month{M}, day{D}}` construction,
// OR the conventional `operator/` construction syntax
// (`2024y/February/29`, `29d/February/2024y`, [time.cal.operators] —
// peeled back to the same three literal fields), is fully decidable
// from the AST alone via [time.cal.day]/[time.cal.month]/
// [time.cal.year]'s own closed-form `ok()` clauses (date.2) — no
// kernel ask needed, the same "a fully-known construction never gets
// a deferred answer" floor StringIndexBounds.cpp's literal-index path
// already takes. A `months{N}`/`years{N}` shift of a literal date
// (date.3) is likewise decided LOCALLY:
// [time.cal.ymd.nonmembers]p"operator+(const year_month_day&, const
// months&)"/p"operator+(const year_month_day&, const years&)" pin the
// year/month roll-over and day carry-through exactly, so the shifted
// triple's own `ok()` is decided the same way date.2's is. A
// `days{N}` shift of a literal `sys_days` DOES ask `kernel_calendar`'s
// `epochDays`/`isoDate` ops (day-count arithmetic is not decidable
// from the (year,month,day) fields alone the way a months/years shift
// is), and date.4's `isoCalendar` op likewise needs the kernel's
// proved ISO-week algorithm — both the same calendar kernel entry
// Python's `date_construction_value`/`date_shifted_by_timedelta`/
// `date_weekday_value` (packages/refinedpy) and TS's
// `temporal_membership.go`'s `calendarAskOf` already ask. Every kernel
// ask here takes a LITERAL date's already-local-derived Y/M/D as
// concrete wire integers — a windowed (ParmVarDecl-typed) year/month/
// day is not a compile-time constant this walk can marshal onto the
// wire at all, so a non-literal field is left unrecognized by this
// unit's collector entirely.
//
// Parsing (date.5/date.6): a `std::chrono::parse`/`from_stream` call
// whose FORMAT string is a compile-time literal AND whose STREAM
// source traces back to a literal-initialized `std::istringstream` is
// likewise fully decidable — [time.parse.spec]'s ISO-subset flags
// (`%Y`, `%m`, `%d`, `%H`, `%M`, `%S`, plus the `%F`/`%T` aliases that
// expand to them) are transcribed and scanned against the literal
// source directly; [time.parse]p"failure"'s own `setstate
// (ios_base::failbit)` clause decides a format/source mismatch, and
// this file's own `ok()` decision procedure decides a well-parsed but
// invalid calendar date. A non-literal STREAM source stays a genuine
// runtime remainder ("parse-source-not-literal"); a format flag
// outside the transcribed ISO subset stays a named remainder
// ("parse-flag-<x>-not-transcribed", the Python adapter's `strptime`
// stage 2 is the reference for this shape) rather than an assumed
// verdict.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONOCALENDAR_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONOCALENDAR_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per recognized calendar
/// construct this unit determines is UNDETERMINED or a decided FIRE
/// (an invalid literal date, a format/source mismatch, or an unsafe
/// kernel-seam failure, per this file's "determined or undetermined"
/// discipline — never a silent decline). Recognized shapes, each
/// independently determined:
///
///  - date.2 (construction/validity): a literal
///    `year_month_day{year{Y}, month{M}, day{D}}` — Y, M, D all
///    compile-time integer constants, read either from the direct
///    3-argument constructor OR the conventional `operator/` chain
///    ([time.cal.operators]) peeled back to the same three fields —
///    decides `ok()` outright from [time.cal.day]/[time.cal.month]/
///    [time.cal.year]'s own closed clauses (no kernel ask). An
///    INVALID literal date is a DECIDED FIRE ("invalid-calendar-
///    date"), not an open question, mirroring StringIndexBounds.cpp's
///    literal-out-of-range path. A year_month_day whose Y/M/D is not
///    a compile-time constant (a ParmVarDecl-typed field) is not
///    recognized by this unit's collector at all.
///  - date.3 (calendar arithmetic): a `months{N}`/`years{N}` shift of
///    a literal date is decided LOCALLY (the year/month roll-over and
///    day carry-through [time.cal.ymd.nonmembers]'s own returns
///    clauses pin exactly) — an invalid shifted result is a DECIDED
///    FIRE ("invalid-calendar-date: shifted-result ..."). A `days{N}`
///    shift of a literal `sys_days` asks `kernel_calendar`'s
///    `epochDays` (forward) then `isoDate` (the self-certifying
///    inverse), since day-count arithmetic is not locally decidable
///    the way months/years arithmetic is.
///  - date.4 (weekday/ISO weeks): `weekday{sys_days{ymd}}` on a
///    literal date asks `kernel_calendar`'s `isoCalendar` op and reads
///    its own `weekday` FIELD (the ISO Monday=1..Sunday=7 encoding
///    [time.cal.wd]p"iso_encoding" states) — the calendar kernel's
///    SEPARATE `weekday` op (Python-adapter-shaped, Monday=0
///    `pyWeekday`) is deliberately NOT used here, since the C++
///    surface's own `weekday::iso_encoding()` is the ISO convention,
///    not Python's.
///  - date.5/date.6 (parsing): `std::chrono::parse(fmt, tp)` /
///    `from_stream(is, fmt, tp)` whose FORMAT is a compile-time
///    literal AND whose STREAM traces to a literal-initialized
///    `std::istringstream` are DECIDED: an unsupported (non-ISO-
///    subset) flag reports undetermined naming "parse-flag-<x>-not-
///    transcribed"; a literal source that does not match the literal
///    format is a DECIDED FIRE ("parse-fails-format-mismatch", per
///    [time.parse]p"failure"'s own failbit clause); a well-formed
///    parse of an invalid calendar date is a DECIDED FIRE ("parse-
///    fails-invalid-calendar-date", decided by this file's own ok()
///    procedure). A non-literal STREAM source (the format is literal
///    but the source text is not) reports undetermined naming
///    "parse-source-not-literal" — the one genuine runtime remainder
///    this unit still names rather than approximates.
///
/// Emits no diagnostic on every DETERMINED-VALID path (the same
/// no-diagnostic-on-success shape GuardedDivide.cpp's discharged
/// premise already takes). date.3's `days{N}`-shift and date.4's
/// weekday rows additionally call recordRefinedWindow
/// (RefinedWindows.h) with the exact singleton scalar each determines
/// (the shifted epoch-day count; the ISO weekday number) — every
/// other valid-construction row does not, since a (year,month,day)
/// triple has no single [Lo,Hi] scalar that states it without
/// fabricating one.
void checkChronoCalendars(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONOCALENDAR_H
