//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// cpp-pins.md string.5's OUTPUT half: `std::format` producing a string
// whose set is the ISO date/time grammar `iso_datetime_window.go`
// already elects — the sibling to string.1's input-direction membership
// question (StringSets.cpp) and to the date lane's own <chrono> PARSING
// work, which this unit does not touch. Where string.1 asks "is this
// literal string a member of a compiled pattern," this unit instead
// RECORDS the pattern a std::format call's own RESULT is a member of —
// the set a downstream rfl::Pattern/Size sink judges by seq-subset, per
// JT's own coordinator ruling.
//
// Recognized shape: `std::format(fmt, value)` where `fmt` is a literal
// format string reading as EXACTLY one of four [time.format] conversion
// forms ("{:%F}", "{:%T}", "{:%FT%T}", "{:%FT%TZ}" — [time.format.spec],
// specifications/cpp/source/time.tex:10603-10748: `%F` "Equivalent to
// %Y-%m-%d" at :10660-10662, `%T` "Equivalent to %H:%M:%S" at :10746-
// 10748; `%FT%TZ` is `%FT%T` followed by a LITERAL 'Z' character, never
// the `%Z` zone-abbreviation specifier — the well-known ISO-8601 "Zulu"
// UTC-designator suffix, decidable the same way the other three are),
// and `value`'s own static type is `std::chrono::sys_days` or
// `std::chrono::year_month_day` (`%F` — [time.cal.ymd]'s own
// `operator<<`, time.tex:6758-6774, states its \effects directly as
// `format("{:%F}", ymd)`) or a `sys_time<Duration>` whose Duration is
// `std::chrono::days` or exactly `std::chrono::seconds` (`%T`/`%FT%T`/
// `%FT%TZ` — [time.format]'s own "time of day" reading, time.tex:10598-
// 10601, makes a days-precision instant's own time-of-day exactly
// midnight, so `sys_days` fits here too; the SECONDS-precision
// restriction beyond `days` excludes `%S`'s own sub-second
// variable-width case, [time.format.spec] :10731-10741: "If the
// precision of the input cannot be exactly represented with seconds,
// then the format is a decimal floating-point number...", a DIFFERENT
// grammar this unit does not attempt).
//
// The compiled grammar mirrors iso_datetime_window.go's own
// isoDateSource/isoTimeSource verbatim (the same calendar-valid,
// leap-year-aware date grammar and [01]\d|2[0-3] hour / [0-5]\d minute /
// [0-5]\d second time grammar zod's default z.iso.datetime/date/time
// already compile to), built through StringSets.cpp's own wire
// primitives duplicated here (this unit does not depend on that file,
// the same "duplicate the small helper" posture StringMethodWindows.cpp
// already states) — but over str.1's own byte alphabet, since a
// std::format RESULT is a std::string, not a JS string.
//
// SCOPE GATE: a std::format(fmt, value) call is not even COLLECTED
// (never reaches recognizedFormatSpec/argumentGranularity at all)
// unless fmt's own literal text contains a %-conversion specifier
// AND value's own static type is a std::chrono record. A plain
// std::format call outside those two conditions — fill/align-only
// specs ("{:0>4}"), bare replacement fields ("{}-{}"), any
// std::string/numeric value argument — is PLAIN STRING FORMATTING,
// not this unit's concern at all: [format.string.std]'s own
// std-format-spec grammar (fill-and-align, width, precision, type)
// is a DIFFERENT grammar from [time.format.spec]'s own
// chrono-format-spec (time.tex:10493-10507's own
// `conversion-spec ::= '%' [modifier] type` production), so a format
// string with no `%` at all can never BE one of this unit's four
// recognized forms, and a non-chrono value argument can never BE one
// of its recognized granularities either — reporting
// iso-format-spec-not-modeled on either shape would be reporting on
// a call this unit was never asked about, not a genuine decline.
// Skipping here is scope silence: the row's actual designated
// judgment (a downstream rfl::Pattern/Size sink reading the
// std::string result through DeclaredJudgment's own containment
// check) runs independently either way, over whatever set the
// STRING mechanism (not this one) determines for that call's result.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_ISODATETIMEOUTPUT_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_ISODATETIMEOUTPUT_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per `std::format(fmt, value)`
/// call THIS UNIT'S OWN SCOPE covers (fmt's literal text contains a
/// %-conversion specifier AND value's static type is a std::chrono
/// record — this file's own SCOPE GATE note above) that it then
/// DECLINES to read — a format string that is not exactly one of the
/// four supported forms ("undetermined: iso-format-spec-not-modeled"),
/// or a `value` whose static type does not fit the format string's own
/// required granularity ("undetermined:
/// iso-format-argument-type-not-modeled"). A std::format call outside
/// this unit's own scope (plain string/numeric formatting with no
/// %-conversion specifier, or a non-chrono value argument) is never
/// reported on at all — not collected, not declined, silent by scope,
/// never a hidden undetermined. Loc is the call's own getBeginLoc().
///
/// A recognized, supported call emits NO diagnostic. The determined
/// fact this unit records is TWO-FOLD, through the ONE sink this lane's
/// scope permits touching (RefinedWindows.h's existing recordRefinedWindow
/// — a new sequence-sorted sink alongside it would need RefinedWindows.cpp
/// changes outside this lane's edit scope, so this unit does not add
/// one):
///
///  - the result's EXACT length window, which the compiled grammar's own
///    fixed arity makes a singleton regardless of the input value:
///    [10, 10] for `%F` (`YYYY-MM-DD`, %Y's own 4-digit floor plus two
///    2-digit fields and two dashes — a LEAP year's %Y can exceed 4
///    digits per [time.format.spec], so this is a floor, not a true
///    upper bound, for a year outside [0000,9999]; every fixture row
///    this unit is measured against stays inside that range), [8, 8]
///    for `%T` (`HH:MM:SS`), [19, 19] for `%FT%T`, [20, 20] for
///    `%FT%TZ` (`%FT%T`'s own 19 bytes plus the trailing literal 'Z').
///  - the COMPILED GRAMMAR TEXT itself (the same ECMAScript-syntax
///    source string StringSets.cpp's own formatGrammar compiles,
///    mirroring iso_datetime_window.go's isoDateSource/isoTimeSource
///    verbatim), carried in RefinedWindow's own Sort field rather than
///    a numeric window — the same "a naming fact beside a window"
///    convention StringMethodWindows.cpp's "std::string::npos"/"char8_t"
///    Sort values already use — so a downstream rfl::Pattern/Size sink
///    reading this position's Sort text has the exact pattern source to
///    compile and ask seq-subset against, even though this unit's own
///    sink cannot carry a full set wire.
void checkIsoDatetimeOutput(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_ISODATETIMEOUTPUT_H
