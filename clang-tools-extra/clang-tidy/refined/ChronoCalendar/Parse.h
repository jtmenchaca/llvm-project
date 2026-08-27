//
// date.5/date.6: ISO-subset format expansion/scanning and literal
// format / istringstream-source peels for parse/from_stream sites.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_PARSE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_CHRONOCALENDAR_PARSE_H

#include "llvm/ADT/StringRef.h"
#include <cstdint>
#include <optional>
#include <string>

namespace clang {
class Expr;
} // namespace clang

namespace clang::tidy::refined {
namespace chrono_calendar {

/// One outcome of scanning a literal format string against a literal
/// source string per [time.parse.spec]'s ISO subset:
///  - Ok: every field this format names was read; HasYear/HasMonth/
///    HasDay are set only when %Y/%m/%d actually appeared (an
///    all-time-of-day format like plain %T leaves them false, which
///    the caller treats as "no date fields to validate" rather than a
///    false year-0 result).
///  - a NON-ISO-SUBSET flag was found: UnsupportedFlagChar names it,
///    for the "parse-flag-<x>-not-transcribed" verdict.
///  - the literal source does not match the literal format's own
///    shape (too few digits, an unexpected literal character, or
///    trailing unconsumed input) — [time.parse]p"failure" ("If the
///    from_stream overload fails to parse everything specified by the
///    format string... setstate(ios_base::failbit) is called"): this
///    is read by the caller as [time.parse]'s OWN failbit clause,
///    reported as a decided fire ("parse-fails-invalid-calendar-date"
///    is only for a well-FORMED but invalid CALENDAR value; a
///    mismatched literal shape is a distinct, equally decided,
///    "parse-fails-format-mismatch").
enum class ParseOutcome { Ok, UnsupportedFlag, FormatMismatch };

struct ParseResult {
  ParseOutcome Outcome = ParseOutcome::FormatMismatch;
  char UnsupportedFlagChar = 0;
  bool HasYear = false, HasMonth = false, HasDay = false;
  int64_t Year = 0, Month = 0, Day = 0;
};

/// Expands `%F` to `%Y-%m-%d` and `%T` to `%H:%M:%S`
/// ([time.parse.spec]p"%F": "Equivalent to %Y-%m-%d"; p"%T":
/// "Equivalent to %H:%M:%S") — both are pure textual substitutions
/// per the spec's own wording, applied before flag-by-flag scanning
/// so %F/%T need no separate parsing path from their expansions.
std::string expandIsoAliasFlags(llvm::StringRef Fmt);

/// Scans Format (already expanded past %F/%T) against Source, flag by
/// flag and literal character by literal character, per
/// [time.parse]p"All characters in the format string that are not
/// represented in [time.parse.spec], except for whitespace, are
/// parsed unchanged from the stream" (a literal `-`/`:` in the format
/// must match the same character in Source) and
/// [time.parse]p"failure" (anything left over, on either side, once
/// scanning ends is a failed parse). Every `%`-flag encountered is
/// checked against IsoSubsetFlags first — an unrecognized one stops
/// the scan immediately and reports it by name, since this walk
/// cannot claim ANY verdict past a flag whose semantics it has not
/// transcribed.
ParseResult scanIsoSubsetFormat(llvm::StringRef Format, llvm::StringRef Source);

/// One recognized `std::chrono::parse`/`from_stream` call site, plus
/// whatever this walk could read of its FORMAT string and its
/// stream's SOURCE string, each independently:
///  - FormatStr / SourceStr set: both are compile-time StringLiteral
///    text — the fully decidable shape [time.parse]'s own from_stream
///    effects clause reduces to a pure string-parse-then-validate.
///  - FormatStr set, SourceStr empty, SourceIsLiteral false: the
///    format is a literal but the stream's own source could not be
///    traced to a literal-initialized istringstream — the genuinely
///    runtime remainder ("parse-source-not-literal").
///  - FormatStr empty: the format string itself is not a compile-time
///    literal (a runtime-built or parameter format) — outside this
///    unit's recognized shape entirely (not reported at all, the same
///    "no invention past what the AST states" discipline
///    literalInitializer, StringIndexBounds.cpp, already takes: a
///    non-literal format was never something this walk could read
///    flags from, format or no format).
/// FailureObserved is set when the program READS BACK the stream's own
/// failure state after this parse — `in.fail()`, `!in`, `in.good()`,
/// `in.rdstate()`. [time.parse]p"failure" makes a mismatched parse call
/// `setstate(ios_base::failbit)`, and [ios.base] supplies exactly those
/// observers for asking about it, so a program that checks one is using
/// the interface as specified rather than harboring a defect — the same
/// reading LiteralYmd's own ValidityObserved takes for a `.ok()` read
/// back on an out-of-range calendar construction.
struct ParseCallFound {
  const clang::Expr *Expr;
  std::string FormatStr;
  std::string SourceStr;
  bool SourceIsLiteral = false;
  const clang::Expr *StreamExpr = nullptr;
  bool FailureObserved = false;
  /// The format string that PRODUCED this stream's text, when the
  /// source is a std::format result rather than a literal — see
  /// formatProducedStreamSource below. Empty for every other source.
  std::string ProducingFormatStr;
};

/// The NTCTS format string a `parse`/`from_stream` call's own `fmt`
/// argument names, when it is a compile-time StringLiteral (`"%F"`,
/// `"%Y-%m-%d"`, ...) — [time.parse]p"parse"'s own $F$ definition
/// ("Let $F$ be fmt... " / "fmt.c_str()") reads the format argument as
/// a NTCTS either way. Measured (pnpm cpp:ast:dump ...
/// parse_valid_iso_date_string): a bare `const char*` literal argument
/// (this fixture's own `parse("%F", ...)` shape) decays through a
/// plain `ImplicitCastExpr<ArrayToPointerDecay>` straight to the
/// StringLiteral, with no class-typed conversion in between — but a
/// std::string-typed format argument would carry the SAME
/// MaterializeTemporaryExpr/CXXBindTemporaryExpr wrapping this unit's
/// istringstream-source peel needed, so this reuses
/// stringLiteralThroughConversion rather than a second, narrower
/// hand-rolled peel.
std::optional<std::string> literalFormatString(const clang::Expr *E);

/// Peels a stream expression (the `is` an `operator>>`'s LHS names, or
/// `from_stream`'s first argument) down to a `VarDecl` and reads that
/// VarDecl's OWN initializer for a compile-time StringLiteral source.
/// Measured shape (pnpm cpp:ast:dump ... parse_valid_iso_date_string)
/// for `std::istringstream in{"2023-06-15"};`: the VarDecl's init is
/// `ExprWithCleanups -> CXXConstructExpr('std::istringstream', 'void
/// (string_type&&, ios_base::openmode)')` — TWO constructor arguments
/// (the string, and a DEFAULTED openmode CXXDefaultArgExpr), not one;
/// the first argument is itself the std::string conversion
/// stringLiteralThroughConversion peels. `std::istringstream
/// in("2023-06-15");` (direct-init spelling) lowers to the identical
/// shape. Declines (returns nullopt) for anything else: a parameter
/// stream, a stream built from a non-literal std::string, a stream
/// reused after a prior write — none of those are a value this walk
/// can read without inventing one, the same "no invention past what
/// the AST states" discipline literalInitializer itself takes.
std::optional<std::string> literalStreamSource(const clang::Expr *StreamExpr);

/// The chrono FORMAT STRING that PRODUCED the text this stream was
/// built from, when the istringstream's own source is a
/// `std::format(...)` result rather than a string literal —
/// `std::string text = std::format("{:%FT%TZ}", original);
/// std::istringstream in{text};` (A6.edge.json's round-trip shape).
///
/// This is the second way a parse site is fully decidable, and it needs
/// no literal text at all. [time.format.spec]'s conversion specifiers
/// state exactly what characters a format emits, and
/// [time.parse.spec]'s state exactly what characters the matching flag
/// consumes; %F emits/consumes %Y-%m-%d, %T emits/consumes %H:%M:%S,
/// and every non-flag character passes through and is parsed unchanged
/// ([time.parse]p"All characters in the format string that are not
/// represented in [time.parse.spec], except for whitespace, are parsed
/// unchanged from the stream"). So when the SAME format string both
/// produced the text and consumes it, the scan matches by construction:
/// the parse reads back every field the format wrote, in the order it
/// wrote them, with nothing left over on either side — [time.parse]'s
/// own failbit clause cannot fire.
///
/// Returns the format string so the caller can check it against the
/// parse's own; std::nullopt for every other source shape.
std::optional<std::string>
formatProducedStreamSource(const clang::Expr *StreamExpr);

/// The chrono-format spec inside a std::format format string —
/// `"{:%FT%TZ}"` gives `"%FT%TZ"`, the exact text a matching
/// std::chrono::parse would be handed.
///
/// [format.string.general] gives a replacement field as
/// `{` arg-id(opt) (`:` format-spec)(opt) `}`, and [time.format]'s own
/// chrono-format-spec is that format-spec for a chrono argument. This
/// reads exactly the ONE-replacement-field, no-arg-id shape — a format
/// string that is nothing but `{:` spec `}` — since anything else emits
/// surrounding text the parse would then have to consume, which is a
/// different question from whether the two specs agree.
///
/// Returns the empty string for every other shape, which no parse
/// format string ever equals (a parse format naming no flags at all
/// consumes nothing and is not a shape this unit reads), so a caller
/// comparing against a real format string never matches by accident.
std::string chronoSpecOfFormatString(llvm::StringRef FormatText);

} // namespace chrono_calendar
} // namespace clang::tidy::refined

#endif
