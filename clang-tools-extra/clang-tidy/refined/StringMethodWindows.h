//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// cpp-pins.md string.2's twin: std::string method surfaces that derive a
// window or an exact value WITHOUT a kernel ask, extending
// StringIndexBounds.cpp's own length/element axis (`.size()`, `s[i]`,
// `s.at(i)`) to two more [string.classes] members read on a
// literal-initialized receiver — `substr` and the six `find`-family
// members ([string.find]).
//
//   - `substr(pos, n)` on a literal-initialized receiver, with a
//     compile-time-constant `pos`: [string.substr]'s own \effects clause
//     is `return basic_string(*this, pos, n);` — the sub-object
//     constructor's own length is `min(n, size() - pos)`
//     ([string.cons]'s substring-constructor rule) — a DERIVED window
//     [0, min(n, Length-pos)], recorded via recordRefinedWindow the same
//     no-diagnostic-on-success way StringIndexBounds.cpp's Path 1
//     records an index's own narrowed window. `pos > size()` is
//     `\throws length_error` per [string.substr] — outside this row's
//     scope; only a `pos` provably `<= length` (a literal `pos`, checked
//     locally) is read.
//
//   - `find`/`rfind`/`find_first_of`/`find_last_of`/`find_first_not_of`/
//     `find_last_not_of` on a literal-initialized receiver, with a
//     LITERAL `needle` argument (a StringLiteral, or a single char
//     literal) and a compile-time-constant `pos`: both operands are
//     compile-time constants, so the SAME "a fully-known construction
//     never gets a deferred or silent answer" discipline
//     StringIndexBounds.cpp's Path 3 states applies here too — the
//     result is computed directly (an ordinary byte-sequence search over
//     the two literals' own bytes) and recorded as the EXACT singleton
//     value (the found index, or `npos`), never a window.
//
// No kernel seam is asked by either row: substr's window is a plain
// arithmetic derivation over two already-known lengths (the same
// posture concatenated_length's designed row in i-strings.cpp states for
// `a.size() + b.size()`), and a fully-constant find is decided by direct
// computation, not by any set-membership question the kernel machinery
// answers.
//
// A THIRD, unrelated pair of rows shares this file because both read a
// per-TU PREMISE the same shape FloatPremise.cpp's is_iec559 read takes,
// applied to `<cctype>`'s free functions `std::toupper(int)`/
// `std::tolower(int)` ([cctype.syn], specifications/cpp/source/
// text.tex:13014-13053, "The contents and meaning of the header <cctype>
// are the same as the C standard library header ctype.h" — \xrefc{7.4}).
// The C standard's own tolower/toupper clauses (specifications/c/
// n1256.txt:8060-8095, [7.4.2.1]/[7.4.2.2]) state the case-mapping is
// "as specified by the current locale" — a locale premise, exactly as
// open as fp.1's IEEE premise is absent a toolchain read. The premise
// this unit reads: `locale::global` ([locale.global], text.tex:1124-
// 1156) is, per its own \remarks, "No library function other than
// locale::global() affects the value returned by locale()" — and
// `locale::classic()` ([locale.classic], text.tex:1158-1175) states
// classic() "implements the classic C locale semantics." Absent any
// call to `std::locale::global` or `std::setlocale` anywhere in the
// enclosing TRANSLATION UNIT (the premise is TU-wide, not per-call —
// no function-local guard can exclude a call made from a DIFFERENT
// function earlier in program order, so this unit reads the whole TU
// rather than a dominating-guard shape), the C locale premise HOLDS,
// and toupper/tolower's own case map is the C standard's basic
// execution character set mapping (n1256.txt:1130-1144, "the 26
// uppercase letters of the Latin alphabet" — ASCII A-Z/a-z under the
// C locale) — DERIVED EXACTLY: toupper(c) is c-0x20 for c in [0x41,
// 0x5A] (a-z's own uppercase range) mapped the other way, tolower(c)
// is c+0x20 for c in [0x41,0x5A], and IDENTITY (the argument returned
// unchanged, per both C clauses' own \returns) for every other byte —
// over str.1's own byte window, never a Unicode case fold. A call to
// `std::locale::global`/`std::setlocale` ANYWHERE in the TU refuses
// the premise for EVERY toupper/tolower call in that TU (the same
// TU-wide refusal shape checkBandPremises' fast-math read takes for
// fp.1, generalized from a compiler flag to a runtime call), reported
// as "locale-premise-refused (std::locale::global called)".
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGMETHODWINDOWS_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGMETHODWINDOWS_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per recognized method call this
/// unit determines is OUT OF RANGE:
///
///  - `substr(pos, n)` whose literal `pos` exceeds the literal receiver's
///    own length: Loc is the call's own getBeginLoc(); Message is
///    "out-of-bounds-string-index: constant substr position ... is
///    outside the literal receiver's constant length ..." — a decided
///    defect (both are compile-time constants), never "undetermined:".
///
/// Every other recognized, fully-determined call (an in-range substr, or
/// any recognized find-family call — a find-family result is always
/// in-range BY CONSTRUCTION, since it is either a real match position or
/// the `npos` sentinel, never an out-of-bounds claim) emits no
/// diagnostic on this Report channel; the determined window/value is
/// instead recorded via recordRefinedWindow (RefinedWindows.h), the same
/// no-diagnostic-on-success path StringIndexBounds.cpp's own determined
/// rows take. A receiver or argument this unit cannot read down to a
/// compile-time constant (a parameter, a call result, ...) is simply not
/// collected — silently outside this unit's recognized shapes, the same
/// "declines rather than approximates" posture regexPatternLiteral takes
/// in StringSets.cpp.
void checkStringMethodWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// Report(Loc, Message) is called once per recognized `std::toupper(c)`/
/// `std::tolower(c)` call:
///
///  - the enclosing TU contains a call to `std::locale::global` or
///    `::setlocale`/`std::setlocale` (anywhere — before or after this
///    call site in program order, since the premise is a whole-program
///    runtime fact this AST-only walk cannot order against the call it
///    guards): "undetermined: locale-premise-refused (std::locale::global
///    called)" (naming setlocale by the same message when THAT is the
///    call found, with its own callee name substituted).
///  - otherwise (the C-locale premise holds): no diagnostic; the exact
///    result is instead recorded via recordRefinedWindow —
///    `SignedWindow{Value, Value}` when the argument is itself a
///    compile-time-constant `char`/int literal (both the input byte and
///    the case-mapped output are known outright), or, for a non-constant
///    argument (a parameter, a byte read off a guarded string index),
///    the DERIVED case-mapped WINDOW: toupper/tolower's own case-map is
///    monotonic on each of the three pieces the byte window splits into
///    (below 'A'/'a', inside the 26-letter range, above 'Z'/'z') only
///    when the argument's OWN window sits entirely inside one such
///    piece — a window straddling a case boundary (e.g. an unconstrained
///    full char window) is recorded as the case-map's own WORST-CASE
///    reachable window (str.1's byte window, [0,255]/[-128,127]) rather
///    than guessed narrower, since toupper/tolower's range is not an
///    affine function of an arbitrary input window.
void checkToupperTolowerPremise(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGMETHODWINDOWS_H
