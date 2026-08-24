//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// cpp-pins.md str.1's regex/pattern half: kernel-decided MEMBERSHIP of a
// literal std::string against a literal-pattern std::regex, the sibling
// question to StringIndexBounds.cpp's element-window/element-value axis
// (str.1's alphabet ruling — a std::string's element is a byte, per-target
// signed or [0,255] — is read there and reused here unchanged: the wire
// this unit builds is a sequence over that SAME byte window, never over
// Unicode code points the way refined-ts-go's regex_compiler.go builds for
// JS strings).
//
// Recognized shape: `std::regex_match(receiver, std::regex(pattern))`
// where BOTH receiver and pattern are locals initialized directly from a
// StringLiteral — mirrors StringIndexBounds.cpp's own literalInitializer
// discipline (a local's own declared value, never a parameter or a call
// result). `[re.alg.match]` (specifications/cpp/source/text.tex:11776-
// 11821) states regex_match considers "only potential matches that match
// the entire character sequence" — the two-sided-anchored case
// refined-ts-go's FormatGrammar already spells for `^...$`, so this unit's
// wire never pads with the "any bytes" Kleene star FormatGrammar adds for
// an unanchored side.
//
// The compiled question is asked through KernelSeam's existing
// `kernel_member` symbol (KernelSeam.h, the SAME two-argument ask
// EnumeratorSet.cpp already uses for a different set/tuple pair): the
// pattern's compiled RefinedSet wire as the set argument, the receiver's
// own byte tuple (one {"num":B,"exp":0} entry per StringLiteral byte) as
// the tuple argument. `decodeTuple` (boundary/decode_sets.lean:87) reads
// exactly this array-of-numbers shape for the second argument — the same
// wire EnumeratorSet.cpp's tupleWireOf spells for a one-element tuple,
// generalized here to N elements.
//
// SCOPE: the regex GRAMMAR compiler below is a byte-alphabet port of
// refined-ts-go's regex_compiler.go, narrowed to the subset a literal
// ECMAScript-syntax std::regex pattern can state in ASCII (character
// classes, escapes \d\D\w\W\s\S\n\t\r, literals, alternation,
// concatenation, `*`/`+`/`?`/`{m,n}` quantifiers, non-capturing
// `(?:...)` groups, anchors at either end) — case-insensitive folding,
// astral-plane/Unicode-property escapes, and lookaround are NOT read
// (std::regex's own ECMAScript grammar has no `u`/`v` flag akin to JS's,
// and a byte alphabet has no cased characters above ASCII to fold), and
// an unsupported pattern shape is a named decline, never a guess.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGSETS_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGSETS_H

#include "clang/AST/Expr.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <string>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// The result of compiling a pattern's supported subset: either the wire
/// literal for the RefinedSet the pattern denotes, or a decline message
/// naming the unsupported construct — the public twin of this file's own
/// file-local GrammarResult, exposed so DeclaredJudgment.cpp can compile a
/// `rfl::Pattern`/ISO-datetime regex source the same way checkStringSets
/// compiles a `std::regex` pattern, without duplicating RegexReader.
struct StringGrammarResult {
  std::string Wire;
  std::string DeclineMessage;
  bool Ok = false;
};

/// Compiles Pattern (an ECMAScript-syntax regex source, ANCHORED at both
/// ends by the caller before this is called — this function honors
/// literal `^`/`$` when present but does not add them) to the RefinedSet
/// wire it denotes over the byte alphabet str.1 rules for plain
/// std::string/char (never Unicode code points) — the same compiler
/// checkStringSets uses for a `std::regex_match` pattern argument, reused
/// here so DeclaredJudgment.cpp's rfl::Pattern/ISO-datetime rows read one
/// grammar compiler rather than a second copy.
StringGrammarResult compileStringGrammar(llvm::StringRef Pattern);

/// The byte tuple wire for Literal's own bytes — decodeTuple's own
/// array-of-{num,exp} shape (boundary/decode_sets.lean:87), one
/// {"num":B,"exp":0} entry per StringLiteral byte. Exposed for
/// DeclaredJudgment.cpp's own construction-site literal-membership asks
/// (kernel_member against a compiled Pattern/Literal set), the same wire
/// checkStringSets already builds for its own regex_match receiver.
std::string stringLiteralByteTupleWire(const clang::StringLiteral &Literal);

/// Report(Loc, Message) is called once per recognized
/// `std::regex_match(receiver, std::regex(pattern))` call whose receiver
/// and pattern are both locals initialized directly from a StringLiteral.
/// Loc is the call expression's own getBeginLoc().
///
/// Four outcomes, the same determined-or-undetermined discipline every
/// other refined/ unit carries:
///
///  - the pattern's grammar is outside this unit's supported subset:
///    "undetermined: regex-pattern-not-modeled" naming the refused
///    construct (FormatGrammar's own UnsupportedPattern message,
///    relayed verbatim).
///  - no live kernel seam, or the seam does not answer:
///    "undetermined: the kernel seam did not answer ...".
///  - the seam confirms the receiver's byte tuple IS a member of the
///    compiled pattern set: silent (recordRefinedWindow is not called
///    here — a regex_match call is a bool-valued EXPRESSION, not a
///    declared local carrying a window of its own; the determined fact
///    is the call's own truth value, which this unit states by staying
///    quiet exactly where GuardedDivide.cpp's confirmed-disjoint path
///    stays quiet).
///  - the seam confirms non-membership: "undetermined:
///    regex-match-not-confirmed" (the literal receiver is provably NOT
///    matched by the literal pattern — a decided fact about a constant
///    expression, not an open question the way an unguarded parameter
///    index is; still routed through Report rather than a silent true
///    because regex_match's boolean RESULT, not merely its definedness,
///    is the value a caller would read, and this unit does not yet
///    thread "the call evaluates to the constant `false`" back to a
///    window the way StringIndexBounds.cpp's Path 3 exact-value read
///    does for `s[5]`).
void checkStringSets(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_STRINGSETS_H
