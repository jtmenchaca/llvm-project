//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The language-surface unit: C++'s own answer to SYNTAX-COVERAGE.md
// §S's "language-specific surface" row — JSX for TypeScript, `match`
// patterns for Python, and here, the three constructs with NO twin in
// either host language: function templates ([temp], templates.tex line
// 2), `constexpr`/`consteval` functions ([dcl.constexpr],
// declarations.tex line 884), and `concepts` used as a template
// parameter constraint ([concepts.lang], concepts.tex line 290 —
// `std::integral`/`std::floating_point` and friends).
//
// RECOGNITION IS SILENT, for all three constructs, at the TU-level
// declaration site. A recognition with no verdict attached is not a
// finding — this was the constexpr/consteval ruling first
// (isConstexprOrConsteval is a plain query, never a Report() call),
// and the SAME ruling now covers function-template and
// concept-constrained-parameter recognition too: reporting either as
// a diagnostic on every template/concept-constrained declaration put
// an unheld fire on every one of them in every fixture in the corpus
// (u-dates.cpp's own template stand-ins included), not only the rows
// this unit's own fixture intended. checkLanguageSurface below is
// therefore a pure TraverseDecl walk with NO Report calls at all —
// kept as a function (rather than deleted outright) so a caller that
// wants the plain fact of "does this TU declare any function
// templates" still has a query to call, the same shape
// isConstexprOrConsteval already takes.
//
// THE NAMED REMAINDER MOVES TO THE CALL SITE. A template's own body is
// INSTANTIATION-DEPENDENT — its parameter's type is a template type
// parameter, not a concrete sort, until some call site instantiates it
// — but that fact is only OWED as a diagnostic where a VALUE is
// actually asked for: a call whose result is CONSUMED (flows to a
// sink — a VarDecl initializer, a return, a sub-expression of a larger
// consumed expression), not a call written as its own discarded-value
// statement ([expr.context]'s own rule — `identity(5);` alone throws
// the result away, so no window claim was ever at stake there).
// checkTemplateInstantiationCalls reads exactly this, AT THE CALL, never
// at the template's own declaration — but a consumed call to a template
// instantiation is not thereby undetermined outright: Call->getDirectCallee()
// for a template call resolves to the INSTANTIATION, whose parameter and
// return types are already substituted to a concrete sort, so a callee
// whose instantiated body is CallResultWindow.h's own recognized single-
// return shape (`template<class T> T identity(T x) { return x; }`
// instantiated at a concrete integer T, e.g.) is already read by that
// unit's own exported callResultWindowOf — the SAME reader
// DeclaredJudgment.cpp's own construction-site ladder calls for the
// identical call. checkTemplateInstantiationCalls tries that reader (and,
// before it, the same fixed-width-signed-integer return-type gate
// CallResultWindow.cpp's own isJudgeableCallee applies, so a non-integer-
// returning instantiation — the A6.* std::istream& parse-stand-in chain,
// e.g. — is never even asked) FIRST, and reports "undetermined:
// template-instantiation-not-read" only for the remainder: a consumed
// call to an integer-returning instantiation whose own body
// callResultWindowOf cannot summarize.
//
// A `constexpr`/`consteval` function's body, by contrast, IS a
// concrete function (no template parameters) — recognizing the
// specifier is likewise a silent query (isConstexprOrConsteval), and
// the body itself is read by every other refined/ unit exactly as an
// ordinary function's would be; `consteval` additionally guarantees
// every call is evaluated at compile time ([dcl.constexpr]'s own
// text), a fact this unit can answer but does not yet fold into any
// other unit's own arithmetic.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_LANGUAGESURFACE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_LANGUAGESURFACE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
class TranslationUnitDecl;
} // namespace clang

namespace clang::tidy::refined {

/// True when FD is declared constexpr or consteval
/// (FunctionDecl::isConstexpr()/isConsteval()) — a plain query, no
/// diagnostic. See this header's own file comment for why recognition
/// carries no Report call.
bool isConstexprOrConsteval(const clang::FunctionDecl &FD);

/// A pure recognition walk over TU — NO Report call is ever made. Kept
/// as a callable pass (rather than removed) so a caller that wants to
/// know "does this TU declare any function templates" still has
/// something to call; the actual named remainder for a template's own
/// uninstantiated body lives at checkTemplateInstantiationCalls below,
/// not here. See this header's own file comment for the full ruling.
void checkLanguageSurface(
    const clang::TranslationUnitDecl *TU,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// Report(Loc, Message) is called once per CallExpr, inside Function's
/// own body, whose direct callee is a function-template instantiation
/// AND whose own result is CONSUMED (flows to a sink — a VarDecl
/// initializer, a return, or a sub-expression of a larger consumed
/// expression) rather than written as its own discarded-value
/// statement, PROVIDED this axis is the true remainder for that call.
/// Loc is the call's own getBeginLoc(). Message is "undetermined:
/// template-instantiation-not-read (the call's own result flows to a
/// sink, but the template body's own parameter types are template type
/// parameters, not a concrete sort any other unit can read)". A call
/// whose result is discarded (`identity(5);` alone, per [expr.context]'s
/// own discarded-value-expression rule) is not reported at all — no
/// value was ever asked for, so no remainder is owed. Two further
/// silences, both checked before Report: (1) the callee's INSTANTIATED
/// return type (Call->getDirectCallee() resolves to the instantiation,
/// whose parameter/return types are already substituted to a concrete
/// sort) is read against the same fixed-width-signed-integer gate
/// CallResultWindow.cpp's own isJudgeableCallee applies — a callee
/// returning anything else (void, a reference, a class type — the A6.*
/// std::istream& parse-stand-in chain, e.g.) is never a construct any
/// refined/ unit asks a window of, so no diagnostic is owed from this
/// axis either; (2) CallResultWindow.h's own exported callResultWindowOf
/// is tried directly on Call — an instantiated single-return,
/// parameter/literal-only body (`template<class T> T identity(T x) {
/// return x; }` instantiated at a concrete integer T, e.g.) is already
/// read by that reader (the SAME one DeclaredJudgment.cpp's own
/// construction-site ladder calls), so this axis reports nothing when it
/// succeeds — only a call whose instantiated body callResultWindowOf
/// itself cannot summarize keeps this axis's own named remainder.
void checkTemplateInstantiationCalls(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_LANGUAGESURFACE_H
