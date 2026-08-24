//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The call-result-window unit: surface.b's KindCallExpression row —
// docs/product/src/data/surface.ts surface.b, "calls, construction,
// access, ... ; result carries into the sink." TypeScript's twin is
// callSummarized/callOpaque (b-body-expressions.ts): a callee whose
// body the walk can read gets its result window derived from the
// arguments at THIS call site; an opaque/external callee's result is
// undetermined, named. FactExport.cpp already reads a callee's
// straight-line return window for the EXPORT path (writing a fact
// file about one designated entry function); this unit is the
// PROPAGATION twin — the same single-return-statement summarization,
// applied at an ordinary call SITE inside another function's body,
// substituting the call's own ARGUMENT windows for the callee's
// PARAMETER windows before reading the return.
//
// RECOGNIZED SHAPE: a CallExpr whose resolved callee (DirectCallee)
// has a body IN THIS TU consisting of exactly one top-level
// `return <expr>;` (mirrors FactExport.cpp's own "straight-line,
// single/joined return" floor, narrowed further to ONE return
// statement — a multi-return callee is a wider shape this unit does
// not yet fold, since joining sight-unseen call-site windows across
// multiple summarized returns is not attempted here). Every callee
// PARAMETER must be a fixed-width signed integer (signedIntegerWindow
// accepts it); every ARGUMENT at the call site must itself be an
// integer literal, a signed ParmVarDecl, or a local VarDecl
// WindowNarrowing.h's localVarWindowAtUse can read — the same
// "read the parameter/local a set rides on" shape every other unit
// in this directory takes at its own construction sites. An OMITTED
// argument at a defaulted parameter position ([dcl.fct.default],
// declarations.tex — surface.e's own "parameter shapes" row) surfaces
// as a CXXDefaultArgExpr wrapping the parameter's own default
// expression; this unit reads THROUGH it to that default expression
// before applying the same literal/parameter/local read, so a
// literal-defaulted parameter (`int32_t grow(int32_t age = 18)`)
// determines exactly as an explicitly-supplied literal argument would.
// The callee's return expression is then read as a small expression tree over its
// OWN parameters and integer literals (a bare parameter; a `+`/`-`
// of a parameter and a literal or another parameter — mirroring
// Arithmetic.h's own arith.1 shape, restricted to the two operators
// this unit's own substitution needs) with each parameter replaced by
// the ARGUMENT's window from the call site (not the callee's own
// declared-type window) before Arithmetic.h's mathematicalSumWindow/
// mathematicalDifferenceWindow combine them.
//
// A callee with NO body in this TU (an external/opaque call —
// ExternalModule.h's own construct, left to that unit's naming), a
// body with more than one top-level return or any statement other
// than a single return, a parameter/argument shape this unit does not
// read, or a return expression wider than the bare-parameter/one-
// operator-application shape above, is undetermined, named per its
// own first blocking construct — never guessed or widened.
//
// COLLECTION GATE (corpus-measured fix): a refusal is owed only where
// a VALUE is asked of the call, never merely because the call exists.
// This unit visits CONSUMING constructs directly — a return's own
// operand, a declaration's own initializer, an arithmetic/comparison
// operand, an assignment's own RHS — rather than every CallExpr in the
// body; a void call used as a bare expression statement (`mu.Lock();`),
// a call whose result is discarded, or a call fed into a construct
// this unit does not itself visit (a constructor argument, another
// call's argument, a member-call receiver) is never collected at all,
// the same "not this unit's construct at all, so no site is recorded"
// floor NullDereference.cpp's own this-rooted exclusion takes. A
// collected call is further gated on its CALLEE's declared return type
// being a fixed-width signed integer (signedIntegerWindow accepts it)
// — a void return, or any sort this unit does not model (std::string,
// std::chrono::*, std::optional<T>, size_t, ...), is silently outside
// this unit's own recognized shapes; that construct is read (or
// declined) by whichever unit already owns it (StringMethodWindows.h,
// ChronoDurationWindow.h/ChronoInstant.h, OptionalNarrowing.h, ...),
// never re-judged here.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_CALLRESULTWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_CALLRESULTWINDOW_H

#include "clang/Basic/SourceLocation.h"
#include "WindowNarrowing.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <optional>

namespace clang {
class ASTContext;
class CallExpr;
class CompoundStmt;
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per CONSUMED CallExpr inside
/// Function's body (a return operand, a declaration's own initializer,
/// or an arithmetic/comparison/assignment operand — see this header's
/// own COLLECTION GATE section; a void call, a discarded result, or a
/// call fed into an unvisited construct is never collected at all)
/// whose resolved direct callee is a FunctionDecl WITH a body in this
/// TU (an external/no-body callee is ExternalModule.h's own construct
/// and is never reported here) AND whose declared return type is a
/// fixed-width signed integer (any other return sort — void,
/// std::string, std::chrono::*, std::optional<T>, ... — is silently
/// outside this unit's own recognized shapes, left to whichever unit
/// already owns that construct), but ONLY when this unit cannot derive
/// the call's own result window. Loc is the CallExpr's own
/// getBeginLoc(). Emits no diagnostic when the callee's body is
/// the single-return, parameter/literal-only shape this file's own
/// header comment states AND every argument at the call site reads a
/// window (an integer literal, a signed ParmVarDecl, or a local
/// VarDecl localVarWindowAtUse derives) — the call's own derived
/// result window is recorded via recordRefinedWindow at the CallExpr's
/// own source range, the same determined-fact, no-diagnostic-on-
/// success shape every other unit in this directory takes. Message
/// names the blocking construct:
///   "call-callee-body-not-single-return" — the callee's body is not
///   exactly one top-level `return <expr>;` (zero returns, more than
///   one, or a body with other top-level statements).
///   "call-callee-parameter-not-integer-window" — a callee parameter
///   is not a fixed-width signed integer type.
///   "call-argument-window-not-derived" — an argument at the call
///   site is not an integer literal, a signed ParmVarDecl, or a local
///   VarDecl localVarWindowAtUse can read.
///   "call-return-expression-not-summarized" — the callee's return
///   expression is wider than a bare parameter or one `+`/`-`
///   application of a parameter against a literal or another
///   parameter (a nested call, a loop-derived local, any other
///   operator).
void checkCallResultWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// The derivation half of this unit alone, exported for
/// DeclaredJudgment.cpp's construction-site ladder: the call's own
/// result window when the callee is a single-return in-TU body whose
/// return expression summarizes over this call site's argument windows
/// (this header's RECOGNIZED SHAPE), std::nullopt otherwise. No
/// diagnostic either way — naming stays with each consuming unit.
/// CallerBody may be null; a local-variable argument then declines.
std::optional<SignedWindow>
callResultWindowOf(clang::ASTContext &Context, const clang::CallExpr *Call,
                   const clang::CompoundStmt *CallerBody);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_CALLRESULTWINDOW_H
