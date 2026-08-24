//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The lambda-capture-window unit: the read p2-surface-b.cpp's own
// §I row named as a decline (lambda-capture-not-modeled) before this
// unit existed — a captured local's own window is a value to read at
// the capture site, the same "each key wears what its value means"
// shape AggregateMemberShape.cpp already reads for an aggregate
// member's own initializer, applied here to
// [expr.prim.lambda.capture]'s own capture list (expressions.tex line
// 2701) instead of a brace-init-list.
//
// [expr.prim.lambda.capture]'s own text: a BY-VALUE capture (`[age]`,
// LambdaCaptureKind::LCK_ByCopy) copies the enclosing scope's own
// variable into the closure type's own unnamed data member AT THE
// POINT OF THE LAMBDA EXPRESSION — the captured member's own value is
// therefore exactly the captured local's own window AT THE CAPTURE
// SITE, read through WindowNarrowing.h's localVarWindowAtUse the same
// way AggregateMemberShape.cpp's own DeclRefExpr member read already
// calls it (the SAME reader, a different call site: the capture's own
// getLocation() stands in for the aggregate member's own initializer
// location).
//
// A BY-REFERENCE capture (`[&age]`, LCK_ByRef) binds a reference to the
// SAME storage, not a copy — its own value can change between the
// capture and any later read inside the closure's body if anything
// (the enclosing scope, another call, another thread) mutates the
// referent. This unit reads a by-reference capture the same way ONLY
// when the closure's OWN body never reassigns/compound-assigns the
// captured local — a read-only reference is an alias to a value that
// does not change across the lambda's own call, so
// localVarWindowAtUse's window at the capture site is still sound to
// read through. A by-reference capture MUTATED anywhere in the
// closure's own body (an assignment or compound assignment whose LHS
// names the captured local) is the one genuine refusal this unit
// names: lambda-byref-capture-mutated-not-derived — the captured
// value's own window after that mutation is not derivable from the
// capture site's own window at all.
//
// `[this]`/`[*this]` captures and captures of a VLA type
// (LCK_This/LCK_StarThis/LCK_VLAType) are outside this unit's own
// collection scope entirely — not reported at all, the same
// "not this unit's construct" carve-out NullDereference.cpp's own
// `this`-rooted exclusion takes. An init-capture (`[age = seed + 1]`)
// is likewise not read: its own initializing expression is not simply
// a captured local's window, and this unit's floor is the plain
// capture-by-name shape only.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_LAMBDACAPTUREWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_LAMBDACAPTUREWINDOW_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per by-reference capture
/// (LCK_ByRef) this unit finds MUTATED inside its own lambda's body.
/// Loc is the capture's own getLocation(). Emits no diagnostic (the
/// determined path, recorded into RefinedWindows.h's sink) for a
/// by-value capture of a fixed-width signed integer local whose own
/// window localVarWindowAtUse derives at the capture site, or for a
/// by-reference capture of such a local that the closure's own body
/// never mutates (the alias is sound to read the same way). Message is
/// "undetermined: lambda-byref-capture-mutated-not-derived (<name> is
/// captured by reference and reassigned inside the closure's own
/// body)" for a mutated by-reference capture. A capture whose window
/// localVarWindowAtUse itself declines (see that function's own doc
/// comment for its named declines), a capture of `this`/`*this`/a VLA
/// type, or an init-capture, is not collected as a site at all — no
/// diagnostic of any kind is owed, the same "not this unit's
/// construct" posture NullDereference.cpp's `this`-rooted exclusion
/// takes.
void checkLambdaCaptureWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_LAMBDACAPTUREWINDOW_H
