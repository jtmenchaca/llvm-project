//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The static-member-window unit: surface.e's own "statics" row —
// docs/product/src/data/surface.ts surface.e, "Classes and functions:
// members, accessors, statics, overloads, parameter shapes." [class.
// static.data] (specifications/cpp/source/classes.tex line 2706-2714):
// "there is one copy of the data member that is shared by all the
// objects of the class" — a static data member is not per-instance
// storage the way an ordinary field is, so its own value (when
// literal-initialized) is a single, TU-wide constant fact, the same
// shape a namespace-scope literal-initialized global would be, read
// through a class-qualified name instead of a plain one.
//
// RECOGNIZED SHAPE: a DeclRefExpr naming a static data member
// (VarDecl::isStaticDataMember()) of a fixed-width signed integer type
// — a non-integer static member is never collected at all, decided at
// COLLECTION time rather than read as a later refusal — whose own
// declaration (in-class, `static constexpr int32_t Cap = 100;`, or
// out-of-class, `int32_t Widget::Cap = 100;`) carries an
// integer-literal initializer. surface.e's own "overloads" and
// "parameter shapes" rows are covered by CallResultWindow.cpp: overload
// RESOLUTION happens in Sema before any refined/ check module's own AST
// walk runs (CallExpr::getDirectCallee() already returns the resolved
// overload, no re-derivation needed — the same "no new code owed"
// finding p-surface-d.cpp states for namespace-qualified names), and a
// DEFAULTED parameter is read through CXXDefaultArgExpr::getExpr()
// (CallResultWindow.cpp's own extension, this batch). An "accessor"
// method (a member function returning `this->field_`) is a named
// REMAINDER: reading it needs per-CONSTRUCTION-SITE field tracking
// (which instance's own field value reaches which accessor call), a
// wider shape than this unit or CallResultWindow.cpp's own single-
// return-over-parameters-and-literals floor attempts — named, not
// half-built.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_STATICMEMBERWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_STATICMEMBERWINDOW_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per DeclRefExpr inside
/// Function's body naming a static data member WHOSE DECLARED TYPE IS
/// A FIXED-WIDTH SIGNED INTEGER (a non-integer static member — a
/// std::string, a float, a class type, ... — is never even collected;
/// corpus-measured fix: that shape is silently outside this unit's own
/// recognized construct, never a refusal owed by this unit's own name),
/// but ONLY when this unit cannot derive the member's own window. Loc
/// is the DeclRefExpr's own getLocation(). Emits no diagnostic when the
/// member has an integer-literal initializer (in-class or out-of-class)
/// — the member's own singleton window is recorded via
/// recordRefinedWindow at the DeclRefExpr's own source range, the same
/// determined-fact, no-diagnostic-on-success shape every other unit in
/// this directory takes. Message names the blocking construct:
///   "static-member-initializer-not-derived" — the member has no
///   initializer this unit reads down to an integer literal (a call
///   result, a non-literal expression, or a declaration this unit
///   cannot find an initializer for at all — an out-of-class
///   definition not yet visited by this same TraverseDecl pass, e.g.).
void checkStaticMemberWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_STATICMEMBERWINDOW_H
