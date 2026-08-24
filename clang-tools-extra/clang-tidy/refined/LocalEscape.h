//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The local-escape unit: a function returning the address of (or a
// reference to) its own automatic-storage local or parameter. Per
// specifications/cpp/source/basic.tex's [basic.stc.auto]
// (\rSec3[basic.stc.auto]{Automatic storage duration}, line 4449): "The
// storage for such variables lasts until the block in which they are
// created exits." A pointer or reference that designates that storage
// and is returned from the function names an object whose storage has
// already ended at the point the caller can use it — a decided fire,
// not an open question, since the construct (the returned expression's
// own AST shape) is fully known.
//
// Scope, single-object no-aliasing (this batch's cut, mirroring
// UseAfterMove.cpp/GuardedDivide.cpp's own narrow first units): ONE
// function, straight-line locals only. Recognized shapes:
//   - `return &local;` — a UO_AddrOf on a DeclRefExpr naming an
//     automatic-storage local or parameter declared in Function.
//   - `T& f(...) { ...; return local; }` — a reference-typed return
//     whose operand peels to a DeclRefExpr naming an automatic-storage
//     local or parameter.
//   - `T* p = &local; ...; return p;` (or `p = &local; return p;`) — a
//     pointer LOCAL assigned `&local` through a straight-line chain (no
//     branch, no loop, no call) and then returned by name.
// A pointer/reference PARAMETER returned by name (`T* f(T* p) { return
// p; }`) is not this construct: `p` itself does not designate this
// function's own automatic storage — it was handed in by the caller,
// so returning it says nothing about this function's locals escaping.
// That row is a determined fit, not a fire.
//
// Anything else that could carry a local's address out (through a
// call, a container, a class member) is undetermined-and-named per
// construct rather than read: "undetermined: escape-through-<construct>
// -not-derived" — no shape beyond the straight-line chain above is
// attempted, per the finding's own "mirror the nearest existing shape,
// do not invent structure" discipline (UseAfterMove.cpp's own comment).
//
// A second, separate construct this unit also reads: the BLOCK-SCOPE
// escape. An outer-scope pointer/reference local assigned
// `&innerLocal`/`innerLocal` inside a nested block, where innerLocal is
// itself declared in that same nested block, and then read (dereferenced
// or member-accessed) after the block closes — `int *p; { int x = 7; p =
// &x; } return *p;`. [basic.stc.auto] ends innerLocal's own storage at
// the nested block's close, before the later read; this fires
// "local-escape: <name> designates automatic storage that ended at the
// enclosing block's close" at the read site, independent of any
// function-return shape.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_LOCALESCAPE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_LOCALESCAPE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per ReturnStmt this unit
/// recognizes as escaping automatic storage, and once per ReturnStmt
/// whose returned expression carries a pointer/reference out through a
/// construct this unit does not read (a call result, a container
/// member, a class member). Loc is the ReturnStmt's own
/// getBeginLoc(). Emits no diagnostic for a return of a
/// pointer/reference PARAMETER by name (the parameter does not
/// designate this function's own automatic storage), or for a return
/// this unit does not recognize as touching a local's address at all
/// (an ordinary value return). Message is either the decided fire
/// ("local-escape: the returned pointer/reference designates automatic
/// storage that ends at return") citing [basic.stc.auto], or a named
/// decline ("undetermined: escape-through-<construct>-not-derived") for
/// a recognized-but-unread escape shape.
void checkLocalEscapes(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_LOCALESCAPE_H
