//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The uninitialized-read unit: a local declared without an initializer,
// read before any assignment reaches that read on the path. Two spec
// clauses compose to fix the verdict, both in
// specifications/cpp/source/declarations.tex and basic.tex:
//
//   - [dcl.init.general] (declarations.tex line 5159-5160): to
//     default-initialize a scalar T, "no initialization is performed" —
//     `int x;` at block scope leaves x's storage exactly as
//     [basic.indet] describes next, never a zero or any other fixed
//     value.
//   - [basic.indet] (basic.tex line 4222-4247): storage for an object
//     with automatic storage duration, when obtained, has bytes that
//     are indeterminate (or, absent the `[[indeterminate]]` attribute,
//     erroneous per C++26's erroneous-behavior feature — see
//     declarations.tex line 10073's own [[indeterminate]] attribute
//     section, [dcl.attr.indet]); "If no initialization is performed
//     for an object ... such a byte retains its initial value until
//     that value is replaced." The narrower sub-clause
//     [basic.indet.value] (basic.tex line 4264-4265) then states the
//     evaluation-level consequence plainly: "if an indeterminate value
//     is produced by an evaluation, the behavior is undefined."
//
// Reading x before any assignment therefore produces the object's own
// initial (indeterminate, or erroneous absent [[indeterminate]]) value
// by an lvalue-to-rvalue conversion — a decided fire either way (the
// construct, "read before any assignment," is fully known from the
// AST), not an open question.
//
// Scope, single-object no-aliasing, mirroring LocalEscape.cpp's own
// first-unit cut: ONE function, straight-line statements plus a single
// level of if-branching (the same granularity
// WindowNarrowing.h::localVarWindowAtUse already reads for a window —
// a THEN/ELSE join: a local is "initialized after the if" only when
// BOTH arms assign it; assigned in one arm only still leaves the other
// path uninitialized, so a read after the if is still a fire on that
// path). A read is any DeclRefExpr use of the local EXCEPT the LHS of
// a plain `=` assignment (that position writes, it does not read).
//
// Aggregates (class/struct-typed locals), statics/thread-locals,
// arrays, and address-taken locals are undetermined-and-named per
// construct rather than read — this unit's floor is the same scalar/
// pointer, no-aliasing cut LocalEscape.cpp and UseAfterMove.cpp both
// take for their own first units. An array local passed to
// std::to_chars as its own [first, last) output range is read as
// WRITTEN, never read, per [charconv.to.chars]'s own "successively
// filling the range" contract — the one named exception to the
// array construct's otherwise-declined status.
//
// Three admissions discharge a read that would otherwise fire or
// decline:
//   - a boolean flag proven to read true only on a path where Var was
//     also assigned (one earlier single-level if whose THEN branch
//     assigns both) admits every read inside a LATER `if (flag)`
//     guard's own THEN branch — the flag IS the initialization state
//     made a value, the same reading std::optional's has_value() gets.
//   - a call passing Var BY REFERENCE to a callee (defined in this
//     translation unit) whose own body writes that parameter before
//     any read of it is Var's own initializing write — the callee
//     genuinely writes Var's storage before it could read the
//     caller's indeterminate value.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_UNINITIALIZEDREAD_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_UNINITIALIZEDREAD_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per DeclRefExpr this unit reads
/// as a pre-assignment read of an uninitialized scalar/pointer local
/// (a decided fire), and once per uninitialized local whose declared
/// type or whose address-taken status this unit declines to read
/// (aggregate, static/thread-local, array, or address-taken — a named
/// decline; only the FIRST read of such a local is reported, mirroring
/// UseAfterMove.cpp's "first re-read" reporting granularity). Loc is
/// the read DeclRefExpr's own getLocation(). Emits no diagnostic for a
/// local declared with an initializer, for a read that is provably
/// preceded by an assignment on every path reaching it (straight-line,
/// or both arms of an enclosing single-level if), or for the LHS of a
/// plain `=` assignment (a write, not a read). Message is either the
/// decided fire ("uninitialized-read: <name> is read before any
/// assignment; its value is indeterminate") citing [dcl.init]/
/// [basic.indet], or a named decline
/// ("undetermined: uninitialized-read-<construct>-not-derived") for a
/// construct this unit does not read.
void checkUninitializedReads(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_UNINITIALIZEDREAD_H
