//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The heap-discipline unit: a single-object, no-aliasing use-after-free
// and double-free determination, mirroring UseAfterMove.cpp's own scope
// cut (ONE local pointer, ONE function, no fields, no aliasing) but for
// the delete axis of the lifetime tag (UseAfterMove.cpp's own header
// comment names `freed` as "left for a later unit" — this is that
// unit).
//
// specifications/cpp/source/basic.tex [basic.life] (`\rSec2` at line
// 3928): "The lifetime of an object o of type T ends when: ... the
// storage which the object occupies is released". The same subclause's
// note: "A delete-expression ([expr.delete]) invokes the destructor
// prior to releasing the storage." A `delete p` therefore ends p's
// pointee's lifetime at that statement, exactly the same "seed a state
// tag at a fixed construct" shape UseAfterMove.cpp's `Moved` tag reads
// off `std::move`.
//
// [basic.life]'s own outside-lifetime paragraph (the one starting
// "Before the lifetime of an object has started ... or after the
// lifetime of an object has ended") names two of this unit's exact
// verdicts as undefined behavior, each with its own ubdef anchor:
// `lifetime.outside.pointer.member` ("the pointer is used to access a
// non-static data member ... of the object") is the use-after-free
// axis, and `lifetime.outside.pointer.delete` ("the pointer is used as
// the operand of a delete-expression") is the double-free axis — a
// second `delete p` is UB for the same reason a member access through
// p is: p's pointee's lifetime already ended.
//
// [expr.delete] (`\rSec3` at line 6632), p2: "the value of the operand
// of delete may be a null pointer value, a pointer value that resulted
// from a previous non-array new-expression, or a pointer to a base
// class subobject of an object created by such a new-expression. If
// not, the behavior is undefined." A null pointer value is explicitly
// IN the defined set, so `delete p;` when p is null is defined
// behavior — deleting an already-null p a second time is clean, not a
// double-free, and reassigning p to nullptr before a later `delete p`
// makes that later delete defined for the same reason.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_HEAPDISCIPLINE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_HEAPDISCIPLINE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called for every use-after-free, double-free,
/// or heap-state escape this unit recognizes inside Function's own
/// top-level statement list (the same non-general-dominance scope
/// UseAfterMove.cpp's findMoveThenUses walks): a local pointer VarDecl
/// (no fields, no aliasing) that ALSO shows new-provenance somewhere in
/// the function (the declaration's own initializer, or a later plain
/// assignment, peels to a CXXNewExpr — `new T`/`new T[n]`) is tracked
/// live/dead across `delete p;` / `delete[] p;`, plain reassignment
/// (`p = new T`, `p = nullptr`, `p = other`), member access/dereference
/// (`p->x`, `*p`), and a second `delete p`.
///
/// A pointer-shaped local this unit never sees seeded from `new`
/// anywhere in the function (a FILE* from POSIX popen(), a parameter, a
/// pointer copied from another variable, ...) has no new-provenance at
/// all: it is entirely OUT OF SCOPE, not a candidate this unit tracks,
/// and Report is never called for it on any statement — not even the
/// escape row below. [expr.delete] p2 defines delete's own operand set
/// in terms of "a previous non-array new-expression"; this unit's
/// delete/free tracking is about that new-expression's own lifetime,
/// not about a pointer some unrelated API handed back.
///
/// Loc is the offending statement's own SourceLocation — the second
/// delete's for double-free, the dereferencing expression's for
/// use-after-free. Message is one of:
///   - "use-after-free: <name> designates an object whose lifetime
///     ended at the delete above" — a dereference/member access of p
///     after a `delete p` with no intervening reassignment.
///   - "double-free: <name> is deleted again with no intervening
///     reassignment" — a second `delete p` after a first `delete p`
///     with no intervening reassignment (and the first delete's operand
///     was not a reassigned-to-null pointer; see the nullptr row
///     below).
///   - "undetermined: heap-state-through-<construct>-not-derived" — p
///     is passed to a call, has its address taken, or is otherwise
///     aliased/escaped before this unit's local dead-mark tracking can
///     confirm the pointer's state; <construct> names the escaping
///     shape (e.g. "call-argument", "address-taken").
///
/// Emits no diagnostic for: a `delete p` followed by reassignment
/// (`p = new T`, `p = nullptr`, `p = other`) and then a further
/// `delete p` (the reassignment clears the dead mark; a delete of a
/// reassigned-to-null p is defined per [expr.delete] p2's null-operand
/// clause); a local pointer never deleted at all; or a delete/use pair
/// this unit does not recognize the shape of (unrecognized shapes are
/// left to the escape row above, named by their own construct).
void checkHeapDiscipline(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_HEAPDISCIPLINE_H
