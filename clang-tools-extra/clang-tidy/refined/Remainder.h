//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The remainder unit: arith.2's row, "remainder under the language's
// OWN sign rule" — C++'s own rule, per [expr.mul]
// (specifications/cpp/source/expressions.tex line 7392-7399): "if the
// quotient a/b is representable in the type of the result, (a/b)*b +
// a%b is equal to a." Division truncates toward zero, so the quotient
// and the dividend `a` share the same sign whenever `a` is nonzero —
// algebraically, that identity forces `a%b` to carry the SIGN OF THE
// DIVIDEND (`a`), not the divisor, whenever the remainder is nonzero
// (unlike JS's own dividend-sign rule and Python's divisor-sign rule,
// this is not a special-cased runtime behavior but a consequence
// [expr.mul]'s own identity requires of any implementation). The
// magnitude bound is separate and simpler: |a%b| < |b| always (the
// remainder never reaches the divisor's own magnitude), stated
// directly by "truncation towards zero" leaving a fractional part
// smaller than one whole divisor.
//
// Division by zero is UNDEFINED for both `/` and `%` per the same
// [expr.mul] clause ("If the second operand of / or % is zero, the
// behavior is undefined") — this unit does not re-derive that premise;
// it reads the SAME guard GuardedDivide.cpp already discharges
// (hasDominatingZeroGuard/an enclosing narrowing) via
// WindowNarrowing.h's shared helpers, so a remainder site with no
// zero-excluding guard is undetermined for the SAME
// division-by-a-window-admitting-zero reason GuardedDivide.cpp names,
// not a distinct remainder-specific blocker.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_REMAINDER_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_REMAINDER_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per BinaryOperator(BO_Rem) whose
/// divisor resolves to a ParmVarDecl of a fixed-width signed integer
/// type (the same divisor-recognition shape GuardedDivide.cpp reads),
/// but ONLY when the site is still undetermined:
///
///  - no dominating zero-excluding guard on the divisor (mirrors
///    GuardedDivide.cpp's own division-by-a-window-admitting-zero
///    reason exactly, since [expr.mul] states the SAME zero-divisor
///    premise for `%` as for `/`);
///  - a guard IS found (or Seam confirms the narrowed window excludes
///    zero) but the dividend's own window cannot be read (only a bare
///    fixed-width signed integer ParmVarDecl dividend is read today,
///    the same operand shape signedParam recognizes elsewhere) — names
///    "remainder-dividend-window-not-derived".
///
/// Emits no diagnostic (records the determined window via
/// recordRefinedWindow instead) once BOTH the divisor's zero-exclusion
/// is confirmed (guard found, or kernel-confirmed narrowed window
/// disjoint from {0}, mirroring GuardedDivide's own two paths) AND the
/// dividend's window is read: the sign-of-dividend rule
/// ([expr.mul]'s own (a/b)*b+a%b=a identity) and the |a%b|<|b| bound
/// together fix the remainder's result window from the two operand
/// windows — see Remainder.cpp's derivedRemainderWindow for the exact
/// derivation.
void checkRemainders(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_REMAINDER_H
