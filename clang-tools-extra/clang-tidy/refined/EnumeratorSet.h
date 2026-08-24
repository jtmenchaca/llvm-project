//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The enumerator-oneOf unit: cpp-pins.md enum.1's own row states the
// gap this unit fills — "the oneOf seeding root: every enumerator is a
// named constant of the enclosing enumeration type" — "a fresh
// oneOf-over-enumerators member (to be registered — no existing theory
// member models a closed enumerator set today)." This is deliberately
// the CLOSED enumerator set, distinct from EnumWindow.h/
// SwitchEnumWindow.cpp's underlying-type WINDOW axis: `Level`'s
// underlying type window is the full int32_t range; `Level`'s
// enumerator oneOf is exactly {Low, Medium, High}, per enum.4's
// sequential value-assignment rule.
//
// Two constructs this unit reads, both over an EnumDecl's own
// enumerator list (EnumDecl::enumerators(), no window arithmetic):
//
//   (a) enum-cast-value-out-of-range — a cast (C-style or static_cast)
//   of a compile-time-constant integer into an enum type whose value
//   matches no declared enumerator. The kernel seam's kernel_member
//   asks whether the constant sits in the enumerator oneOf; a
//   CONFIRMED non-member is a decided defect (both the cast's own
//   constant operand and the enum's own enumerator set are compile-
//   time-known, so the kernel's answer settles containment exactly the
//   way DeclaredJudgment.cpp's declared-refinement-value-out-of-range
//   settles a literal outside a declared numeric window — never
//   "undetermined:", which sweep.ts's countTidyOutput would then refuse
//   to let any marker hold). Only a missing/unresponsive seam is
//   undetermined ("the kernel seam did not answer..."); a confirmed
//   member is silent.
//
//   (b) missing-enumerator-arm — a switch over an enum value whose
//   case labels do not cover every declared enumerator and carries no
//   `default` arm. This is fully decidable locally, from the EnumDecl's
//   own enumerator list against the switch's own case-label set — no
//   kernel ask needed, the same reasoning DeclaredRefinement.cpp's
//   recognition-only units give for skipping the seam. An exhaustive
//   switch (every enumerator covered) is silent.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_ENUMERATORSET_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_ENUMERATORSET_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called for two constructs read off an enum
/// type's own EnumDecl::enumerators() list:
///
/// (a) Once per cast (CStyleCastExpr or CXXStaticCastExpr) whose
/// target type is an EnumType and whose operand is a compile-time
/// constant integer, when that constant does not match any declared
/// enumerator. Loc is the cast's own getBeginLoc(). Message is
/// "enum-cast-value-out-of-range: N is not a member of Enum's declared
/// enumerator set" when Seam CONFIRMS non-membership (a decided
/// defect — designatable by a marker, never "undetermined:"), or
/// "undetermined: enum-cast-outside-enumerator-range (...)" naming the
/// seam failure reason when Seam is null/not live/does not answer (a
/// genuinely open question). A constant that DOES match a declared
/// enumerator emits no diagnostic — the cast is determined to land
/// inside the oneOf.
///
/// (b) Once per SwitchStmt over a bare (cast/paren-peeled) enum-typed
/// expression that carries NO `default` arm, when the switch's own
/// case-label set (read by constant evaluation of each CaseStmt's LHS,
/// matched back to the EnumDecl's own enumerators by value) leaves at
/// least one declared enumerator uncovered. Loc is the switch's own
/// getBeginLoc(). Message is "missing-enumerator-arm: Enum::Enumerator
/// reaches the end of the switch with no case consuming it" for each
/// uncovered enumerator, spelled with the enum's own name and the
/// enumerator's own name. A switch whose case labels cover every
/// declared enumerator (exhaustive) emits no diagnostic, regardless of
/// whether a `default` arm is present. A switch that already carries a
/// `default` arm is not visited by this row at all — SwitchEnumWindow.cpp
/// owns that shape's own default-arm residual-window question.
void checkEnumeratorSets(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_ENUMERATORSET_H
