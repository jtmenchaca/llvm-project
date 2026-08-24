//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The guarded-divide unit: the first determination the C++ adapter
// makes about a division whose divisor is a fixed-width signed integer
// parameter. Per packages/cpp/PLAN.md's UB axis and
// packages/cpp/findings/resource-and-layout-domains.md §5's ranking,
// this is the smallest thing the walk can determine today: whether a
// dominating guard has narrowed the divisor's window to exclude 0
// before the division executes, discharging the division axis's
// definedness premise. No guard (or a guard the walk cannot read):
// undetermined, naming division-by-a-window-admitting-zero. A
// confirmed exclusion: the division is determined defined, and emits no diagnostic —
// the same no-diagnostic-on-success shape RefinedCheck::
// checkBandPremises already uses for a satisfied premise.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_GUARDEDDIVIDE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_GUARDEDDIVIDE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per integer division whose
/// divisor resolves to a ParmVarDecl of a fixed-width signed integer
/// type, but ONLY when the division is undetermined — a dominating
/// `if (divisor == 0) { return ...; }` OR `if (divisor == 0) { throw
/// ...; }` guard (E1.branch.cpp's own guarded_zero_check row —
/// [except.throw]: a thrown branch never falls through to the
/// continuation either, the same "this arm never reaches here" premise
/// an early return discharges) proven (via Seam) to exclude 0 from the
/// divisor's window emits no diagnostic, mirroring RefinedCheck::
/// checkBandPremises' satisfied-premise shape.
/// Loc is the division expression's own getBeginLoc(), so the
/// diagnostic attributes to the division site rather than printing
/// bare. Message names the blocking construct:
/// "division-by-a-window-admitting-zero" when no guard is found, or a
/// kernel-seam failure reason when Seam is null/not live/does not
/// answer.
void checkGuardedDivides(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_GUARDEDDIVIDE_H
