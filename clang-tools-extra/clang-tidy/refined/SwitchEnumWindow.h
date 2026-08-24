//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The switch-enum-window unit: j-narrowing.cpp's classify_by_underlying_
// window row. A `switch` over a fixed-underlying-type enum parameter,
// with `case` arms for named enumerators and a `default` arm, leaves
// the default arm's own admissible window unstated unless the enum's
// underlying-type window can be derived (EnumWindow.h::
// enumUnderlyingWindow, cpp-pins.md enum.2) and the enumerator values
// the case arms name are confirmed (via the kernel seam) to sit inside
// that derived window — the premise that makes "derived window MINUS
// the enumerator oneOf" a sound statement of the default arm's
// residual admissible set.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_SWITCHENUMWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_SWITCHENUMWINDOW_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// Report(Loc, Message) is called once per `switch` over a fixed-width
/// signed-integer-underlying-type enum ParmVarDecl that carries a
/// `default` arm, but ONLY when the default arm's own residual window
/// (the enum's derived underlying-type window minus the oneOf over the
/// switch's own case-label values) cannot be confirmed. Loc is the
/// switch's own getBeginLoc(). Emits no diagnostic when the enum's underlying-type
/// window derives (enumUnderlyingWindow) and the kernel seam confirms
/// the case-label oneOf sits inside that window (kernel_scalar_subset)
/// — the default arm's residual is then a stated, kernel-confirmed
/// set, and the construct is modeled. Message names the blocking
/// construct: "enum-underlying-window-not-derived" when the enum's
/// shape is one enumUnderlyingWindow declines (unfixed underlying
/// type, or a width the int64 window arithmetic cannot hold), or a
/// kernel-seam failure reason when Seam is null/not live/does not
/// confirm the case-label oneOf sits inside the derived window.
void checkSwitchEnumWindows(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_SWITCHENUMWINDOW_H
