//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The enum-underlying-window derivation: cpp-pins.md enum.2's rule for
// a FIXED-underlying-type enum ("If an enum-base (: type-specifier-seq)
// is given, the underlying type is fixed to that (integral) type; a
// scoped enumeration with NO enum-base fixes its underlying type to
// int implicitly — scoped enumerations are ALWAYS fixed, unlike
// unscoped ones") — the enum's own admissible window is simply the
// fixed underlying type's window, read via WindowNarrowing.h's
// signedIntegerWindow applied to EnumDecl::getIntegerType().
//
// This is NOT enum.5 (the minimal-width-M hypothetical-type rule) —
// enum.5's own text scopes itself explicitly: "For an UNSCOPED
// enumeration whose underlying type is NOT fixed..." A scoped enum
// with an explicit enum-base (e.g. `enum class Level : int32_t`) is
// fixed by enum.2, unconditionally; enum.5 never applies to it. This
// derivation therefore reads EnumDecl::isFixed() and declines
// (returns std::nullopt) the unfixed case rather than computing a
// minimal-width window — that shape is enum.5's, and remains
// undetermined until a member for it is built.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_ENUMWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_ENUMWINDOW_H

#include "WindowNarrowing.h"
#include <optional>

namespace clang {
class ASTContext;
class EnumDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Derives Enum's admissible window per cpp-pins.md enum.2: the fixed
/// underlying type's exact representable window. Declines
/// (std::nullopt) when Enum's underlying type is not fixed (enum.5's
/// shape — not read here) or when the underlying type itself is not a
/// fixed-width signed integer signedIntegerWindow recognizes.
///
/// The wire builders this unit's callers need (windowWire, oneOfWire,
/// windowMinusOneOfWire) live in WindowNarrowing.h — this header only
/// adds the enum-specific derivation on top of them.
std::optional<SignedWindow> enumUnderlyingWindow(clang::ASTContext &Context,
                                                  const clang::EnumDecl &Enum);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_ENUMWINDOW_H
