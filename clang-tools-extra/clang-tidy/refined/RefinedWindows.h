//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The position store: the C++ twin of the Go checker's answer-at-position
// walk (refined-ts-go/internal/refinedts's per-position env row) and the
// Rust checker's refined_set_at_position seam. Every check that DETERMINES
// a window (the same no-diagnostic-on-success rows GuardedDivide.cpp,
// SignedOverflow.cpp, GuardedIndex.cpp, and SwitchEnumWindow.cpp already
// carry) records it here instead of only staying quiet. clangd's Hover
// reads the store back by source range to splice the window into the
// type text — see clangd/Hover.cpp's use of windowsTouching.
//
// Lifetime: RefinedCheck instances are stack-local to ParsedAST::build()
// (clangd/ParsedAST.cpp) and destroyed before build() returns, so nothing
// downstream of build() can hold a pointer to a check. The sink below is
// therefore reached through a thread-local pointer, set by build() right
// before CTFinder.matchAST() runs and cleared right after — matchAST is
// synchronous and single-threaded per translation unit, so the pointer is
// live for exactly the span the checks execute in and for no longer.
// build() then copies the sink's contents into the new ParsedAST member
// (ParsedAST::getRefinedWindows()) before CTChecks is destroyed.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDWINDOWS_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDWINDOWS_H

#include "WindowNarrowing.h"
#include "clang/Basic/SourceLocation.h"
#include <string>
#include <vector>

namespace clang::tidy::refined {

/// One determined window at one source range: the fact a check would
/// otherwise have discarded on its no-diagnostic-on-success path. Range
/// is the construct's own token range (the divisor expression, the
/// index expression, ...), Window is the determined [Lo, Hi], and Sort
/// names the plain scalar sort the window rides on ("int32_t", "enum",
/// ...) so Hover can decide how to word the splice without re-deriving
/// it from the AST a second time.
struct RefinedWindow {
  clang::SourceRange Range;
  SignedWindow Window;
  std::string Sort;
};

/// The per-translation-unit sink every refined/ check writes determined
/// windows into. Never constructed directly by a check — checks reach
/// it through recordRefinedWindow below, which is a no-op wherever no
/// sink is active (every caller outside ParsedAST::build(), and any
/// call before build() installs one).
class RefinedWindowSink {
public:
  void Add(clang::SourceRange Range, const SignedWindow &Window,
           std::string Sort) {
    Windows.push_back({Range, Window, std::move(Sort)});
  }

  const std::vector<RefinedWindow> &Entries() const { return Windows; }

private:
  std::vector<RefinedWindow> Windows;
};

/// Installs Sink as the thread's active RefinedWindowSink for the
/// duration of the caller's own scope-bracketed check run. Pass nullptr
/// to clear it. Only ParsedAST::build() calls this — every check module
/// reaches the sink through recordRefinedWindow, never this setter,
/// so the bracket stays in exactly one place.
void setActiveRefinedWindowSink(RefinedWindowSink *Sink);

/// Records one determined window at Range if a sink is currently
/// installed on this thread (ParsedAST::build() has one active for the
/// whole matchAST() call); a no-op otherwise, e.g. under clang-tidy's
/// standalone batch driver, which never installs a sink. Every refined/
/// check calls this beside its existing Report()-silence on the
/// determined path, never in place of it.
void recordRefinedWindow(clang::SourceRange Range, const SignedWindow &Window,
                          const std::string &Sort);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_REFINEDWINDOWS_H
