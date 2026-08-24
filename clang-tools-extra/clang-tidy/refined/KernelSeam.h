//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The C-seam client: dlopen's librefined_kernel.dylib and marshals
// every kernel_* call onto one dedicated owner thread, mirroring
// refined-ts-go's instantiate_kernel.go (findings/ts-adapter-anatomy.md
// S328, S692-693). The Lean runtime initializes per thread and a call
// from a foreign thread segfaults, so no call in this file may reach
// the dylib except through the owner thread's request queue.
//
// Signatures mirror packages/refined-lean/native/kernel_wrapper.c
// exactly, read directly from that file, not from memory.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_KERNELSEAM_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_KERNELSEAM_H

#include <cstdint>
#include <memory>
#include <optional>
#include <string>

namespace clang::tidy::refined {

/// One loaded dylib with its owner thread. Construct with the dylib
/// path; the constructor blocks until the owner thread has dlopen'd
/// the library, resolved every kernel_* symbol, and run
/// init_lean_wasm — a missing symbol fails here, never at ask time,
/// the same contract instantiate_kernel.go's InstantiateNative keeps.
class KernelSeam {
public:
  /// Loads DylibPath on a new owner thread. On failure, IsLive()
  /// returns false and every Ask call returns an empty, undetermined
  /// answer rather than touching the dylib.
  explicit KernelSeam(const std::string &DylibPath);
  ~KernelSeam();

  KernelSeam(const KernelSeam &) = delete;
  KernelSeam &operator=(const KernelSeam &) = delete;

  /// True once the owner thread has completed dlopen, symbol
  /// resolution, and init_lean_wasm without error.
  bool IsLive() const;

  /// A liveness ask stub: round-trips one request through the owner
  /// thread's queue without calling into the dylib, to prove the
  /// thread/queue plumbing works before any real question is wired
  /// in. Returns IsLive().
  bool PingOwnerThread();

  /// Marshals a one-argument kernel_* call onto the owner thread by
  /// symbol name (e.g. "kernel_scalar_empty"). Returns the kernel's
  /// JSON answer, or std::nullopt if the seam is not live or the
  /// symbol is unresolved.
  std::optional<std::string> Ask1(const std::string &Symbol,
                                   const std::string &Input);

  /// Marshals a two-argument kernel_* call onto the owner thread by
  /// symbol name (e.g. "kernel_member", "kernel_scalar_subset").
  std::optional<std::string> Ask2(const std::string &Symbol,
                                   const std::string &First,
                                   const std::string &Second);

  /// Process-wide instrumentation totals, summed across every seam:
  /// nanoseconds spent inside Ask1/Ask2 round trips, the ask count,
  /// and nanoseconds spent constructing seams (dlopen + symbol
  /// resolution + init_lean_wasm). The refined-check.Timing option
  /// reads these at end of translation unit.
  static uint64_t TotalAskNanos();
  static uint64_t TotalAskCount();
  static uint64_t TotalInitNanos();

private:
  class Impl;
  std::unique_ptr<Impl> TheImpl;
};

/// The one-argument kernel_* symbols, mirrored verbatim from
/// kernel_wrapper.c (21 symbols at time of writing).
extern const char *const OneArgSymbols[];
extern const unsigned NumOneArgSymbols;

/// The two-argument kernel_* symbols, mirrored verbatim from
/// kernel_wrapper.c (11 symbols at time of writing).
extern const char *const TwoArgSymbols[];
extern const unsigned NumTwoArgSymbols;

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_KERNELSEAM_H
