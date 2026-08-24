//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The lock-discipline unit: the C++ adapter's third determination, per
// packages/cpp/findings/resource-and-layout-domains.md §5's ranking
// ("3. Lock discipline ... First unit: relay one
// ThreadSafetyHandler::handleInvalidLockExp-equivalent diagnostic from
// an annotated fixture through the walk's own diagnostic pipeline (per
// clang-mounting.md §1/§4's ASTDiags funnel) — determines a real
// lock-order violation the checker cannot report today, with zero new
// kernel content").
//
// Unlike GuardedDivide and UseAfterMove, this unit asks the kernel
// nothing: clang's own Thread Safety Analysis
// (clang/lib/Analysis/ThreadSafety.cpp) already computes the fact —
// whether every capability an access is annotated to require
// (`[[clang::guarded_by]]`/`[[clang::acquire_capability]]` and
// relatives) is actually held at that program point — and reports it
// through the same ThreadSafetyHandler interface Sema itself drives
// for `-Wthread-safety`. The finding's §3 states the honest route
// directly: "Consuming clang's own diagnostic output ... is the
// honest route: it is strictly less work, reuses a tuned analysis,
// and matches how every other existing clang fact (constant-eval UB,
// overflow idioms, per §2) is already consumed rather than
// re-derived." This unit runs that same analysis directly (via
// AnalysisDeclContextManager + runThreadSafetyAnalysis), independent
// of whether the driver's own -Wthread-safety group is enabled, and
// relays each fact through RefinedCheck's own diag() the same way
// checkBandPremises relays a LangOptions fact.
//
// No new kernel form, no new transfer table, no new narrowing channel
// — per the finding's own words, "zero new kernel content."
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_LOCKDISCIPLINE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_LOCKDISCIPLINE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Runs clang's own Thread Safety Analysis
/// (threadSafety::runThreadSafetyAnalysis) over Function's CFG and
/// relays every fact it reports through Report(Loc, Message) — no
/// kernel seam is asked; the fact is fully determined by clang's own
/// annotation-driven capability analysis. Loc is the SourceLocation
/// clang's own ThreadSafetyHandler callback already receives for that
/// fact (the access/acquire/release site), passed straight through.
/// Emits no diagnostic when the function carries no capability annotations at all
/// (the analysis has nothing to check, per the finding's own severity
/// note) or when every annotated access is confirmed to hold its
/// required capability. Message names the specific violation clang's
/// handler reported (mutex not held, double lock, unmatched unlock,
/// and the other ThreadSafetyHandler categories), never a generic
/// "undetermined" — this fact is fully determined either way, not
/// blocked on an unrecognized construct the way the kernel-seam units
/// are.
///
/// One AST pre-pass narrows what gets relayed: a mutex this function's
/// own straight-line statements show unconditionally locked (`m.lock();`)
/// before a LATER `if (m.try_lock())` is a dead-branch shape — a
/// non-recursive std::mutex's try_lock() cannot actually return true
/// while the same thread already holds it, so the annotation-driven
/// analysis's own "acquire on true" modeling of that unreachable branch
/// produces a phantom double-lock/inconsistent-release cascade rather
/// than a real violation. Every fact naming such a mutex is suppressed
/// entirely for this function, rather than relayed.
void checkLockDiscipline(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_LOCKDISCIPLINE_H
