//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The fact-export unit: cross.6's PRODUCER half. Writes the sibling
// `<binary>.facts.json` a compiled C++ binary states about itself, read
// by the Python checker's `read_compiled_binary_fact`
// (crates/refinedpy/src/foreign_edge_artifact.rs) through the SAME
// ruled cases-schema envelope every other producer (the Python and
// TypeScript exporters) writes
// (docs/one-checker/fact-schema.md, "The current envelope (ruled)").
//
// SCOPE — this is the honest floor, not the schema's ceiling. Every
// `refined/` check unit that determines an INTEGER window
// (GuardedDivide.cpp, SignedOverflow.cpp, GuardedIndex.cpp,
// SwitchEnumWindow.cpp, IntegralConversion.cpp, StringIndexBounds.cpp,
// DeclaredRefinement.cpp) reads a FIXED-WIDTH SIGNED INTEGER type only
// (WindowNarrowing.h's signedIntegerWindow rejects anything else
// outright — unsigned, bool, floating-point, all decline). A DOUBLE/
// FLOAT-returning function is now read too, through a second path
// (below) built on FloatPremise.h's own operand/arithmetic machinery —
// but only when every PARAMETER is still a fixed-width signed integer:
// this exporter has no declared-type window for an unguarded double/
// float parameter (its own domain is the full NaN/infinity-admitting
// binary64 range, not a finite window), so a double/float parameter
// still omits the whole function. Any other non-integer, non-float
// sort (unsigned, bool, a container, a pointer, ...) still states
// nothing this unit can derive; nothing is ever widened or guessed at.
//
// WHAT IS READ: for each FunctionDecl with a body, in translation-unit
// order —
//
//   ENTRY: each parameter whose declared type is a fixed-width signed
//   integer (signedIntegerWindow accepts it) exports its own
//   declared-width window as an entry case. A parameter of any other
//   type (a container, a pointer, an unguarded double/float, ...)
//   OMITS THE WHOLE FUNCTION from the export — an entry row that
//   cannot state every parameter's own fact is not a row this schema
//   admits (the same all-or-nothing rule fact_export.rs's
//   `entry_rows` applies: a parameter this table cannot read stops the
//   whole def).
//
//   RETURN (fixed-width signed integer return type): each
//   `return <expr>;` in the function's top-level CompoundStmt body is
//   read through the three WindowNarrowing.h readers named for this
//   exact purpose, tried in order:
//     1. signedParam + signedIntegerWindow — the returned expression
//        is itself a parameter of a fixed-width signed integer type,
//        its own declared window is the return's window (narrowed by
//        any enclosing if-guard's comparisons, via
//        narrowWindowByCondition — the same enclosure-narrowing
//        GuardedDivide.cpp/GuardedIndex.cpp apply to their own
//        constructs).
//     2. localVarWindowAtUse — the returned expression is a local
//        VarDecl this reader already derives a window for at the
//        return site.
//     3. an integer literal — the return's own window is the
//        single-value window {N, N}.
//
//   RETURN (double/float return type): each `return <expr>;` is read
//   through FloatPremise.h's own floatOperandWindow (a float literal;
//   a local double/float VarDecl's straight-line window; or a bare
//   ParmVarDecl dominated by a two-sided enclosing guard) — directly,
//   when the returned expression IS one of those three shapes, or as
//   the two operands of a `+`/`-`/`*` binary expression, combined
//   through the matching outward-rounded arithmetic member
//   (derivedAdditionWindow / derivedSubtractionWindow /
//   derivedMultiplicationWindow). A loop anywhere in the body, a call
//   in return position, or any other arithmetic operator (division,
//   unary +/-, ...) stops the whole function, naming the first such
//   construct this file's own refusal sentences state
//   ("float-loop-not-built", "float-call-transfer-not-built: <callee>",
//   "float-arithmetic-operator-not-built: <op>",
//   "float-operand-window-not-derived") — never a partial or guessed
//   window, and never the prior blanket "double-typed" refusal (now
//   false: a float return DOES derive when its body is this
//   straight-line-plus-guarded-arithmetic shape).
//
//   BOTH SORTS: multiple `return` statements JOIN (the hull:
//   [min(Lo), max(Hi)]) — any one of them may be the value the
//   function actually returns. A function with no `return <expr>;`
//   this reads (a `void` function, or a body construct this file's own
//   readers decline — a loop, a nested-if, an aliased local, a call,
//   an unbuilt operator) is OMITTED from the export entirely: the fact
//   file states only what is derived, nothing invented.
//
// No kernel seam is asked here — every reader this unit calls is the
// same local AST/window arithmetic GuardedDivide.cpp/SignedOverflow.cpp/
// FloatPremise.cpp already run without a seam; the export mirrors their
// no-seam-needed posture.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_FACTEXPORT_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_FACTEXPORT_H

#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class TranslationUnitDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Finds `Calls` inside `TU` (searching every namespace it contains),
/// derives its entry/return facts through the readers this file's own
/// doc comment names, and — only when every position derives — writes
/// the RULED cases-schema envelope to `OutputPath`, overwriting
/// whatever was there.
///
/// `Calls` names the ONE function whose fact `surface.calls` states —
/// the harness's own entry point (docs/one-checker/fact-schema.md's
/// envelope carries exactly one called function per artifact, the same
/// shape every other producer writes). When `Calls` names a function
/// this TU does not export a fact for (unrecognized entry/return
/// shape, or no such function at all), nothing is written: a
/// `surface.calls` naming a function absent from `functions` is not a
/// fact this reader's own envelope check would accept
/// (`foreign_edge_artifact.rs::function_fact_of`), so writing it would
/// only earn a decline downstream.
///
/// `Report`, when set, is called once when `Calls` names a
/// double/float-RETURN-typed function whose fact this exporter's float
/// path (FloatPremise.h's operand/arithmetic machinery) still could not
/// derive — `Report(FunctionName, "float-<construct>-not-built: ...")`
/// or one of this file's other named float refusal sentences, never a
/// partial or guessed window. Left unset (the default, matching every
/// existing call site) is a no-op: the integer path's own unreadable
/// functions still fall silent exactly as before, since no refusal
/// reader exists for that shape.
void exportFacts(
    const clang::TranslationUnitDecl *TU, llvm::StringRef Calls,
    llvm::StringRef OutputPath,
    const std::function<void(llvm::StringRef, llvm::StringRef)> &Report =
        nullptr);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_FACTEXPORT_H
