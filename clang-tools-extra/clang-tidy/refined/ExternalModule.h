//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The external-call recognizer: docs/product/src/data/ext.ts's ext.1
// row, "an imported compiled module with no model NAMES itself at
// every blocked position." The Python adapter's own shape
// (python-c-extension-boundary.md's rung 1) is an unmodeled MODULE
// IMPORT; the C++ shape is different because C++ has no import
// statement to recognize at all — a C++ translation unit crosses into
// an external library through an ordinary CALL to a function this TU
// only DECLARES (a header-declared prototype with no body compiled
// into this TU), exactly the shape a call into a static/shared library
// or another TU takes. This unit is that call's recognizer: the
// callee's own FunctionDecl carries no body in this TU
// (FunctionDecl::hasBody() false, checked on the definition the whole
// redeclaration chain would resolve to, not merely the first
// prototype seen — a function fully defined later in the SAME TU, or
// already defined earlier, is not external, only forward-declared),
// and the declaration's own SourceLocation sits outside the project
// root (an installed header, a system header, or an extern "C"
// declaration naming a linked library symbol) — recognition never
// depends on the header's name or path pattern, only on hasBody()
// being false for the resolved declaration plus the location test.
//
// RUNG 1 (this unit): a call recognized as external with NO manifest
// (ExternalModule.cpp's own sibling reader finds no
// `<library>.manifest.json`, and no `<function>.facts.json` sibling
// exists either — ext.2/ext.3's own consumers, folded into this same
// file's checkExternalCalls) names itself:
// "undetermined: unmodeled-external-call: <qualified name>" — every
// position that reads the call's result (the call expression itself,
// and any local/parameter/return the walk would otherwise derive a
// window for by tracing through it) is undetermined for exactly this
// reason, never a guessed or widened window. A call recognized as
// NOT external (the callee has a body in this TU, or is a well-known
// standard-library function another unit already models, e.g. the
// <cmath>/std::string members FloatPremise.cpp/StringIndexBounds.cpp
// already read) is outside this unit's own naming scope: Report is
// never called for it, since a different unit already owns (or will
// own) that construct's own name.
//
// The recognition-then-named-decline LADDER (python-c-extension-
// boundary.md's own words, restated for C++): an external call with
// no manifest names the missing manifest (this unit, rung 1); a
// manifest row naming an entry contract but no producer fact names
// the missing producer (ExternalModule.cpp's manifest-consuming path,
// ext.2, folded into this same file since the manifest IS the
// recognizer's second rung rather than a separate translation unit);
// a manifest row WITH a producer fact seeds the call's return window
// instead of naming anything (ext.3, ExternalModule.cpp's own
// readProducerReturnCase).
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_EXTERNALMODULE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_EXTERNALMODULE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <string>

namespace clang {
class FunctionDecl;
class CallExpr;
} // namespace clang

namespace clang::tidy::refined {

class KernelSeam;

/// True when Callee is recognized as an EXTERNAL function in the sense
/// this unit's own scope states: no FunctionDecl in Callee's own
/// redeclaration chain carries a body (Callee->hasBody(), asked
/// against the canonical/resolving declaration, is false for all of
/// them), AND the declaration's own getLocation() is outside
/// ProjectRoot (a path comparison against the directory the checked
/// file's own compile database names as the project root — a system
/// header, an installed library header under a package-manager
/// prefix, or an extern "C" declaration with no in-project definition
/// all read as outside). A function merely not-yet-defined in this ONE
/// translation unit but defined in another the build will link against
/// is indistinguishable from a true external at the AST level — this
/// is the same "no fact/manifest" honest floor the walk already keeps
/// for cross-TU calls generally (ext.3's own consumer is what turns a
/// SPECIFIC such call determined, once a `<name>.facts.json` sibling
/// exists for it).
bool isExternalFunctionCall(const clang::FunctionDecl *Callee,
                             llvm::StringRef ProjectRoot);

/// Report(Loc, Message) is called once per CallExpr whose resolved
/// callee isExternalFunctionCall accepts, but ONLY when neither
/// ext.2's manifest path (a `<library>.manifest.json` sibling
/// declaring this callee's entry contract) nor ext.3's fact path (a
/// `<qualified-name>.facts.json` sibling stating this callee's return
/// window) resolves the call — see ExternalModule.cpp's own
/// checkExternalCalls for the full three-rung read. Loc is the call
/// expression's own getBeginLoc(). Message is exactly
/// "undetermined: unmodeled-external-call: <qualified name>", the
/// qualified name read via FunctionDecl::getQualifiedNameAsString() on
/// the resolved callee (never the call-site spelling alone, since two
/// different libraries may declare the same bare function name). No
/// kernel seam is asked by this rung — recognition and naming only,
/// the same no-seam-needed posture IntegralConversion.cpp's own
/// recognition-only rows keep.
///
/// EntryDirectory names the directory a sibling `<library>.manifest.json`
/// or `<name>.facts.json` is discovered beside — mirrors
/// binding_manifest.rs's own discover_manifest contract (a resolver-
/// less caller passing an empty EntryDirectory discovers neither
/// sibling, and every call falls to this rung's plain named decline).
/// Seam, when non-null and live, is asked ext.2's crossing-fit
/// question (kernel_scalar_subset) once a manifest row is found for
/// the callee and its own Case is number-sorted — a string-sorted
/// Case is read but not yet judged (ExternalModule.cpp's own
/// argumentCrossingFits is numeric-only today; a future unit's own
/// kernel_seq_subset ask is the string-crossing sibling, not yet
/// built). Left null, a found manifest row still
/// seeds the return per ext.2/ext.3 but no argument is judged against
/// its entry contract (the same "an unanswered kernel ask never
/// widens or guesses" posture GuardedDivide.cpp keeps for its own
/// seam-null case — here the ask is skipped rather than attempted and
/// left unanswered, since a crossing-fit ask with no seam at all is
/// not a question this unit can even pose).
///
/// THE LADDER IS GATED: rung 3's own producer lookup (ext.3) runs for
/// a call ONLY when every argument rung 2 judged either fits or was
/// left unjudged — a call with a proved-escaping argument fires
/// exactly the crossing-refused sentence and stops there, never ALSO
/// naming a missing producer for a call whose own entry contract it
/// already refused. A bare-parameter argument's window is narrowed by
/// the call's own enclosing if-guard chain before being judged (the
/// same guard-narrowing GuardedIndex.cpp/GuardedDivide.cpp already
/// apply at their own sites) — an unguarded read of the parameter's
/// full declared-type window was this unit's own earlier bug.
///
/// A recognized-external call whose declared return owes NO window
/// question at all is never named at rung 1, regardless of whether a
/// manifest exists: a `void` return has no consumer position asking
/// anything of the call's result; an UNCONSTRAINED double/float
/// return's own "whole image" (the NaN/+-infinity-admitting binary64
/// domain) is a fully-known declared fact with no FINITE window to
/// enclose; and a raw POINTER return's own declared grade
/// ({null} ∪ {non-null}, A11.seed.boundary's own claim) is a
/// NULLABILITY fact NullDereference.cpp already derives structurally
/// at each dereference site, needing no recorded window from this
/// ladder at all — bodilessReturnOwesNoWindow (ExternalModule.cpp)
/// states all three cases; a Validator-wrapped float return is
/// excluded from this (it is a narrower declared set
/// DeclaredJudgment.cpp's own ladder reads instead).
///
/// A LambdaExpr argument at a std::function-typed parameter position
/// (register_slot's own `std::function<void(int32_t)> handler`
/// callback shape) is a callback registration — the lambda's own
/// body is walked with this SAME ext.1–ext.3 ladder (an external call
/// NESTED inside a callback is named the same way a top-level one is)
/// via walkCallbackArgument (ExternalModule.cpp), which routes around
/// a measured clang RecursiveASTVisitor gap: TraverseLambdaExpr does
/// not descend into a lambda's own body by default, so no unit's
/// ordinary TU/function walk — this one included, absent this
/// explicit re-entry — ever reaches a construct written inside a
/// lambda passed as a callback. Judging a NON-CALL construction site
/// inside that same lambda body (a declared-refinement assignment,
/// e.g.) is DeclaredJudgment.cpp's own construct and needs the
/// identical fix applied to its own walk; this unit does not attempt
/// it.
void checkExternalCalls(
    const clang::FunctionDecl *Function, llvm::StringRef ProjectRoot,
    llvm::StringRef EntryDirectory, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_EXTERNALMODULE_H
