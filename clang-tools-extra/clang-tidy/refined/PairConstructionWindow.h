//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The pair-construction-window unit: surface.f's own "tuple type — per-
// slot members" row (f-type-nodes.ts's tupleAnnotation), C++'s twin
// being std::pair<T1, T2> rather than a TypeScript tuple TYPE — this
// checker has no annotation surface at all, so the construct is the
// VALUE-CONSTRUCTION site itself: `std::pair<int32_t, int32_t> p(40,
// 41);` seeds `p.first`/`p.second` directly, the same "each slot wears
// what its value means" shape AggregateMemberShape.cpp already reads
// for a brace-init aggregate, restated for std::pair's own two-
// argument constructor.
//
// [pairs.pair] (specifications/cpp/source/utilities.tex line 1036-
// 1170): `T1 first; T2 second;` are PUBLIC DATA MEMBERS (not
// accessors) — `pair(const T1& x, const T2& y)`'s own \effects clause
// (line 1161-1162): "Initializes first with x and second with y." A
// `std::pair`, despite being a "structural type" with public members,
// is NOT an aggregate under [dcl.init.aggr]'s own three-bullet
// definition (it has user-declared constructors — the two-argument
// constructor cited above, among several others) — so
// AggregateMemberShape.cpp's own recognition gate (a VarDecl of
// AGGREGATE class type initialized by an InitListExpr) never fires for
// it; this unit is std::pair's own construction reader, the same
// relationship OptionalNarrowing.cpp has to NullDereference.cpp (a
// different standard-library wrapper needing its own construct name
// rather than a silent gap).
//
// RECOGNIZED SHAPE: a local std::pair<T1, T2> VarDecl constructed
// directly from two integer literals (`std::pair<int32_t, int32_t> p(40,
// 41);` or the brace form `std::pair<int32_t, int32_t> p{40, 41};`, both
// CXXConstructExpr with two literal arguments — the two-argument
// constructor's own shape), both T1 and T2 fixed-width signed integer
// types. `.first`/`.second` reads of such a local are recorded as the
// SAME singleton window the constructor argument at that position
// stated. Every other construction shape (std::make_pair, a call
// result, a non-literal argument, a parameter, CTAD without explicit
// template arguments) is undetermined, named — never guessed.
//
// SURFACE.G'S OWN TWIN: a structured binding declaration over the same
// recognized shape ([dcl.struct.bind], declarations.tex line 7783-
// 7871: "auto [a, b] = C();" binds SB_0/SB_1 to the decomposed object's
// own elements in declaration order — for std::pair specifically,
// [dcl.struct.bind]'s own tuple-like path binds SB_i through
// std::get<i>, which for std::pair's own std::get overload reads
// EXACTLY the same `.first`/`.second` member this unit already reads).
// A structured binding's own two names (`auto [a, b] = p;`) therefore
// read the identical singleton windows a `.first`/`.second` access on
// the same recognized pair would — this unit's own checkStructuredBindings
// reuses the SAME pairLiteralArgsOf reader, restated over
// DecompositionDecl/BindingDecl instead of MemberExpr.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_PAIRCONSTRUCTIONWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_PAIRCONSTRUCTIONWINDOW_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>

namespace clang {
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per `.first`/`.second`
/// MemberExpr reading a local std::pair<T1, T2> this unit recognizes,
/// but ONLY when the read cannot be determined. Loc is the MemberExpr's
/// own getBeginLoc(). Emits no diagnostic when the pair's own
/// declaration is a two-literal-argument construction (either
/// constructor-call or brace-init spelling) of two fixed-width signed
/// integer types — the read member's own singleton window is recorded
/// via recordRefinedWindow at the MemberExpr's own source range.
/// Message names the blocking construct:
///   "pair-construction-not-derived" — the pair's own declaration is
///   not the recognized two-literal-argument shape (a call result, a
///   non-literal argument, std::make_pair, a parameter, ...).
///   "pair-element-not-integer-window" — T1 or T2 (whichever the
///   member reads) is not a fixed-width signed integer type.
void checkPairConstructionWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// Report(Loc, Message) is called once per BindingDecl belonging to a
/// DecompositionDecl (`auto [a, b] = p;`) whose own initializer `p` is
/// a recognized two-literal-argument std::pair<T1, T2> construction
/// (the SAME shape checkPairConstructionWindows reads). Loc is the
/// BindingDecl's own getLocation(). Emits no diagnostic when the
/// decomposed initializer is recognized and the binding's own index
/// (0 or 1) names a fixed-width signed integer element — the binding's
/// own singleton window is recorded via recordRefinedWindow at the
/// BindingDecl's own source range. Message names the blocking
/// construct, mirroring checkPairConstructionWindows' own two names:
/// "pair-construction-not-derived" (the decomposed initializer is not
/// the recognized shape) or "pair-element-not-integer-window." A
/// structured binding with more than two names, or over a type this
/// unit does not recognize as std::pair, is left uncollected entirely
/// (silently outside this unit's recognized shapes — a std::tuple with
/// three-or-more elements or a plain aggregate struct decomposition is
/// a wider shape this unit does not attempt).
void checkStructuredBindings(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_PAIRCONSTRUCTIONWINDOW_H
