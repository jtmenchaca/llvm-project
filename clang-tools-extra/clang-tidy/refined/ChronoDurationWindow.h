//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The chrono-duration-window unit: the C++ twin of TypeScript's Date
// surface (j-stdlib-surfaces.ts's dateGetTime row) for the one shape
// [time.duration] (specifications/cpp/source/time.tex line 1229) pins
// exactly.
//
// [time.duration.cons] (time.tex line 1321), the `duration(const Rep2&
// r)` converting constructor stores its argument as the exposition-only
// member `rep_` (time.tex line 1249, `rep @rep_@; // expos`).
// [time.duration.observer] (time.tex line 1385-1396), `count()`'s own
// \returns clause: "rep_." — the exact stored value, no rounding, no
// clamping, for a same-Rep/same-Period read (a Rep2-to-Rep converting
// construction that would truncate is [time.duration.cons]'s own
// separate constraint this unit does not read).
//
// Scope: `std::chrono::duration<Rep, Period>` read back through
// `.count()`, whose SOURCE this unit traces through every shape below,
// each contributing a window in the duration's own Rep count at its
// own Period (Num/Den), converted exactly (never truncated) wherever a
// Period changes:
//
//  - a literal construction (`std::chrono::seconds(5)`) — the literal
//    argument IS rep_ per [time.duration.cons]'s converting
//    constructor, and count() returns rep_ exactly
//    ([time.duration.observer]) — a singleton window [N, N].
//  - a converting construction from ANOTHER duration
//    (`std::chrono::milliseconds ms{std::chrono::seconds(1)}`,
//    [time.duration.cons]'s own `template<class Rep2, class Period2>
//    constexpr duration(const duration<Rep2, Period2>& d)`): the
//    argument's own window, scaled from its own Period into the
//    CONSTRUCT's own Period by the same CF = ratio_divide<Period,
//    ToDuration::period> exact scaling duration_cast performs below —
//    the constructor's own \effects clause performs the identical
//    conversion implicitly, so this is not a separate arithmetic rule,
//    only a separate AST shape reading the same rule.
//  - a duration-typed PARAMETER or LOCAL narrowed by a dominating guard
//    — the same THEN-branch-enclosure and early-return-fall-through
//    guard discipline WindowNarrowing.cpp's guardedParamWindowAtUse
//    reads for a scalar parameter, read here in parallel over a
//    duration-typed comparison (`d < seconds(151)`, a
//    CXXOperatorCallExpr per [time.duration.comparisons], never the
//    plain clang::BinaryOperator a scalar comparison lowers to).
//  - `duration_cast<ToDuration>(source)` ([time.duration.cast]): the
//    source's own window scaled by CF = ratio_divide<Period,
//    ToDuration::period> — `CF::num == 1 && CF::den == 1` is a no-op,
//    otherwise a multiply/divide/both, all three branches the SAME
//    exact-or-decline integer scaling (never a truncated
//    approximation of the exact converted window).
//  - `d * literal` / `literal * d` ([time.duration.nonmember]'s two
//    `operator*` overloads): the operand's own window scaled by the
//    literal directly (Period unchanged).
//  - `a + b` / `a - b` between two durations
//    ([time.duration.nonmember]'s `operator+`/`operator-`): each
//    operand's own window converted into their common_type_t's Period
//    (the FINER of the two — [time.traits.spec]) and summed/subtracted
//    endpoint-wise.
//
// A duration source outside every shape above (a call result other
// than duration_cast, `system_clock::now() - start`'s own live-clock
// operand, a scalar multiplier that is not a compile-time literal) is
// a named decline (chrono-duration-source-not-literal). `a + b`/`a -
// b` whose OWN operand windows this unit could not both derive is a
// separate named decline (chrono-duration-arithmetic-not-derived) —
// the arithmetic shape IS recognized (CLASSIFICATION ORDER below still
// applies), only its operands' windows are not.
//
// CLASSIFICATION ORDER: `a + b` between two chrono::duration operands
// is a CLASS-TYPED overloaded operator — it lowers to a
// CXXOperatorCallExpr, never a plain clang::BinaryOperator (that node
// only ever represents a BUILT-IN operator on scalar/pointer operands
// per [expr.arith.conv]'s own scope). Copy-initializing a duration
// local from that call's own result ALSO wraps it in a CXXConstructExpr
// (the same single-argument converting-construction shape a bare
// literal argument takes), so this unit's own reader unwraps ONE
// CXXConstructExpr layer FIRST and THEN classifies what is underneath
// — checking for the CXXOperatorCallExpr(OO_Plus/OO_Minus) shape before
// falling back to integerLiteralValue — so an arithmetic source is
// always named chrono-duration-arithmetic-not-derived, never
// misclassified as chrono-duration-source-not-literal because the
// arithmetic check ran too late or never matched the overloaded-
// operator AST shape at all.
//
// REMAINDER OUTSIDE THIS FILE: this unit records every determined
// window through recordRefinedWindow (RefinedWindows.h), which feeds
// clangd's Hover splice ONLY — DeclaredJudgment.cpp's own declared-
// refinement verdict (the "age's flowing local's window could not be
// derived" sentence a sink construction site actually reports) reads a
// flowing local's window through its own separate computeTransferred/
// assignedValueWindow ladder (DeclaredJudgment.cpp, WindowNarrowing.cpp).
// assignedValueWindow's own `.count()` MemberCall branch now calls this
// file's own chronoDurationCountWindow export directly (the gap this
// comment used to describe as open is closed), so a duration_cast- or
// literal-sourced `.count()` RHS reaches this unit's own derivation.
// `std::chrono::seconds(std::stoi(line))` (A13.seed.boundary's own
// shape) is ALSO closed: sourceWindowOf's own CXXConstructExpr branch
// now reads a std::stoi argument as the full int32_t range directly —
// WindowNarrowing.cpp's own stoi fact, duplicated here (not called back
// into) the same "duplicate the small helper" way StringMethodWindows.
// cpp's own literalInitializer comment states for a different helper,
// rather than this file calling back into WindowNarrowing.cpp's own
// general assignedValueWindow ladder.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONODURATIONWINDOW_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONODURATIONWINDOW_H

#include "WindowNarrowing.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <optional>

namespace clang {
class ASTContext;
class CompoundStmt;
class Expr;
class FunctionDecl;
} // namespace clang

namespace clang::tidy::refined {

/// Report(Loc, Message) is called once per `.count()` call on a
/// `std::chrono::duration<Rep, Period>` receiver (a parameter or a
/// local, directly or through duration_cast/`*`/`+`/`-`) this unit
/// recognizes. Loc is the `.count()` call's own getBeginLoc(). Emits no
/// diagnostic (the determined path, recorded into RefinedWindows.h's
/// sink) whenever the receiver's own SOURCE resolves through this
/// file's own header-doc-listed shapes (a literal, a guard-narrowed
/// parameter/local, duration_cast, `*` by a literal, or `+`/`-` between
/// two resolvable durations). Message names the blocking construct
/// otherwise:
///   - "undetermined: chrono-duration-arithmetic-not-derived" when the
///     duration's own value came from `+`/`-` between two durations
///     whose own windows this unit could not both derive.
///   - "undetermined: chrono-duration-source-not-literal" for every
///     other unrecognized source (a call result other than
///     duration_cast, `system_clock::now() - start`'s own live-clock
///     operand, a non-literal scalar multiplier, ...).
void checkChronoDurationWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// The derivation half of this unit alone, exported for
/// WindowNarrowing.cpp's own assignedValueWindow (its own `.count()`
/// CXXMemberCallExpr branch, checked before the CallExpr/std::stoi
/// branch since CXXMemberCallExpr IS-A CallExpr — see this header's own
/// REMAINDER note above for the one shape that still declines past
/// this export). Receiver is the `.count()`
/// call's own implicit-object argument (a duration-typed expression —
/// a literal construction, a guard-narrowed parameter/local, a
/// duration_cast, `*` by a literal, or `+`/`-` between two durations,
/// this file's own header-doc-listed shapes); Body is the enclosing
/// function's own top-level CompoundStmt, needed both to resolve a
/// local duration variable's own initializer (VisitVarDecl's own
/// Windows cache — this export re-walks Body once to populate it before
/// reading Receiver, the identical two-step checkChronoDurationWindows
/// itself takes: TraverseStmt over the whole body, THEN each `.count()`
/// call reads its own already-classified receiver) and to read a
/// duration-typed PARAMETER's own dominating guard
/// (durationParamWindowAtUse's THEN-branch-enclosure/early-return
/// reading, scoped to Body's own top-level statement list exactly the
/// way guardedParamWindowAtUse is for a scalar parameter). Returns the
/// receiver's own count at ITS OWN Period ([time.duration.observer]:
/// count() returns rep_ exactly, no rounding, no scaling beyond what
/// the reader already performed for a duration_cast/`+`/`-` source) —
/// the SAME SignedWindow a `.count()` call's own numeric result carries,
/// ready to compose into WindowNarrowing.cpp's own ladder exactly like
/// any other derived window. std::nullopt when Receiver is not a
/// chrono::duration-typed expression, or its own source is not one of
/// this file's recognized shapes (declines silently — WindowNarrowing.
/// cpp's own caller reports its own "not one of the shapes this reads"
/// sentence, the same no-diagnostic-here posture callResultWindowOf/
/// callResultWindowThroughCallee already take, naming staying with the
/// CONSUMING unit, not this derivation).
std::optional<SignedWindow>
chronoDurationCountWindow(clang::ASTContext &Context,
                          const clang::Expr *Receiver,
                          const clang::CompoundStmt *Body);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_CHRONODURATIONWINDOW_H
