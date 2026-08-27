//
// Private Interfaces for Transfer.cpp's arm Modules — not for Numeric
// consumers; include Transfer.h instead.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRANSFERARMS_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRANSFERARMS_H

#include "DeclaredJudgment/Numeric/Transfer.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include <cstdint>
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

TransferredImage transferCall(clang::ASTContext &Context,
                              const ConstructionSite &Site,
                              const clang::CallExpr *Call,
                              const OperandWindowFn &operandWindow);

std::optional<SignedWindow>
transferTernary(clang::ASTContext &Context, const ConstructionSite &Site,
                const clang::ConditionalOperator *Ternary,
                const OperandWindowFn &operandWindow);

std::optional<SignedWindow>
transferValueOr(clang::ASTContext &Context, const ConstructionSite &Site,
                const clang::CXXMemberCallExpr *Member);

std::optional<SignedWindow>
transferUnaryMinus(const clang::UnaryOperator *Neg,
                   const OperandWindowFn &operandWindow);

std::optional<SignedWindow>
transferBinary(clang::ASTContext &Context, const ConstructionSite &Site,
               const clang::BinaryOperator *Bin,
               const OperandWindowFn &operandWindow);

/// The braced element list a sequence container's construction states —
/// `std::vector<double> v{5.0, 9.0}`'s own `{5.0, 9.0}` — read through a
/// named local's initializer and through every wrapper the construction
/// arrives under (the temporary binding, the one-argument conversion
/// construction, the std::initializer_list wrapper, the functional cast
/// an aggregate's braced form takes). nullptr when the expression is not
/// a braced sequence construction, or when the list is empty.
///
/// Exported because the FLOAT axis reads the same construction: what
/// `v[0]` holds on a `std::vector<double>` is stated by the same list
/// that states it on a `std::vector<int32_t>`, and the integer axis's own
/// element reader carries a SignedWindow that cannot answer a double.
const clang::InitListExpr *sequenceBracedElements(const clang::Expr *E);

/// What a sequence container's own braced construction proves about its
/// contents: how many elements it holds, each element's own window in
/// written order, and the JOIN of them all — the set any one position
/// can answer when which position is not known.
struct SequenceElements {
  int64_t Length;
  SignedWindow Element;
  std::vector<SignedWindow> Each;
  /// True when a PERMUTING algorithm ran over the container between its
  /// construction and this read — `std::ranges::sort(v)`, `std::reverse`,
  /// `std::rotate`. [alg.sort] specifies these as permutations of the
  /// range, so the element SET and the length are exactly what the
  /// construction states, and Element stays true. Which value sits at a
  /// NAMED position does not: Each is the construction's order, and a
  /// permutation moved it. Callers reading one pinned position must fall
  /// back to Element when this is set.
  bool Permuted = false;
  /// True when the container's contents were stated by a WRITING
  /// construct rather than by its braced construction — a
  /// `std::ranges::transform` writing the image of a callable
  /// ([alg.transform]), or an accumulation loop appending the elements a
  /// `views::filter` admitted ([range.filter.view]). Element is the set
  /// every position can hold; WHICH value sits at a named position is not
  /// stated (a filter's survivors shift left by however many earlier
  /// elements it dropped), so Each is empty and Length says nothing.
  /// Callers reading a pinned position must use Element, exactly as they
  /// must under Permuted.
  bool FromWrite = false;
  /// True when the write states the container's LENGTH but not which
  /// values it holds — a `std::set_union` whose second range is empty
  /// leaves the first range's own count, and names no member when the
  /// first range's members were never named ([set.union]). Element says
  /// nothing under this flag, so a caller reading a POSITION must
  /// decline rather than answer from it; only the length reader is
  /// served.
  bool LengthOnly = false;
};

/// The element set a SequenceElements answers a position read with, or
/// std::nullopt when it answers none. Every reader that would return
/// Element for an index goes through here, so the one write that states
/// a LENGTH without stating members — a `std::set_union` over an empty
/// second range, and an operation whose result is empty — declines the
/// element question in one place rather than in each caller.
inline std::optional<SignedWindow> elementSetOf(const SequenceElements &E) {
  if (E.LengthOnly)
    return std::nullopt;
  return E.Element;
}

/// The element sets a sequence local was CONSTRUCTED with, read through
/// operandWindow so a literal element, a guarded parameter, and a
/// windowed local all contribute the set each of them proves.
///
/// A vector is MUTABLE, so the construction alone states the contents
/// only while nothing has changed them. Body and UseLoc bound that: when
/// any statement before UseLoc can write the container — a subscript
/// assignment, a member call that is not a const reader, the container
/// passed to anything by non-const reference, or its address taken —
/// this answers nothing rather than a stale set. Reporting the
/// construction's set past a write would refuse values the program
/// admits and admit values it does not.
///
/// std::nullopt also when the expression is not a braced sequence
/// construction this reads, or when ANY element's window is underivable
/// — a partial join would name a set the construction does not prove.
///
/// EnclosingConditions is what a WRITE reader consults about the SOURCE
/// it copied from: a universal guard in scope — `all_of(src, pred)`, or
/// the same statement written as a flag loop — bounds every element the
/// write moved, so the set this answers is the guard's rather than the
/// source's declared element type. Empty for a caller with no facts in
/// hand, which reads exactly as it did before.
std::optional<SequenceElements>
sequenceElementWindow(const clang::Expr *Sequence,
                      const OperandWindowFn &operandWindow,
                      const clang::CompoundStmt *Body,
                      clang::SourceLocation UseLoc,
                      const std::vector<GuardFact> &EnclosingConditions = {});

/// EnclosingConditions reaches the construction reader below it, so a
/// universal guard over the container the write copied FROM bounds what
/// the read answers.
std::optional<SignedWindow>
transferSubscript(const clang::Expr *Root,
                  const OperandWindowFn &operandWindow,
                  const clang::CompoundStmt *Body,
                  const std::vector<GuardFact> &EnclosingConditions = {});

/// A sequence-container member call or range algorithm whose result is
/// one element or a fold over the elements: `.back()` / `.front()` /
/// `.at(i)` ([vector.data], [sequence.reqmts]), `std::accumulate` over
/// the whole container ([accumulate]), and `std::max` / `std::min` over
/// a braced list ([alg.min.max]).
///
/// EnclosingConditions is what a length read consults when the container
/// was filled by an accumulation loop over a guarded source: a
/// `if (v.size() == 5)` on the SOURCE bounds how many values the loop
/// could append.
std::optional<SignedWindow>
transferSequenceOperation(const clang::Expr *Root,
                          const OperandWindowFn &operandWindow,
                          const std::vector<GuardFact> &EnclosingConditions,
                          const clang::CompoundStmt *Body);

/// The window an enclosing `all_of` guard proves for EVERY element of
/// Container. `if (std::ranges::all_of(v, [](int32_t x) { return x >= 0
/// && x <= 150; }))` holds inside its then-branch, and [alg.all.of]
/// makes it true exactly when the predicate holds for every element —
/// so reading any element there answers the predicate's own window.
///
/// `any_of` proves nothing about a NAMED element (only that SOME element
/// satisfies the predicate, not which), so it is deliberately not read
/// here.
std::optional<SignedWindow>
allOfElementWindow(const clang::VarDecl *Container,
                   const std::vector<GuardFact> &EnclosingConditions);

/// The sequence container an ELEMENT READ names — `v[0]`, `v.at(0)`,
/// `v.front()`, `v.back()` — or nullptr when the expression is not one.
const clang::VarDecl *elementReadContainer(const clang::Expr *Root);

/// The window a STRUCTURED BINDING over a sequence carries. `auto [a, b,
/// c] = std::array<int32_t, 3>{1, 2, 3}` binds each name to its own
/// position ([dcl.struct.bind]: the i-th name is bound to the i-th
/// element), so `a` is exactly {1} — the position's own set, not the
/// join of the whole list.
std::optional<SignedWindow>
bindingElementWindow(const clang::Expr *Root,
                     const OperandWindowFn &operandWindow,
                     const clang::CompoundStmt *Body);

std::optional<SignedWindow>
transferStringByte(clang::ASTContext &Context, const ConstructionSite &Site,
                   const clang::Expr *Root,
                   const OperandWindowFn &operandWindow);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
