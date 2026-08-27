//
// What a WRITING construct leaves a sequence container holding.
//
// SequenceRead.cpp's sequence gate declines an element read over a local
// some statement has written: the element type's own range is not what
// the program proved about values a statement put there, and refusing
// against it is a wrong answer. That gate is correct, and it leaves the
// derivations owed. This file builds them — the constructs whose own
// clause states the contents they write, so the read answers from the
// write rather than declining.
//
// Three constructs, each with its own clause:
//
//   - `std::ranges::transform(src, out.begin(), op)` writes the IMAGE of
//     op over the source's elements ([alg.transform]).
//   - a loop `for (T x : src | views::filter(pred)) out.push_back(x);`
//     leaves out holding exactly the source elements pred admits, and a
//     count in [0, source length] ([range.filter], [sequence.reqmts]).
//   - the same loop with no filter accumulates the source's own element
//     set.
//
// The fill and iota readers already live in TransferOps.cpp alongside
// the construction reader they extend; these three are here because each
// needs the callable-image machinery below, which none of those does.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_SEQUENCEWRITES_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_SEQUENCEWRITES_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "DeclaredJudgment/Numeric/TransferArms.h"
#include "WindowNarrowing.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceLocation.h"
#include "clang/Basic/SourceManager.h"
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// What a `std::ranges::transform` (or `std::transform`) writing through
/// Container's own output iterator before UseLoc leaves it holding.
///
/// [alg.transform]/effects: "Assigns through every iterator i in the
/// range [result, result + N)" the value E(i), which for a unary
/// transform in namespace ranges is
/// `invoke(op, invoke(proj, *(first1 + (i - result))))` — so position K
/// of the output holds op applied to position K of the source, and the
/// output's element SET is the image of op over the source's element set.
///
/// The image is derived by reading the callable's own single returned
/// expression with its parameter STANDING FOR one source element: every
/// arm of the arithmetic transfer already computes what an expression
/// does to a window, so `x.value_ * 2` over a source element in [0, 150]
/// answers [0, 300] through the very multiplication arm a plain
/// `a * 2` goes through.
///
/// Declines, naming the shape rather than approximating it, when:
///   - the callable is not a lambda whose body is one `return <expr>`
///     (a named function, a multi-statement body, a projection);
///   - the returned expression is not one the arithmetic transfer reads
///     with the parameter as its only free name;
///   - the source's own element set is not derivable;
///   - the output range is not this container's whole `begin()`;
///   - anything writes the container between the transform and the read.
///
/// EnclosingConditions is what the SOURCE's own element bound is read
/// under: a universal guard in scope at the read — `all_of(src, pred)`,
/// or the same statement written as a flag loop — bounds every element
/// the transform maps, so the image is the map over THAT set rather than
/// over the source's declared element type.
std::optional<SequenceElements>
transformedElementWindow(const clang::Stmt &Body,
                         const clang::VarDecl &Container,
                         const OperandWindowFn &operandWindow,
                         const std::vector<GuardFact> &EnclosingConditions,
                         const clang::CompoundStmt *EnclosingBody,
                         clang::SourceLocation UseLoc,
                         const clang::SourceManager &SM);

/// What a `for (T x : src) out.push_back(x);` loop before UseLoc leaves
/// Container holding — with or without a `| views::filter(pred)` on the
/// range.
///
/// Every value push_back appends is one the loop's own range yielded
/// ([sequence.reqmts]: push_back appends a copy of its argument), so the
/// accumulated element set is the range's element set. A
/// `views::filter(pred)` range yields exactly the source elements pred
/// admits ([range.filter.view]: the view's iterators visit the elements
/// for which the predicate is true), so the survivor set is the source's
/// element set NARROWED by the predicate — read through the same
/// comparison table every guard folds through.
///
/// The LENGTH is [0, source length]: filtering removes elements and
/// never adds them, and how many survive is not stated by the predicate.
/// Length is left unstated (a plain accumulation of the whole source has
/// the source's own length, a filtered one does not), so callers reading
/// a pinned position must use the element SET — which is the honest
/// answer either way, since which source element landed at output
/// position K is not stated by the loop.
///
/// Declines when the loop is not that shape, when the source's element
/// set is not derivable, or when the predicate is not a lambda whose
/// body is one `return <comparisons on the parameter>`.
///
/// EnclosingConditions bounds the SOURCE's elements the same way it does
/// for a transform: a universal guard in scope states what every element
/// the loop reads can hold, and the survivors are a subset of those.
std::optional<SequenceElements>
accumulatedElementWindow(const clang::Stmt &Body,
                         const clang::VarDecl &Container,
                         const OperandWindowFn &operandWindow,
                         const std::vector<GuardFact> &EnclosingConditions,
                         const clang::CompoundStmt *EnclosingBody,
                         clang::SourceLocation UseLoc,
                         const clang::SourceManager &SM);

/// The window a `for (T x : src) out.push_back(x);` loop's own COUNT
/// carries — [0, source length] when the range is filtered, and the
/// source's own length exactly when it is not. Answered separately from
/// the element set because the two questions have different answers over
/// a filter: the survivors' values are the predicate's, their count is
/// not.
std::optional<SignedWindow>
accumulatedLengthWindow(const clang::Stmt &Body,
                        const clang::VarDecl &Container,
                        const OperandWindowFn &operandWindow,
                        const std::vector<GuardFact> &EnclosingConditions,
                        const clang::CompoundStmt *EnclosingBody,
                        clang::SourceLocation UseLoc,
                        const clang::SourceManager &SM);

/// What `a.insert(a.end(), b.begin(), b.end())` — a CONCATENATION —
/// leaves Container holding.
///
/// [vector.modifiers] gives the range insert the effect of inserting
/// copies of `[first, last)` before the named position, so afterwards the
/// container holds exactly its own prior elements together with the
/// source's: the element SET is the join of the two, and the LENGTH is
/// their sum. Neither is stated by the container's own construction any
/// more, which is why the construction reader declines after an insert
/// and this reader owes the answer.
///
/// Only for the shape whose effect the clause pins without further
/// reading: the insert position is this container's own `end()`, the
/// inserted range is another container's whole `begin()`/`end()` pair,
/// and both containers' element sets and lengths are themselves
/// derivable. A partial range, an insert in the middle, a single-value
/// insert, or an underivable source declines — anything wider would be a
/// set the program does not prove.
///
/// The two sources' own element sets are read through the CONSTRUCTION
/// reader, which derives each element through operandWindow — so a
/// guarded parameter written into either container arrives with its guard
/// already applied and this reader needs no condition list of its own.
std::optional<SequenceElements>
concatenatedElementWindow(const clang::Stmt &Body,
                          const clang::VarDecl &Container,
                          const OperandWindowFn &operandWindow,
                          const clang::CompoundStmt *EnclosingBody,
                          clang::SourceLocation UseLoc,
                          const clang::SourceManager &SM);

/// What `std::set_union` / `std::set_intersection` / `std::set_difference`
/// writing into Container through a `std::inserter(Container, ...)` or
/// `std::back_inserter(Container)` leaves it holding.
///
/// Each algorithm's effects clause names the resulting SET outright:
///
///   - [set.union] (algorithms.tex lines 10443-10459): "Constructs a
///     sorted union of the elements from the two ranges; that is, the set
///     of elements that are present in one or both of the ranges."
///   - [set.intersection] (lines 10576-10592): "the set of elements that
///     are present in both of the ranges."
///   - [set.difference] (lines 10710-10728): "the set of elements that
///     are present in the range [first1, last1) but not
///     [first2, last2)."
///
/// So over two inputs whose own member lists are fully known, the output's
/// member list is stated exactly: the union, the common members, or the
/// members of the first not in the second. The COUNT follows from that
/// list — an output whose members are named has as many elements as the
/// list has entries. Both inputs are ordered associative containers or
/// braced sequences, and the members counted once each, since
/// [set.overview] makes a std::set's keys unique.
///
/// Fully-known members are not the only thing the clauses state. When
/// the SECOND range is empty, the union is the first range's own members
/// unchanged, so the output's count is the first's own count — which a
/// guard naming that count (`if (a.size() != 151) throw;`) states even
/// though nobody named a single member. That is the one arm this reader
/// answers a LENGTH for without an exact member list.
///
/// Declines, naming the shape rather than approximating it, when:
///   - the algorithm is not one of those three;
///   - the output argument is not an inserter over this container;
///   - either input range is not a whole `begin()`/`end()` pair over one
///     named container;
///   - neither the member lists nor the empty-second-range arm settles
///     the answer;
///   - anything writes the container between the algorithm and the read.
///
/// EnclosingConditions is what an input container's own LENGTH is read
/// under — the `a.size() == 151` a preceding early-throw leaves standing.
std::optional<SequenceElements>
setAlgebraElementWindow(const clang::Stmt &Body,
                        const clang::VarDecl &Container,
                        const OperandWindowFn &operandWindow,
                        const std::vector<GuardFact> &EnclosingConditions,
                        const clang::CompoundStmt *EnclosingBody,
                        clang::SourceLocation UseLoc,
                        const clang::SourceManager &SM);

/// One `entries[I].second` read over a sequence of PAIRS a range-for
/// filled from a map — the mapped half of the I-th entry.
///
/// The sequence side of the entries question. A loop appending one
/// element per map entry leaves the sequence holding those entries in
/// the map's own iteration order, which [associative.reqmts] ties to the
/// comparison object and [map.overview] fixes as `less<Key>` — so the
/// keys are sorted, and position I is the I-th sorted key's entry.
/// [map.overview] makes the element a `pair<const Key, T>` and
/// [pairs.pair] makes `.second` its T, so the value read is what the map
/// holds at that key, which the `m[k] = v` write states exactly.
///
/// The ELEMENT readers correctly decline here on their own: a container
/// a loop wrote has contents its element type does not state, and the
/// appended value for a `emplace_back(k, v)` is not one named
/// expression. This reader supplies what those statements DO prove.
///
/// std::nullopt when the loop is filtered, when the source is not a
/// named map, when the map's keys are not all literal, when the index is
/// past the key list, or when no readable write stored that key's value.
std::optional<SignedWindow>
entriesPairSecondWindow(const clang::Stmt &Body,
                        const clang::VarDecl &Container, int64_t Index,
                        const OperandWindowFn &operandWindow,
                        clang::SourceLocation UseLoc,
                        const clang::SourceManager &SM);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
