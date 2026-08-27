//
// A sequence container's set has TWO halves, and a flowing value can be
// either of them: an ELEMENT read (`v[0]`, `v.at(0)`, `xs[0].value_`)
// and a LENGTH read (`v.size()`). Neither was a shape flowingWindow
// read, so a construction whose whole flowing value was one of them
// answered no window and went undetermined even where the enclosing
// guards state the set exactly.
//
// Both readers follow the same two-step shape optionalArrowWindow and
// overloadedStarWindow already take: seed from the read's OWN declared
// type (the element type, or size_type's non-negative range), then
// narrow by every enclosing guard conjunct that names the SAME read.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_SEQUENCEREAD_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_SEQUENCEREAD_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceLocation.h"
#include <cstdint>
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// The fixed length a `std::array<T, N>` name carries — N, the array's
/// own second template argument. [array.overview]
/// (specifications/cpp/source/containers.tex line 6149): "An instance of
/// array<T, N> stores N elements of type T, so that size() == N is an
/// invariant." A raw C array's own extent states the same thing.
/// std::nullopt for every container whose length is not part of its
/// type.
///
/// Exported because the length a fixed array's TYPE states is asked in
/// two places: the `v.size()` read, and the judgment on a construction
/// flowing INTO a declared array position, which compares the declared N
/// against the arity the construction supplies.
std::optional<int64_t> fixedLengthOf(const clang::ValueDecl *Container);

/// One `v[K]` element read over a NAMED sequence receiver at a
/// compile-time-constant index: the container's own ValueDecl and the
/// index value. A std::vector/std::array subscript is a
/// CXXOperatorCallExpr(OO_Subscript) — a class-typed receiver's `[]`
/// always routes through operator overload resolution, never the
/// built-in ArraySubscriptExpr node (the same shape
/// BinaryDataWindow.cpp's own AST-verified comment records) — and
/// `v.at(K)` is the CXXMemberCallExpr spelling of the same read
/// ([sequence.reqmts]: `at(n)` returns `*(begin() + n)`, the element
/// `operator[](n)` names). A raw C array's `a[K]` still arrives as the
/// built-in node and is read too.
///
/// Container is nullptr when E is not that shape. The index must be a
/// literal: two reads name the same value only when they index the same
/// position, and a variable index cannot be compared for that.
struct SequenceElementRead {
  const clang::ValueDecl *Container = nullptr;
  int64_t Index = 0;
  /// The field read off the element, when the flowing value is
  /// `xs[0].value_` rather than `xs[0]` — a refined element type's own
  /// stored value. nullptr for a bare element read.
  const clang::ValueDecl *Field = nullptr;
};

/// The `v[K]` (or `v.at(K)`, or `v[K].field`) read E designates, or a
/// Container-null result when E is not that shape.
SequenceElementRead sequenceElementTarget(const clang::Expr *E);

/// Read's flowing window: the ELEMENT type's own range
/// ([basic.fundamental]; for a declared-refinement element type such as
/// `std::vector<Age>`, that refinement's own window), narrowed by every
/// `Read <op> literal` conjunct among the TRUE enclosing facts. A guard
/// naming a DIFFERENT index says nothing about this one, so the index
/// is compared alongside the container.
///
/// Whether index K is IN BOUNDS is a separate question, owned by
/// GuardedIndex.cpp, which reports at this same read when no guard
/// proves the length covers K. This reader answers only what values the
/// element can hold, so a length-guarded read gets its declared
/// judgment instead of going undetermined for want of a window.
///
/// Body and UseLoc bound what the element TYPE is still allowed to say.
/// A local container that a statement before the read has WRITTEN —
/// `std::fill(v.begin(), v.end(), 0)`, `std::ranges::sort(v)`,
/// `std::iota(...)`, a `std::ranges::transform` writing through
/// `v.begin()`, a `v[2] = x` — holds values that statement put there,
/// and the element type's own range is not what the program proved
/// about them. Serving it anyway is a window the derivation never
/// earned, and refusing a value against it is a wrong answer. So for a
/// written local this answers std::nullopt unless a guard or the
/// element type's own DECLARED refinement states the set independently
/// of the contents: those two hold whatever was written.
///
/// An unwritten local, and a PARAMETER (whose contents no statement in
/// this body established, so its declared element type is the honest
/// bound on every element), both keep the type window as before.
std::optional<SignedWindow>
sequenceElementWindow(clang::ASTContext &Context,
                      const SequenceElementRead &Read,
                      const std::vector<GuardFact> &EnclosingConditions,
                      const clang::CompoundStmt *Body,
                      clang::SourceLocation UseLoc);

/// The window every element of Container carries by virtue of a
/// UNIVERSAL guard among the TRUE enclosing facts — an
/// `std::ranges::all_of(v, pred)` ([alg.all.of] makes it true exactly
/// when the predicate holds for every element), or the same statement
/// written as a FLAG LOOP:
///
///   bool ok = true;
///   for (T x : v) { if (<escape>) { ok = false; } }
///   if (ok) { ... }
///
/// Both say the same thing about the same elements, so both are read.
/// Seed is the window the element's own type already states; the guard
/// narrows it and the narrowed window is returned. std::nullopt when no
/// enclosing fact is one of these shapes over this container, so a caller
/// keeps whatever it had.
///
/// Exported because the ELEMENT read is not the only question a universal
/// guard answers: a container FILLED from a guarded source carries the
/// guard's bound into what the write left behind, and the write readers
/// need the same answer this one gives.
std::optional<SignedWindow>
universalElementGuardWindow(const clang::ValueDecl *Container,
                            const SignedWindow &Seed,
                            const std::vector<GuardFact> &EnclosingConditions,
                            const clang::CompoundStmt *Body);

/// The container a `v.size()` length read names, or nullptr when E is
/// not that shape. Read through WRITTEN casts as well as implicit ones:
/// a size_type result reaches an int32_t declared position through a
/// `static_cast`, which IgnoreParenImpCasts leaves in place.
const clang::ValueDecl *sequenceLengthTarget(const clang::Expr *E);

/// `Container.size()`'s flowing window. [container.reqmts]
/// (containers.tex lines 541-554) gives `c.size()` the result type
/// `size_type` and the value `distance(c.begin(), c.end())`, "the
/// number of elements in the container" — a count, so never negative,
/// which seeds [0, int64 max]. Two narrowings then apply:
///
///   - A std::array<T, N> receiver has `size() == N` as an INVARIANT
///     ([array.overview], containers.tex line 6149), so its length is
///     the single value N, exactly — an Exact singleton, not a hull.
///   - Every enclosing `Container.size() <op> literal` conjunct among
///     the TRUE facts narrows through the same comparison table every
///     other window reader uses, so `if (v.size() == 16)` answers {16}.
///
/// An UNGUARDED vector's length stays [0, int64 max) — a true window,
/// and one that correctly refuses a declared position narrower than it,
/// which is the answer A7.seed.literal's own outside half designates.
///
/// The ONE container this declines for is a LOCAL a statement in Body
/// wrote before UseLoc. A push_back loop, a resize, an insert each
/// establish a count this seed does not know, so serving size_type's
/// whole range over such a container refuses a length the statements
/// pinned — A8.xfer.keys' own `keys.size()` is 2 and was refused
/// against [0, int64 max]. The length readers that DO read those
/// statements (accumulatedLengthWindow, concatenatedElementWindow,
/// setAlgebraElementWindow, sequenceConstructedLength) answer there
/// instead. This is the same line sequenceElementWindow already draws
/// for the element half, and it leaves a PARAMETER alone: no statement
/// in this body established a parameter's length, so size_type's own
/// non-negative range is the honest bound for it.
///
/// Body and UseLoc are optional — a caller with no body in hand passes
/// nullptr and gets the seed, which is correct for it: with no body to
/// walk there is no write to know about.
std::optional<SignedWindow>
sequenceLengthWindow(clang::ASTContext &Context,
                     const clang::ValueDecl *Container,
                     const std::vector<GuardFact> &EnclosingConditions,
                     const clang::CompoundStmt *Body = nullptr,
                     clang::SourceLocation UseLoc = clang::SourceLocation());

/// One `std::get<N>(t)` slot read over a NAMED tuple or variant — the
/// container's own ValueDecl, the slot the call names, and (for
/// `std::get<0>(t).value_`) the field read off it.
///
/// A tuple's set is per-slot, so a slot read is the tuple's analogue of
/// a sequence's element read: [tuple.elem] (utilities.tex lines
/// 3175-3177) gives `get<I>(t)` "a reference to the I-th element of t,
/// where indexing is zero-based", and [variant.get] (utilities.tex
/// lines 6977-6978) gives `get<I>(v)` "a reference to the object stored
/// in the variant". Either way the read's type is the SLOT's own, which
/// is the window it carries.
///
/// A type-argument spelling (`std::get<int32_t>(x)`) names its slot by
/// type instead of position; the call's own result type states the same
/// answer, so both spellings read alike.
struct SlotRead {
  const clang::ValueDecl *Container = nullptr;
  /// The slot the call names — the template argument's own index, or,
  /// for the type-argument spelling, the position that type occupies.
  /// Two reads name the same value only when this matches.
  int64_t Slot = -1;
  const clang::ValueDecl *Field = nullptr;
  /// The slot's own type, taken from the call's result — what the read
  /// can hold, before any guard narrows it.
  clang::QualType SlotType;
};

/// The `std::get<...>(name)` read E designates, or a Container-null
/// result when E is not that shape.
SlotRead slotReadTarget(const clang::Expr *E);

/// Read's flowing window: the SLOT's own type range (a declared
/// refinement's window when the slot type is one), narrowed by every
/// `Read <op> literal` conjunct among the TRUE enclosing facts. A guard
/// naming a different slot says nothing about this one.
///
/// Whether the variant currently HOLDS this alternative is a separate
/// question — [variant.get]'s own `v.index() is I` precondition — not
/// this reader's; it answers only what values the slot can hold.
std::optional<SignedWindow>
slotReadWindow(clang::ASTContext &Context, const SlotRead &Read,
               const std::vector<GuardFact> &EnclosingConditions);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
