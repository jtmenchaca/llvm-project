//
// The guard machinery every PURE-READ window reader shares.
//
// A pure read is a value named by an expression rather than by a
// variable — `v[0]`, `v.size()`, `*opt`, `std::get<0>(t)`,
// `d.count()`. Each such reader answers the same two-step question:
// seed the window from the read's own declared type, then narrow it by
// every enclosing guard conjunct that names the SAME read. The second
// step is identical across all of them, so it lives here once: the
// wrapper peels a read arrives under, the ValueDecl a bare name
// designates, the comparison-to-literal table, and the `&&` descent
// that applies it to every conjunct.
//
// These were file-local to SequenceRead.cpp until a second family of
// reads (a chrono duration's own count) needed exactly them.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_READGUARDS_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_READGUARDS_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceLocation.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringRef.h"
#include <functional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// Peels the wrappers a read arrives under: parens, implicit casts, and
/// the ExprWithCleanups/MaterializeTemporaryExpr pair
/// IgnoreParenImpCasts does not pass. Loops, since they nest.
const clang::Expr *peelReadWrappers(const clang::Expr *E);

/// The same peel, taken through WRITTEN casts as well — what a
/// `static_cast<int32_t>(v.size())` needs, since an EXPLICIT cast is
/// left in place by IgnoreParenImpCasts.
const clang::Expr *peelReadWrappersAndCasts(const clang::Expr *E);

/// The same peel, taken further through the temporary binding and
/// one-argument copy construction a CALLABLE picks up when it is handed
/// to an algorithm by value — what reaching the LambdaExpr under a
/// predicate argument needs.
const clang::Expr *peelCallableWrappers(const clang::Expr *E);

/// The ValueDecl a bare name designates, through the read wrappers.
const clang::ValueDecl *namedValue(const clang::Expr *E);

/// One comparison of a read against an integer literal, folded into
/// Window. Matches is asked which side of the comparison names the
/// read; the mirrored spelling (`150 >= v[0]`) states the same bound
/// with the comparison reversed.
bool applyReadComparisonBound(
    const clang::Expr *Cond,
    const std::function<bool(const clang::Expr *)> &Matches,
    SignedWindow &Window);

/// Folds every TRUE enclosing fact into Window, descending through `&&`
/// so each conjunct is read on its own. `&&` is LEFT-ASSOCIATIVE, so in
/// `g && a && b` the last conjunct's own left operand is itself a
/// conjunction — descending recursively is what reads every conjunct of
/// a chain.
void foldGuards(const std::vector<GuardFact> &EnclosingConditions,
                const std::function<bool(const clang::Expr *)> &Matches,
                SignedWindow &Window);

/// True when any statement in Body before UseLoc can change what
/// Container holds: a subscript or `at()` assignment target, a member
/// call that is not a const reader, the container handed to a function
/// by non-const reference (which is how `std::fill`, `std::sort`,
/// `std::iota` and `std::ranges::transform` reach it, whether by the
/// container itself or by a non-const iterator pair), or its address
/// taken.
///
/// Deliberately conservative: an unrecognized use of the container
/// counts as a possible write, because a reader that guesses wrong here
/// states a set the program does not hold.
///
/// A container this answers true for has contents no declared type
/// states. Its element reads must DECLINE rather than fall back to the
/// element type's own range — that fallback is a window the program
/// never proved, and refusing a value against it is a wrong answer.
bool sequenceWrittenBefore(const clang::Stmt &Body,
                           const clang::VarDecl &Container,
                           clang::SourceLocation UseLoc,
                           const clang::SourceManager &SM);

/// True when every write sequenceWrittenBefore found is a PERMUTATION —
/// an algorithm that reorders the container's elements without changing
/// which values it holds. [alg.sort] specifies `sort` as "Permutes the
/// elements in the range"; [alg.reverse], [alg.rotate] and
/// [alg.random.shuffle] each state the same about their own range. A
/// permutation leaves the element SET and the length exactly as they
/// were.
///
/// So a question about the element set — "what can SOME position hold" —
/// still has the construction's own answer after a sort, while a
/// question about a NAMED position does not: sorting moves which value
/// sits at index 0. Callers that join every position may read through
/// this; callers that pin one position may not.
///
/// False when the container was not written at all (nothing to see
/// through), and false the moment any write is not one of these.
bool sequenceOnlyPermutedBefore(const clang::Stmt &Body,
                                const clang::VarDecl &Container,
                                clang::SourceLocation UseLoc,
                                const clang::SourceManager &SM);

/// The ALGORITHM NAME a call names, for either spelling the standard
/// gives it.
///
/// `std::all_of(first, last, pred)` is an ordinary function call, and its
/// callee's own identifier IS the algorithm name. `std::ranges::all_of(v,
/// pred)` is not: [algorithms.requirements]/2 makes every entity in
/// namespace std::ranges named as an algorithm a *niebloid* — a function
/// OBJECT, not a function — so the call is `operator()` on that object's
/// type, and the callee decl is `std::ranges::__all_of::__fn::operator()`,
/// whose DeclarationName is not a simple identifier at all. Every reader
/// in this codebase that compared `Callee->getName()` therefore saw an
/// empty name for the entire ranges family and read those calls as
/// nothing: an `all_of` guard narrowed no element, a `ranges::transform`
/// stated no image, a `ranges::sort` was not recognized as a permutation.
///
/// The name for the niebloid spelling is taken from the CALLEE
/// EXPRESSION — the object being called is named at the call site
/// (`std::ranges::all_of`), and that name is the algorithm's. Read there
/// rather than from the `__fn` type's enclosing namespace, because the
/// namespace spelling is a library implementation detail while the
/// object's own name is what the standard declares.
///
/// An empty StringRef when the call is neither shape.
llvm::StringRef algorithmCalleeName(const clang::CallExpr *Call);

/// How many arguments a call hands the ALGORITHM. For the niebloid
/// spelling the AST's first argument is the function OBJECT being called
/// rather than a range or a predicate, so a reader counting arguments to
/// tell `all_of(v, pred)` from `all_of(first, last, pred)` reads one too
/// many unless it asks here.
unsigned algorithmArgCount(const clang::CallExpr *Call);

/// The algorithm's Index-th argument, counted the way algorithmArgCount
/// counts — argument 0 is the first RANGE argument for both spellings.
/// nullptr past the end.
const clang::Expr *algorithmArg(const clang::CallExpr *Call, unsigned Index);

/// True for the algorithms that only REORDER a range — [alg.sort]'s
/// "Permutes the elements in the range", and the same statement in
/// [alg.reverse], [alg.rotate] and [alg.random.shuffle]. Named here so a
/// reader asking about ONE write (rather than every write to a
/// container) classifies it the same way.
bool isPermutingAlgorithm(llvm::StringRef Name);

/// True for the standard algorithms that only READ the range they are
/// given. Each of these takes INPUT iterators and its own clause states
/// a value computed FROM the range rather than an effect on it:
/// [accumulate] accumulates into a local accumulator, [alg.all.of],
/// [alg.any.of] and [alg.none.of] return a truth value, [alg.find],
/// [alg.count] and [alg.min.max] name elements or counts. None of them
/// assigns through the range, so a container handed to one still holds
/// exactly what put values there.
///
/// This matters because the whole-container write walk otherwise counts
/// `v.begin()` as a write for ANY call taking it: begin() on a non-const
/// container returns a mutable iterator, which is the shape a mutating
/// algorithm reaches the container through. Reading that as a write over
/// `std::accumulate(v.begin(), v.end(), 0)` made a fully-known
/// construction unreadable, and the accumulate fold that should have
/// answered fell through to the callee's declared RETURN TYPE — the
/// whole int32_t sort, which refuses values the program admits.
bool isReadOnlyAlgorithm(llvm::StringRef Name);

/// True for the sequence-container member functions that only READ the
/// container — size, empty, the iterator accessors, front/back/at, data.
/// Every other member call can change what it holds. Named here for the
/// same reason isPermutingAlgorithm is: a reader classifying ONE
/// statement needs the same table the whole-container walk uses.
bool isConstSequenceReader(llvm::StringRef Name);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
