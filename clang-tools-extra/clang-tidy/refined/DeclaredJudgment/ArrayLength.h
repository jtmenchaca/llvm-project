//
// A std::array<T, N> position states a LENGTH, and a construction
// flowing into one owes a claim about it.
//
// [array.overview] (specifications/cpp/source/containers.tex line 6149):
// "An instance of array<T, N> stores N elements of type T, so that
// size() == N is an invariant." The length is part of the TYPE, not a
// runtime property — so the declared position states exactly N, and the
// question at every construction is whether the flowing construction
// supplies exactly N elements.
//
// [array.overview] line 6154 gives the construction its own half: "An
// array is an aggregate that can be list-initialized with up to N
// elements whose types are convertible to T", and [array.cons] leaves
// copy and move construction to the implicitly-declared special members,
// which carry the source's own N. So a braced list's ARITY and a copied
// array's own N are both readable statements about the flowing length,
// and either can be compared against the declared N exactly.
//
// The judgment this unit makes is that comparison. Two positions are
// judged — a VarDecl initialized from a braced list or another array,
// and a `return` whose function declares a std::array return type
// ([stmt.return]/2 copy-initializes the returned object from the
// operand, so the operand's length is what must be N).
//
// Where the braced elements are ELEMENT READS off another container —
// `std::array<int32_t, 2> p{xs[0], xs[1]}` — the arity matches N by
// construction, and the length question moves to the SOURCE: reading
// xs[1] requires xs to hold at least 2 elements, and a container whose
// own length the program never bounded proves no such thing. That is the
// claim this unit states, and it is the same claim the element half
// makes at a per-slot read.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_ARRAYLENGTH_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_ARRAYLENGTH_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"

namespace clang::tidy::refined {
namespace declared_judgment {

/// Walks TU for constructions flowing into a declared std::array<T, N>
/// position and reports the length claim each one owes.
void checkArrayLengths(clang::ASTContext &Context,
                       const clang::TranslationUnitDecl *TU,
                       const ReportFn &Report);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
