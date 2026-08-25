//
// Named-construct undetermined spellings for bases that are not a
// plain pointerVar / smartPointerVar read.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_DIAGNOSE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_DIAGNOSE_H

#include "clang/AST/Expr.h"
#include <string>

namespace clang::tidy::refined {
namespace null_dereference {

/// Names the construct blocking a dereference whose base is not a
/// plain `pointerVar` read. Every site reaching this function already
/// passed the collector's own smart-pointer/this-rooted filtering, so
/// the only remaining shapes are: a std::unique_ptr/std::shared_ptr/
/// std::weak_ptr receiver (bare read, a field access, or a get() call
/// on one), pointer arithmetic, a pointer-to-member, or a second-level
/// aliasing shape (a reference/second pointer to another object's
/// storage, or a call result). Checked in an order that reads the
/// base's own shape before falling back to the generic aliasing name,
/// so the most specific true construct wins.
std::string namedConstructDecline(const clang::Expr *Base);

} // namespace null_dereference
} // namespace clang::tidy::refined

#endif
