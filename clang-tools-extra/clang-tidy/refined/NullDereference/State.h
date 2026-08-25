//
// Null-state derivation for raw-pointer locals and parameters —
// NullState, initializer reading, and localVarNullStateAtUse.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_STATE_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_NULLDEREFERENCE_STATE_H

#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"
#include <optional>

namespace clang::tidy::refined {
namespace null_dereference {

/// The three-value null-state this unit derives, mirroring
/// GuardedDivide.cpp's window-or-not shape: a pointer local's state is
/// either decided (Null/NonNull) or open (Unknown) — never a partial
/// window, since a pointer's only refinable axis here is nullness
/// itself.
enum class NullState { Null, NonNull, Unknown };

/// True for a raw-pointer (non-member-pointer) local or parameter —
/// the no-aliasing, no-member-pointer, no-smart-pointer scope this
/// unit is cut to. A reference-typed or non-pointer VarDecl is not a
/// candidate at all (nothing to dereference through it the way `*p`
/// dereferences a pointer).
bool isRawPointerVar(const clang::ValueDecl *Var);

/// Peels casts/parens down to a DeclRefExpr naming a raw-pointer
/// ValueDecl (a ParmVarDecl or a local VarDecl), or nullptr — the same
/// "read the value a set rides on" shape WindowNarrowing.h's
/// signedParam uses for a signed-integer parameter, applied here to a
/// pointer-typed local/parameter instead.
const clang::ValueDecl *pointerVar(const clang::Expr *E);

/// True when E is a null pointer constant spelled `nullptr`, the
/// integer literal `0`, or the `NULL` macro (which clang lexes as
/// GNUNullExpr under `-std=c++`, or as CXXNullPtrLiteralExpr once
/// implicitly converted, depending on NULL's own macro definition) —
/// the provably-null initializer shape this unit reads. Anything else
/// declines rather than approximating: a call result, an arithmetic
/// expression, or a non-literal identifier is not a compile-time-known
/// null pointer constant.
bool isNullPointerConstantExpr(const clang::Expr *E);

/// True when Var is a ParmVarDecl whose ORIGINAL (pre-decay) type is an
/// array type — `int32_t arr[3]` in a parameter list decays to
/// `int32_t*` ([dcl.fct]'s own array-to-pointer adjustment), but
/// getOriginalType() retains the array spelling the declaration wrote.
/// A named array parameter's decayed pointer always designates the
/// first element of the caller's real array storage — [conv.array]:
/// the decay yields "a pointer to the first element," never a null
/// pointer, since the parameter names an actual array object passed by
/// the caller (an array itself, unlike a pointer, cannot be null).
bool isArrayDecayParam(const clang::ValueDecl *Var);

/// True when Var is a `char**`/`char*[]`-typed ParmVarDecl named
/// `argv` — [basic.start.main] (specifications/cpp/source/basic.tex):
/// "argv[0] through argv[argc-1] ... shall be pointers to the initial
/// characters of null-terminated multibyte strings" — every element
/// UP TO argc is a non-null pointer by the standard's own guarantee on
/// the real `main` function's own parameter. A7.seed.boundary's own
/// `argv_tail(int argc, char** argv)` applies the identical guarantee
/// by the same argc/argv NAMING convention to a non-`main` function
/// that documents itself as reading the process's argument list — read
/// by parameter name here (the same "read the value a set rides on"
/// discipline this unit's other seed recognizers take), not restricted
/// to literally being named `main`, since the construct this fixture
/// exercises is the CONVENTION, not the one entry-point function.
bool isArgvParam(const clang::ValueDecl *Var);

/// True when E, peeled of casts/parens, is `&Name` — a
/// UnaryOperator(UO_AddrOf) whose operand peels to a DeclRefExpr —
/// returning the named ValueDecl. The raw-pointer twin of
/// LocalEscape.cpp's own addressOfTarget, restated here since this
/// unit has no shared header with that one for it.
const clang::ValueDecl *addressOfTargetVar(const clang::Expr *E);

/// True when Var is a raw-pointer local somewhere assigned `&innerLocal`
/// — anywhere in Body — where innerLocal is itself declared inside a
/// CompoundStmt nested directly in Body's own top-level statement list
/// (a block-scope local). This is LocalEscape.cpp's own
/// findBlockScopeEscape construct: an outer pointer set to a nested
/// block's local's address dangles once that block closes
/// ([basic.stc.auto]) — a decided fire this unit's own null axis does
/// not name (the pointer is a valid, non-null address; the defect is
/// its pointee's lifetime, not its nullness). Dereferencing it is
/// LocalEscape.cpp's own verdict; staying silent here avoids
/// re-reporting the SAME site under this unit's less specific
/// "may be nullptr" wording — the same "another unit already owns this
/// exact construct" posture isWeakPointerLockResult's own doc comment
/// states for a `.lock()` result.
bool isEverAssignedInnerBlockAddress(const clang::CompoundStmt &Body,
                                     const clang::ValueDecl &Var);

/// True when E is `<array-param> + <literal>` (either operand order)
/// for a fixed-size array parameter, std::nullopt when E is not this
/// shape at all (nothing to say about it either way — a call result,
/// a non-array-param base, a non-literal offset), true when the
/// literal offset is strictly less than the array's own declared
/// bound ([expr.add]'s in-bounds case — the pointer arithmetic's own
/// provably-non-null reading below), false when it is not (an offset
/// AT or beyond the bound — a valid POINTER VALUE per [expr.add] but
/// not a null question this unit has a premise for either way;
/// GuardedIndex.cpp's own out-of-bounds-index axis reads that case, so
/// a caller seeing false here should decline rather than assert
/// Unknown-and-fire).
std::optional<bool> arrayDecayOffsetInBounds(const clang::Expr *E);

/// True when E is `&x` (the address-of operator), `new T(...)`, or
/// `<array-param> + <literal>` where the literal sits within the
/// declared array's own bound (arrayDecayOffsetInBounds) — three
/// provably-non-null initializer shapes this unit reads. The address
/// of a named object and a successful (non-throwing, non-nothrow)
/// `new` both yield a pointer that is never the null pointer value by
/// construction: `&` names an existing object ([expr.unary.op]'s own
/// operand requirement is an lvalue naming a real entity), and a
/// throwing `new` either returns a valid pointer or throws — it never
/// returns null (only a `nothrow` new can, and that overload is a
/// different construct this unit does not read). `arr + k` for a
/// fixed-size array parameter `T arr[N]` with a literal offset `0 <=
/// k < N` is [expr.add]'s own in-bounds pointer arithmetic — the
/// result designates an element of the SAME array object arr's own
/// decayed pointer already provably designates, so it is non-null for
/// the same [conv.array] reason.
bool isNonNullConstructorExpr(const clang::Expr *E);

/// The null-state one initializer/assignment RHS contributes: Null for
/// a null pointer constant, NonNull for `&x`/`new T`, Unknown for
/// anything else (a call result, a bare parameter read, ...) — the
/// same three-way split GuardedDivide.cpp's divisor-window read takes,
/// specialized to nullness instead of an integer window.
NullState stateOfInitializer(const clang::Expr *RHS);

/// Derives Var's null-state at UseLoc by reading its declaration
/// initializer and every plain `=` reassignment inside Body's own
/// top-level statement list that textually precedes UseLoc — the same
/// straight-line, single-level, no-loop, no-aliasing scope
/// WindowNarrowing.h's localVarWindowAtUse documents for an integer
/// window, applied here to a pointer's nullness instead. A later
/// assignment replaces the state a declaration/earlier assignment
/// carried (sequential reassignment, not a join): `T* p = nullptr; p =
/// &x;` derives NonNull at any use after the second statement. Nothing
/// after UseLoc is read, and only Body's own top-level statements are
/// walked (an assignment inside a nested block is not read — the same
/// "mirrors the fixture's own shape" scope hasDominatingZeroGuard
/// takes, not a general dominance computation).
NullState localVarNullStateAtUse(const clang::CompoundStmt &Body,
                                 const clang::VarDecl &Var,
                                 clang::SourceLocation UseLoc,
                                 clang::SourceManager &SM);

} // namespace null_dereference
} // namespace clang::tidy::refined

#endif
