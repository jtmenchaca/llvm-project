//
// Content window a held `!Opt.has_value() || <*Opt comparisons>` guard
// proves for the non-empty case. Deref comparison helpers stay private.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_OPTIONALDEREF_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_OPTIONALDEREF_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// True when QT (canonicalized, non-reference) is std::optional<T> for
/// some T — the one record this module's presence rule
/// (optionalGuardProvesPresent / optionalPresenceNotEstablished) reads;
/// a container iterator over the SAME `*x`/`x->m` syntax is a different
/// record and takes NullDereference/Guards.h's not-end rule instead.
bool isOptionalRecordType(clang::QualType QT);

/// The content window a held `!Opt.has_value() || <conjunction of
/// *Opt comparisons>` guard proves for the NON-EMPTY case. std::nullopt
/// when Cond is not that shape or no conjunct reads.
std::optional<SignedWindow>
optionalContentWindowOf(const clang::Expr *Cond, const clang::ValueDecl *Opt,
                        SignedWindow Base);

/// True when Cond proves Opt contains a value — `opt`,
/// `opt.has_value()`, or either as a conjunct of an `&&` chain.
/// [optional.observe] (utilities.tex line 4483-4484, 4498-4499): both
/// operator bool() and has_value() return "true if and only if *this
/// contains a value".
bool optionalGuardProvesPresent(const clang::Expr *Cond,
                                const clang::ValueDecl *Opt);

/// True when NO enclosing fact proves Opt present — neither a TRUE
/// fact reading optionalGuardProvesPresent directly (`opt` /
/// `opt.has_value()` held true) NOR a FALSE fact whose own condition is
/// presence's negation (`{!opt.has_value(), Truth=false}`, the else-arm
/// of `if (!opt.has_value()) {...} else {...}` — [optional.observe]'s
/// exact gate makes that arm's opt present the same way a true
/// has_value() fact would). Opt's presence at this site is either
/// UNKNOWN (no guard at all) or PROVABLY ABSENT (a true `!opt` /
/// `!opt.has_value()` fact, or a false `opt`/`opt.has_value()` fact —
/// utilities.tex line 4483-4484 and 4498-4499: both operator bool() and
/// has_value() are exact, so either negation holds for the empty state
/// and no other). In EITHER case there is no contained object
/// established here to judge a numeric window against; the site is not
/// collected at all, the same way a dead guard's then-branch collects
/// no sites, and the presence refusal OptionalNarrowing.cpp already
/// reports at the same read is the site's complete answer.
bool optionalPresenceNotEstablished(
    const clang::ValueDecl *Opt,
    const std::vector<GuardFact> &EnclosingConditions);

/// Shape-only: when E is `*opt` or `opt.value()` for a std::optional<T>
/// name, the ValueDecl that name refers to; otherwise nullptr. `*opt` on
/// a std::optional is a CXXOperatorCallExpr (OO_Star), NOT the
/// UnaryOperator a raw pointer's `*p` is — measured, not assumed.
const clang::ValueDecl *optionalDerefTarget(const clang::Expr *E);

/// `*Opt`'s flowing window: the contained type's own range
/// ([basic.fundamental]) narrowed by every `*Opt <op> literal` conjunct
/// among the TRUE enclosing facts. std::nullopt when Opt's contained
/// type is not a fixed-width signed integer type.
///
/// Presence is NOT this reader's question — it is
/// OptionalNarrowing.cpp's, which reports the refusal at the same read
/// when no guard proves has_value(). This reader answers only "what
/// values can the contained object hold here", so a row whose presence
/// is already established still gets its declared judgment rather than
/// going undetermined for want of a window.
std::optional<SignedWindow>
optionalDerefWindow(clang::ASTContext &Context, const clang::ValueDecl *Opt,
                    const std::vector<GuardFact> &EnclosingConditions);

/// True when Var is a local std::optional whose own declaration
/// initializer proves it EMPTY — `std::optional<T> opt;` (the default
/// constructor) or `std::optional<T> opt = std::nullopt;` (the
/// nullopt_t constructor). [optional.ctor] gives both the postcondition
/// "*this does not contain a value". Nothing else is read as empty.
bool isProvablyEmptyOptionalLocal(const clang::ValueDecl *Var);

/// One `opt->member` read on a std::optional<T> name: the optional's own
/// ValueDecl and the member being read. `opt->a` is a MemberExpr (arrow)
/// whose BASE is a CXXOperatorCallExpr (OO_Arrow) on the optional
/// receiver — [optional.observe] gives operator->() its own
/// `constexpr const T* operator->() const` signature, so clang spells the
/// member access over that call's pointer result. Both fields are
/// nullptr when E is not that shape.
struct OptionalArrowRead {
  const clang::ValueDecl *Opt = nullptr;
  const clang::ValueDecl *Member = nullptr;
};
OptionalArrowRead optionalArrowTarget(const clang::Expr *E);

/// `Opt->Member`'s flowing window: the member's own declared type range,
/// narrowed by every `Opt->Member <op> literal` conjunct among the TRUE
/// enclosing facts — the arrow twin of optionalDerefWindow, and like it,
/// answering only what values the member can hold. Presence stays
/// OptionalNarrowing.cpp's question.
std::optional<SignedWindow>
optionalArrowWindow(clang::ASTContext &Context, const OptionalArrowRead &Read,
                    const std::vector<GuardFact> &EnclosingConditions);

/// The name an overloaded `*receiver` read designates, for ANY class
/// receiver — a container iterator as much as a std::optional. `*it` is
/// a CXXOperatorCallExpr(OO_Star), never the UnaryOperator a raw
/// pointer's `*p` is. nullptr when E is not that shape over a named
/// receiver.
const clang::ValueDecl *overloadedStarTarget(const clang::Expr *E);

/// `*Receiver`'s flowing window: the values the read can produce, taken
/// from the operator*() call's own RETURN type ([iterator.requirements
/// .general] gives a dereferenceable iterator's `*i` its reference
/// type), narrowed by every `*Receiver <op> literal` conjunct among the
/// TRUE enclosing facts.
///
/// Whether the receiver is dereferenceable at all is a separate
/// question this reader does not answer — OptionalNarrowing.cpp owns it
/// for an optional, NullDereference.cpp's not-end guard reading for an
/// iterator — so a read whose validity is already established still
/// gets its declared judgment rather than going undetermined for want
/// of a window.
std::optional<SignedWindow>
overloadedStarWindow(clang::ASTContext &Context, const clang::Expr *Read,
                     const clang::ValueDecl *Receiver,
                     const std::vector<GuardFact> &EnclosingConditions);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
