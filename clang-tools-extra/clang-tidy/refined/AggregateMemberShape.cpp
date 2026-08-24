//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "AggregateMemberShape.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "clang/AST/TypeBase.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {

namespace {

/// True when RD is declared in a system header (a libc++/libstdc++
/// installed header, per SourceManager::isInSystemHeader on the
/// RecordDecl's own location) — this unit's own collection scope
/// excludes every such type outright. `std::array<std::byte, N>`'s own
/// CXXRecordDecl (libc++'s array.h) IS an aggregate per
/// CXXRecordDecl::isAggregate() (no user constructors, its own single
/// `__elems_` member is public) — [dcl.init.aggr]'s definition, read
/// purely structurally, does not distinguish "a struct this
/// translation unit wrote" from "a struct the standard library shipped
/// with an exposition-only implementation member." Reading INTO
/// std::array's own `__elems_` (a library-internal name, not
/// [array.overview]'s own public interface) is exactly the shape
/// BinaryDataWindow.cpp already owns for std::array<std::byte,N> —
/// this unit's own construct is a translation unit's OWN aggregate
/// declarations, never a library-internal implementation detail one
/// level inside a standard container.
bool isSystemHeaderType(const clang::CXXRecordDecl &RD) {
  const clang::SourceManager &SM = RD.getASTContext().getSourceManager();
  return SM.isInSystemHeader(RD.getLocation());
}

/// True when RD is an aggregate per [dcl.init.aggr]'s own three-bullet
/// definition (declarations.tex line 5557-5567): no user-declared or
/// inherited constructors, no private/protected direct non-static data
/// members, no private/protected direct base classes, no virtual
/// functions or virtual base classes. CXXRecordDecl::isAggregate()
/// implements exactly this rule, so this unit reads it directly rather
/// than re-deriving it — but ONLY for a record this unit actually owns:
/// a system-header type (isSystemHeaderType) is excluded here at the
/// same recognition point, before any member is ever walked, the same
/// "excluded at collection time, not a named decline" posture
/// NullDereference.cpp's own `this`-rooted carve-out takes.
bool isAggregateType(const clang::CXXRecordDecl *RD) {
  return RD && RD->isAggregate() && !isSystemHeaderType(*RD);
}

/// True when FieldType's own TemplateSpecializationType (resolved
/// through ONE alias layer, the same one-layer peel
/// DeclaredRefinement.cpp's own asTemplateSpecialization takes for the
/// rfl::Pattern alias — Pattern.hpp:13-14's `using Pattern =
/// Validator<...>`) names a template in the `rfl::` namespace —
/// Validator, Literal, Pattern, or Size, every declared-refinement
/// shape DeclaredRefinement.cpp's own checkDeclaredRefinements reads.
/// A field of one of these types is DeclaredRefinement.cpp's own
/// construct, not this unit's: k-declared-refinements.cpp's Person::age
/// row (`rfl::Validator<int32_t, rfl::Minimum<0>, rfl::Maximum<130>>
/// age;`) has an initializer this unit would otherwise never even walk
/// (a declared FIELD, not a local aggregate's brace-init member) — but
/// o-declare.cpp's own rows apply the SAME rfl::Validator type to a
/// STRUCT MEMBER inside a local aggregate's own brace-init list, which
/// this unit's ordinary member walk DOES reach, double-reporting
/// "aggregate-member-call-result-not-derived" on a position
/// DeclaredJudgment already owns. Checked by NAMESPACE prefix
/// ("rfl::") rather than an exact name list, since any type this
/// library declares is this same construct's own surface, not a value
/// this unit was ever meant to read a window through.
///
/// PEELS ONE std::optional<T> LAYER FIRST (o-declare.cpp's own
/// declare.6 row, `years` typed `std::optional<rfl::Validator<int32_t,
/// rfl::Minimum<0>>>`): DeclaredRefinement.cpp's own recognition reads
/// straight through an rfl::Validator wrapped in std::optional
/// (declare.6's own "absent admitted, worn out of band, never a set
/// member" ruling) — a member whose declared type is
/// std::optional<rfl::...> is therefore STILL DeclaredRefinement.cpp's
/// own construct, not this unit's, exactly the same as the bare
/// rfl::-typed case above. Only ONE optional layer is peeled
/// (std::optional<std::optional<rfl::Validator<...>>> is not a shape
/// reflect-cpp's own real usage or this fork's fixtures state), the
/// same one-layer discipline the type-alias peel above already takes.
bool isDeclaredRefinementType(clang::QualType FieldType) {
  const auto *Spec = FieldType->getAs<clang::TemplateSpecializationType>();
  if (!Spec)
    return false;
  if (Spec->isTypeAlias()) {
    if (const auto *Aliased =
            Spec->getAliasedType()->getAs<clang::TemplateSpecializationType>())
      Spec = Aliased;
  }
  const clang::TemplateDecl *Template = Spec->getTemplateName().getAsTemplateDecl();
  if (!Template)
    return false;
  std::string QualifiedName = Template->getQualifiedNameAsString();
  if (QualifiedName == "std::optional") {
    if (Spec->template_arguments().size() != 1)
      return false;
    clang::QualType Inner = Spec->template_arguments()[0].getAsType();
    if (Inner.isNull())
      return false;
    const auto *InnerSpec = Inner->getAs<clang::TemplateSpecializationType>();
    if (!InnerSpec)
      return false;
    if (InnerSpec->isTypeAlias()) {
      if (const auto *Aliased = InnerSpec->getAliasedType()
                                     ->getAs<clang::TemplateSpecializationType>())
        InnerSpec = Aliased;
    }
    const clang::TemplateDecl *InnerTemplate =
        InnerSpec->getTemplateName().getAsTemplateDecl();
    if (!InnerTemplate)
      return false;
    std::string InnerQualifiedName = InnerTemplate->getQualifiedNameAsString();
    return llvm::StringRef(InnerQualifiedName).starts_with("rfl::");
  }
  return llvm::StringRef(QualifiedName).starts_with("rfl::");
}

/// One member position's own name, for the diagnostic: the field's
/// declared name if it has one, or "<index N>" for a positional
/// initializer past this unit's own name-reading (never happens for a
/// named-field aggregate, but keeps the message total).
std::string memberLabel(const clang::FieldDecl *Field, unsigned Index) {
  if (Field && !Field->getName().empty())
    return Field->getName().str();
  return "<index " + std::to_string(Index) + ">";
}

/// True when a member whose OWN declared type is plain `bool` (never
/// Validator-wrapped — a member of THAT shape is already skipped
/// wholesale by isDeclaredRefinementType before reportMemberValue is
/// ever reached) is fed an initializer of static type `bool`. Every
/// A4.* fixture's own doc comment states this ruling directly ("a
/// plain bool field admits it freely"): {true, false} is bool's own
/// complete value set, so ANY bool-typed expression — a comparison, a
/// logical and/or/not/xor, a call result statically typed bool — is
/// SAME-SORT membership into a two-element field with no narrower
/// window to derive, the determined path with nothing left to record
/// beyond the sort match itself. Read the same way BoolSortCrossing.cpp's
/// own isBoolType reads the bool sort, after IgnoreParenImpCasts (the
/// caller already strips the surrounding casts).
bool isPlainBoolMemberFedBoolExpr(const clang::FieldDecl *Field,
                                   const clang::Expr *Init) {
  if (!Field)
    return false;
  if (!Field->getType().getCanonicalType()->isBooleanType())
    return false;
  return Init->getType().getCanonicalType()->isBooleanType();
}

/// Reads Init's own window/length and records it, or names the ONE
/// genuine refusal — a call result. Handles, in order:
///   - an integer literal: the determined path unchanged from before —
///     a singleton window.
///   - a StringLiteral: not a value this unit refuses at all — its own
///     length is a compile-time-known non-negative window, the same
///     "how many code units" read StringIndexBounds.cpp's
///     literal_length row already takes for a std::string local,
///     applied here to a member's own initializer. Recorded with Sort
///     "std::string" per the coordinator's own naming.
///   - a DeclRefExpr naming a ParmVarDecl: signedIntegerWindow reads
///     the parameter's own declared-type window directly — a value TO
///     READ, not a refusal, the same operand reading
///     SignedOverflow.cpp's own operandWindow already performs for a
///     bare parameter.
///   - a DeclRefExpr naming a local VarDecl: localVarWindowAtUse
///     (WindowNarrowing.h) derives its own straight-line window at this
///     use site — the SAME reader CompoundAssignmentWindow.cpp/
///     SignedOverflow.cpp already call for a local operand.
///   - a nested InitListExpr (a nested aggregate member): recurses
///     through reportAggregateMembers itself (forward-declared above),
///     reading the nested aggregate's own CXXRecordDecl the same way
///     the outer VisitVarDecl does.
///   - anything else (a CallExpr, a CXXMemberCallExpr, an
///     unrecognized expression shape): the one genuine refusal,
///     "aggregate-member-call-result-not-derived" — a call's own return
///     value is not one of the shapes above, and this unit does not
///     attempt interprocedural reasoning to read it.
void reportMemberValue(
    clang::ASTContext &Context, const clang::CompoundStmt *EnclosingBody,
    const clang::FieldDecl *Field, const std::string &Label,
    const clang::Expr *Init,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// One InitListExpr, walked member-by-member against RD's own field
/// list in declaration order — the same order [dcl.init.aggr] states
/// ("the direct non-static data members ... in declaration order") for
/// BOTH a positional list (fields consumed in order) and a designated
/// list. `Sized s{.width = 5};` against `struct Sized { int32_t width;
/// int32_t height = 10; };` was VERIFIED by AST dump
/// (pnpm cpp:ast:dump, designated_omitted_member_has_literal_default)
/// to produce a TWO-entry InitListExpr (positions for BOTH width and
/// height, the same declaration-order completion this comment already
/// assumed) — but `height`'s own omitted-member slot is a
/// CXXDefaultInitExpr (per [class.base.init]p8/[dcl.init.aggr]p7's own
/// "implicitly used ... in aggregate initialization" wording), NOT an
/// ImplicitValueInitExpr. An earlier revision of this walk checked only
/// ImplicitValueInitExpr — a branch that consequently never matched at
/// all for a field WITH a default member initializer — so `height`'s
/// own CXXDefaultInitExpr fell through to reportMemberValue's catch-all
/// "call result" bucket, reported as
/// aggregate-member-call-result-not-derived on a position that was
/// never a call at all. Both node kinds are read here, in the order the
/// standard's own two clauses name them: ImplicitValueInitExpr for a
/// member with NO default member initializer at all (a scalar with no
/// `= value`, [dcl.init.aggr]'s plain "no corresponding initializer
/// clause" rule, copy-initialized from an empty list); CXXDefaultInitExpr
/// for a member that DOES declare one (unwrapped to its own getExpr(),
/// the already-rewritten initializing expression, then read through
/// reportMemberValue exactly as any other member position is — a
/// resolved default value is a value like any other, not a special
/// case needing its own literal-only branch).
void reportAggregateMembers(
    clang::ASTContext &Context, const clang::CompoundStmt *EnclosingBody,
    const clang::InitListExpr &List, const clang::CXXRecordDecl &RD,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  llvm::SmallVector<const clang::FieldDecl *, 8> Fields(RD.fields());

  for (unsigned Index = 0; Index < List.getNumInits() && Index < Fields.size();
       ++Index) {
    const clang::FieldDecl *Field = Fields[Index];

    // A field whose OWN declared type is an rfl:: template
    // (Validator/Literal/Pattern/Size) is DeclaredRefinement.cpp's own
    // construct, not this unit's — skip it entirely, no Report call at
    // all, the same "excluded at collection time" posture the
    // system-header exclusion above already takes. See
    // isDeclaredRefinementType's own comment for why.
    if (Field && isDeclaredRefinementType(Field->getType()))
      continue;

    const clang::Expr *Init = List.getInit(Index)->IgnoreParenImpCasts();
    std::string Label = memberLabel(Field, Index);

    if (const auto *DefaultInit =
            clang::dyn_cast<clang::CXXDefaultInitExpr>(Init)) {
      // A member with its own default member initializer, used because
      // this position had no corresponding initializer clause —
      // read through to the already-rewritten expression exactly as
      // any other member value.
      reportMemberValue(Context, EnclosingBody, Field, Label,
                        DefaultInit->getExpr()->IgnoreParenImpCasts(), Report);
      continue;
    }

    if (llvm::isa<clang::ImplicitValueInitExpr>(Init)) {
      // No corresponding initializer clause reached this position, AND
      // the field declares no default member initializer of its own
      // (a plain scalar with no `= value`) — [dcl.init.aggr]'s own
      // rule copy-initializes from an empty list, i.e. VALUE-
      // INITIALIZES the member ([dcl.init.general]p8's own "if T is a
      // (possibly cv-qualified) non-union class type ... the object is
      // default-initialized ... otherwise, the object is
      // zero-initialized" for a scalar member with no user-provided
      // default). A fixed-width signed integer member zero-initializes
      // to the exact value 0 ([dcl.init.general]p6's own "zero-
      // initialization ... produces ... the value 0"): the same
      // determined singleton window an explicit `= 0` literal member
      // already records, generalizing the C7.create precedent (a bare
      // `bool empty = true;` default member initializer serving an
      // omitted position, read through CXXDefaultInitExpr above) past
      // "the field HAS a default initializer" to "the field has NONE,
      // and its own zero-initialized value is still fully known."
      if (Field) {
        if (std::optional<SignedWindow> Window =
                signedIntegerWindow(Context, Field->getType())) {
          recordRefinedWindow(Init->getSourceRange(), SignedWindow{0, 0},
                              Field->getType().getAsString());
          continue;
        }
      }
      Report(List.getBeginLoc(),
             "undetermined: aggregate-member-default-not-derived (member " +
                 Label +
                 " has no corresponding initializer and no default member "
                 "initializer of its own)");
      continue;
    }

    reportMemberValue(Context, EnclosingBody, Field, Label, Init, Report);
  }
}

void reportMemberValue(
    clang::ASTContext &Context, const clang::CompoundStmt *EnclosingBody,
    const clang::FieldDecl *Field, const std::string &Label,
    const clang::Expr *Init,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  std::string FieldType = Field ? Field->getType().getAsString() : "";

  // An integer literal — the determined path unchanged from before: a
  // singleton window, the same no-diagnostic-on-success shape
  // SignedOverflow.cpp/GuardedIndex.cpp both take.
  if (std::optional<int64_t> Value = integerLiteralValue(Init)) {
    recordRefinedWindow(Init->getSourceRange(), SignedWindow{*Value, *Value},
                        FieldType);
    return;
  }

  // A string literal member — a value to read, not a refusal: its own
  // length is compile-time-known, the same non-negative-and-exact
  // length read StringIndexBounds.cpp's literal_length row already
  // takes for a std::string local's own literal initializer.
  if (const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Init)) {
    int64_t Length = static_cast<int64_t>(Literal->getLength());
    recordRefinedWindow(Init->getSourceRange(), SignedWindow{Length, Length},
                        "std::string");
    return;
  }

  // A DeclRefExpr — read through to the referenced declaration's own
  // window rather than refused, the same operand-reading
  // SignedOverflow.cpp's own operandWindow already performs.
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Init)) {
    if (const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl())) {
      if (std::optional<SignedWindow> Window =
              signedIntegerWindow(Context, Param->getType())) {
        recordRefinedWindow(Init->getSourceRange(), *Window, FieldType);
        return;
      }
    }
    if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Local->isLocalVarDecl() && EnclosingBody) {
        if (std::optional<SignedWindow> Window = localVarWindowAtUse(
                Context, *EnclosingBody, *Local, Init->getBeginLoc())) {
          recordRefinedWindow(Init->getSourceRange(), *Window, FieldType);
          return;
        }
      }
    }
    // Neither reader answered (an unrecognized declaration kind, or
    // localVarWindowAtUse's own decline — see its doc comment for the
    // shapes it does not attempt); this position is genuinely a value
    // this unit cannot yet read, not a call result, so it still counts
    // as the same named remainder a call result gets: the value is
    // present but not derivable by any reader this unit has — UNLESS
    // the member is plain bool and this DeclRefExpr is itself
    // bool-typed (`Flag f{.ok = b};` with `b: bool`), in which case
    // membership is the whole determination and no window is owed.
    if (isPlainBoolMemberFedBoolExpr(Field, Init))
      return;
    Report(Init->getBeginLoc(),
           "undetermined: aggregate-member-value-not-derived (member " +
               Label + "'s initializer reads a declaration whose own "
               "window this unit cannot derive)");
    return;
  }

  // A nested aggregate — recurse through the same member-by-member
  // read, the same "each key wears what its value means" shape applied
  // one level deeper.
  if (const auto *NestedList = clang::dyn_cast<clang::InitListExpr>(Init)) {
    const clang::CXXRecordDecl *NestedRD =
        Field ? Field->getType()->getAsCXXRecordDecl() : nullptr;
    if (NestedRD && isAggregateType(NestedRD)) {
      reportAggregateMembers(Context, EnclosingBody, *NestedList, *NestedRD,
                             Report);
      return;
    }
    // Not a recognized nested aggregate (Field's own type is not an
    // aggregate class, or Field is null) — falls through to the
    // call-result-shaped refusal below, since this shape is likewise
    // not one of the readable forms.
  }

  // Everything else — a CallExpr, a CXXMemberCallExpr, a bool literal,
  // a comparison/logical/xor expression, an unrecognized expression
  // shape — is the ONE genuine refusal EXCEPT when the member is plain
  // bool and Init is itself bool-typed: {true, false} is bool's own
  // complete value set, so any bool-typed initializer (`!true`, `a &&
  // b`, `true != true`, a predicate call's own bool result) is
  // same-sort membership into the field with no window left to derive
  // — the determined path, no Report call. A call's own return value
  // otherwise is not a shape this unit reads, and no interprocedural
  // reasoning is attempted to derive it.
  if (isPlainBoolMemberFedBoolExpr(Field, Init))
    return;
  Report(Init->getBeginLoc(),
         "undetermined: aggregate-member-call-result-not-derived (member " +
             Label + "'s initializer is a call result, not a value this "
             "unit reads)");
}

/// One RecursiveASTVisitor collecting every local VarDecl of aggregate
/// class type initialized by a brace InitListExpr — positional or
/// designated, read the same way per reportAggregateMembers's own
/// comment. Carries the enclosing function's own ASTContext and
/// top-level CompoundStmt body so a member DeclRefExpr naming a local
/// can be handed to localVarWindowAtUse (WindowNarrowing.h), the same
/// Context/Body pair SignedOverflow.cpp's own AdditionCollector already
/// carries for the identical reason.
class AggregateCollector
    : public clang::RecursiveASTVisitor<AggregateCollector> {
public:
  AggregateCollector(
      clang::ASTContext &Context, const clang::CompoundStmt *EnclosingBody,
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Context(Context), EnclosingBody(EnclosingBody), Report(Report) {}

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->isLocalVarDecl() || !Var->hasInit())
      return true;

    const auto *List =
        clang::dyn_cast<clang::InitListExpr>(Var->getInit()->IgnoreImplicit());
    if (!List)
      return true;

    const clang::CXXRecordDecl *RD = Var->getType()->getAsCXXRecordDecl();
    if (!isAggregateType(RD))
      return true;

    reportAggregateMembers(Context, EnclosingBody, *List, *RD, Report);
    return true;
  }

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt *EnclosingBody;
  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
};

} // namespace

void checkAggregateMemberShapes(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  AggregateCollector Collector(Function->getASTContext(), Body, Report);
  Collector.TraverseStmt(Function->getBody());
}

} // namespace clang::tidy::refined
