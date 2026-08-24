//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "PairConstructionWindow.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True for a CXXRecordDecl whose qualified canonical name is
/// std::pair — read by name, mirroring NullDereference.cpp's
/// isSmartPointerRecord/OptionalNarrowing.cpp's isOptionalRecord
/// exactly.
bool isPairRecord(const clang::CXXRecordDecl *Record) {
  return Record && Record->getQualifiedNameAsString() == "std::pair";
}

/// Peels E down through every wrapper node that carries no judgment of
/// its own — parens, implicit casts, ExprWithCleanups (a full-
/// expression's own destructor-cleanup wrapper, near-universal around
/// a class-typed construction), MaterializeTemporaryExpr (a prvalue
/// materialized for reference/structured-binding use), AND a
/// CXXConstructExpr whose own constructor is a COPY or MOVE
/// constructor with exactly one argument (a pure "materialize a copy"
/// node — OptionalNarrowing.cpp's own fullyPeeled carries the identical
/// rule, restated here since this file has no dependency on that one).
/// `pnpm cpp:ast:dump` on structured_binding_first_name (p-surface-g.cpp)
/// proved this exact shape is load-bearing, not merely defensive: a
/// structured binding's own DecompositionDecl initializer is NOT a bare
/// DeclRefExpr to `p` — it is `std::pair`'s own COPY CONSTRUCTOR
/// (`CXXConstructExpr 'void (const pair<int, int> &) noexcept'`)
/// wrapping an ImplicitCastExpr(NoOp) around the DeclRefExpr to `p`;
/// without peeling through that copy-constructor node, the 2-argument-
/// constructor check below never even reaches the DeclRefExpr-
/// indirection branch. `std::pair<int32_t,int32_t> p(40, 41);`'s own
/// two element arguments are each further wrapped in a
/// MaterializeTemporaryExpr (already handled above) around the
/// IntegerLiteral. Loops since these wrappers can nest arbitrarily
/// deep.
const clang::Expr *fullyPeeled(const clang::Expr *E) {
  for (;;) {
    const clang::Expr *Start = E;
    E = E->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E)) {
      E = Cleanups->getSubExpr();
    } else if (const auto *Materialize =
                   clang::dyn_cast<clang::MaterializeTemporaryExpr>(E)) {
      E = Materialize->getSubExpr();
    } else if (const auto *Construct =
                   clang::dyn_cast<clang::CXXConstructExpr>(E)) {
      // A single-argument CXXConstructExpr that MATERIALIZES A COPY —
      // read two ways (OptionalNarrowing.cpp's own fullyPeeled carries
      // the identical dual check, restated here since this file has no
      // dependency on that one): (a) the general [class.copy] rule
      // (Ctor->isCopyOrMoveConstructor()), or (b) the constructed
      // TYPE's own canonical record matches the single argument's own
      // canonical record type exactly — a copy/move/converting-from-
      // same-type construction has no independent judgment of its own
      // regardless of which constructor overload Sema picked.
      // std::pair's own `void (const pair<int,int>&) noexcept` copy
      // constructor (proved via `pnpm cpp:ast:dump` on
      // structured_binding_first_name, p-surface-g.cpp) is exactly
      // this shape either way.
      const clang::CXXConstructorDecl *Ctor = Construct->getConstructor();
      bool IsCopyLike = false;
      if (Construct->getNumArgs() == 1 && Ctor) {
        if (Ctor->isCopyOrMoveConstructor()) {
          IsCopyLike = true;
        } else {
          clang::QualType ConstructedType =
              Construct->getType().getCanonicalType().getUnqualifiedType();
          clang::QualType ArgType = Construct->getArg(0)
                                         ->getType()
                                         .getCanonicalType()
                                         .getUnqualifiedType();
          if (ConstructedType == ArgType)
            IsCopyLike = true;
        }
      }
      if (IsCopyLike)
        E = Construct->getArg(0);
    }
    if (E == Start)
      return E;
  }
}

/// The two literal arguments a recognized `std::pair<T1, T2> p(x, y);`
/// (or `p{x, y};`) declaration's own CXXConstructExpr carries, or
/// std::nullopt when Var's initializer is not that shape (a call
/// result, std::make_pair, a non-literal argument, more or fewer than
/// two arguments). Indirection through a bare DeclRefExpr is followed
/// (recursively, guarded against direct self-reference): when Var's
/// own initializer is a DeclRefExpr naming ANOTHER local VarDecl (the
/// shape a structured binding's own exposition-only variable `e`
/// takes, [dcl.struct.bind]: "auto [a, b] = p;" — `e`'s own initializer
/// is `p` itself, not a fresh CXXConstructExpr), this function reads
/// THAT variable's own construction instead — the same "read the value
/// a set rides on" indirection WindowNarrowing.h's own
/// assignedValueWindow takes for a `Var = OtherParam;` assignment.
std::optional<std::pair<int64_t, int64_t>>
pairLiteralArgsOf(const clang::VarDecl &Var) {
  const clang::Expr *Init = Var.getAnyInitializer();
  if (!Init)
    return std::nullopt;
  Init = fullyPeeled(Init);

  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Init)) {
    if (const auto *Other = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Other != &Var && Other->isLocalVarDecl())
        return pairLiteralArgsOf(*Other);
    }
    return std::nullopt;
  }

  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
  if (!Construct || Construct->getNumArgs() != 2)
    return std::nullopt;
  std::optional<int64_t> First =
      integerLiteralValue(fullyPeeled(Construct->getArg(0)));
  std::optional<int64_t> Second =
      integerLiteralValue(fullyPeeled(Construct->getArg(1)));
  if (!First || !Second)
    return std::nullopt;
  return std::make_pair(*First, *Second);
}

struct MemberRead {
  const clang::MemberExpr *Member;
  const clang::VarDecl *PairVar;
  bool IsFirst;
};

class PairMemberCollector : public clang::RecursiveASTVisitor<PairMemberCollector> {
public:
  bool VisitMemberExpr(clang::MemberExpr *Member) {
    const auto *Field = clang::dyn_cast<clang::FieldDecl>(Member->getMemberDecl());
    if (!Field)
      return true;
    llvm::StringRef Name = Field->getName();
    bool IsFirst = Name == "first";
    bool IsSecond = Name == "second";
    if (!IsFirst && !IsSecond)
      return true;
    if (!isPairRecord(clang::dyn_cast<clang::CXXRecordDecl>(Field->getParent())))
      return true;

    const clang::Expr *Base = fullyPeeled(Member->getBase());
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Base);
    const auto *Var = Ref ? clang::dyn_cast<clang::VarDecl>(Ref->getDecl()) : nullptr;
    if (!Var || !Var->isLocalVarDecl())
      return true;

    Reads.push_back({Member, Var, IsFirst});
    return true;
  }

  std::vector<MemberRead> Reads;
};

/// True for a local (non-static, block-scope) DecompositionDecl —
/// mirrors PairMemberCollector's own Var->isLocalVarDecl() check,
/// restricting this unit to the same single-function, no-aliasing
/// scope every other unit in this directory takes.
bool isLocalDecomposition(const clang::DecompositionDecl &Decl) {
  return Decl.isLocalVarDecl();
}

struct BindingRead {
  const clang::BindingDecl *Binding;
  const clang::VarDecl *PairVar;
  unsigned Index;
};

class DecompositionCollector
    : public clang::RecursiveASTVisitor<DecompositionCollector> {
public:
  bool VisitDecompositionDecl(clang::DecompositionDecl *Decl) {
    if (!isLocalDecomposition(*Decl))
      return true;
    // getNonReferenceType() strips a `auto& [a, b] = p;` reference down
    // to the pair's own record type — a plain `auto [a, b] = p;`
    // (already non-reference per [dcl.struct.bind]'s own note, "E is
    // never a reference type") passes through unchanged either way.
    if (!isPairRecord(
            Decl->getType().getNonReferenceType()->getAsCXXRecordDecl()))
      return true;
    llvm::ArrayRef<clang::BindingDecl *> Bindings = Decl->bindings();
    if (Bindings.size() != 2)
      return true; // A std::pair always decomposes to exactly two — a
                    // mismatched count here means this VarDecl is not
                    // truly std::pair-shaped despite the name check
                    // (should not occur; skipped defensively).
    for (unsigned I = 0; I < Bindings.size(); ++I)
      Reads.push_back({Bindings[I], Decl, I});
    return true;
  }

  std::vector<BindingRead> Reads;
};

} // namespace

void checkPairConstructionWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  clang::ASTContext &Context = Function->getASTContext();

  PairMemberCollector Collector;
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));

  for (const MemberRead &Read : Collector.Reads) {
    clang::SourceLocation Loc = Read.Member->getBeginLoc();

    std::optional<std::pair<int64_t, int64_t>> Args =
        pairLiteralArgsOf(*Read.PairVar);
    if (!Args) {
      Report(Loc, "undetermined: pair-construction-not-derived (the "
                  "pair's own declaration is not a two-literal-argument "
                  "construction)");
      continue;
    }

    clang::QualType MemberType = Read.Member->getType();
    if (!signedIntegerWindow(Context, MemberType)) {
      Report(Loc, "undetermined: pair-element-not-integer-window (this "
                  "element's type is not a fixed-width signed integer)");
      continue;
    }

    int64_t Value = Read.IsFirst ? Args->first : Args->second;
    recordRefinedWindow(Read.Member->getSourceRange(),
                        SignedWindow{Value, Value},
                        MemberType.getAsString());
  }
}

void checkStructuredBindings(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  clang::ASTContext &Context = Function->getASTContext();

  DecompositionCollector Collector;
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));

  for (const BindingRead &Read : Collector.Reads) {
    clang::SourceLocation Loc = Read.Binding->getLocation();

    std::optional<std::pair<int64_t, int64_t>> Args =
        pairLiteralArgsOf(*Read.PairVar);
    if (!Args) {
      Report(Loc, "undetermined: pair-construction-not-derived (the "
                  "pair's own declaration is not a two-literal-argument "
                  "construction)");
      continue;
    }

    clang::QualType BindingType = Read.Binding->getType();
    if (!signedIntegerWindow(Context, BindingType)) {
      Report(Loc, "undetermined: pair-element-not-integer-window (this "
                  "element's type is not a fixed-width signed integer)");
      continue;
    }

    int64_t Value = Read.Index == 0 ? Args->first : Args->second;
    recordRefinedWindow(Read.Binding->getSourceRange(),
                        SignedWindow{Value, Value},
                        BindingType.getAsString());
  }
}

} // namespace clang::tidy::refined
