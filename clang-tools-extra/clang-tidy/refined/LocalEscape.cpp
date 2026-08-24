//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "LocalEscape.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>

namespace clang::tidy::refined {

namespace {

/// True for a VarDecl/ParmVarDecl this unit reads as designating
/// automatic storage that ends at Function's return — a block-scope
/// local (VarDecl::isLocalVarDecl(), not static/thread_local/extern,
/// which isLocalVarDecl already excludes) or a BY-VALUE ParmVarDecl of
/// Function itself. [basic.stc.auto] (basic.tex line 4449-4462)
/// states both spans end no later than the function's own return: "The
/// storage for such variables lasts until the block in which they are
/// created exits ... The storage for a function parameter lasts until
/// immediately after its destruction." A REFERENCE-typed parameter
/// (`T &p`) is excluded outright: the parameter itself has no object of
/// its own that construct describes — it is a binding to whatever
/// object the CALLER passed, so returning it (by reference, or reading
/// its address) designates the caller's storage, not this function's.
/// This is the same "a parameter's address came from the caller"
/// reasoning the by-value-pointer case (Shape 4 in readReturn) already
/// takes, generalized to the reference-parameter shape too.
bool designatesOwnAutomaticStorage(const clang::ValueDecl *Decl,
                                    const clang::FunctionDecl *Function) {
  if (Decl->getType()->isReferenceType())
    return false;
  if (const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Decl))
    return Param->getDeclContext() == Function;
  if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Decl))
    return Var->isLocalVarDecl() && Var->getDeclContext() == Function;
  return false;
}

/// Peels casts/parens down to a DeclRefExpr, or nullptr.
const clang::DeclRefExpr *asDeclRef(const clang::Expr *E) {
  return clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
}

/// True when E is `&Name` — a UnaryOperator(UO_AddrOf) whose operand
/// peels to a DeclRefExpr — and returns the named ValueDecl.
const clang::ValueDecl *addressOfTarget(const clang::Expr *E) {
  const auto *UO =
      clang::dyn_cast<clang::UnaryOperator>(E->IgnoreParenImpCasts());
  if (!UO || UO->getOpcode() != clang::UO_AddrOf)
    return nullptr;
  const clang::DeclRefExpr *Ref = asDeclRef(UO->getSubExpr());
  return Ref ? Ref->getDecl() : nullptr;
}

/// Reads Body's own top-level statement list (the same
/// non-general-dominance, straight-line-only scope
/// UseAfterMove.cpp's findMoveThenUses and GuardedDivide.cpp's
/// hasDominatingZeroGuard already take) for a pointer LOCAL's most
/// recent `= &Name` assignment reaching UseLoc — a DeclStmt initializer
/// or a top-level plain `p = &Name;` — folding sequential reassignment
/// left to right, the same fold WindowNarrowing.cpp's
/// localVarWindowAtUse performs for an integer window. Returns the
/// address-of's own target ValueDecl, or nullptr when Pointer never
/// carries a straight-line `&Name` value reaching UseLoc (uninitialized,
/// assigned from something else, or assigned inside a branch/loop this
/// walk does not follow).
const clang::ValueDecl *
pointerCarriesAddressOfAtUse(const clang::CompoundStmt &Body,
                              const clang::VarDecl &Pointer,
                              clang::SourceLocation UseLoc,
                              clang::ASTContext &Context) {
  clang::SourceManager &SM = Context.getSourceManager();
  auto precedesUse = [&SM, UseLoc](clang::SourceLocation Loc) {
    return SM.isBeforeInTranslationUnit(Loc, UseLoc);
  };

  const clang::ValueDecl *Carried = nullptr;
  if (Pointer.hasInit())
    Carried = addressOfTarget(Pointer.getInit()->IgnoreParenImpCasts());

  for (const clang::Stmt *S : Body.body()) {
    if (!precedesUse(S->getBeginLoc()))
      break;
    if (clang::isa<clang::DeclStmt>(S))
      continue;
    const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S);
    if (!BO || BO->getOpcode() != clang::BO_Assign)
      continue;
    const clang::DeclRefExpr *LHS = asDeclRef(BO->getLHS());
    if (!LHS || LHS->getDecl() != &Pointer)
      continue;
    // A straight-line reassignment REPLACES the carried target,
    // exactly as localVarWindowAtUse's own sequential fold does — a
    // later plain assignment supersedes an earlier one rather than
    // joining with it. An RHS this unit does not read as `&Name`
    // (another pointer, a call result, nullptr) clears Carried: the
    // pointer no longer provably carries a local's address at this
    // point, so a later use reads as no-escape-recognized rather than
    // a stale target.
    Carried = addressOfTarget(BO->getRHS());
  }
  return Carried;
}

/// One recognized return site: either a decided fire (Target names the
/// escaping local/parameter) or a named decline (Construct names the
/// unread escape shape, Target is nullptr).
struct ReturnFinding {
  clang::SourceLocation Loc;
  const clang::ValueDecl *Target = nullptr;
  const char *DeclinedConstruct = nullptr;
};

/// True when Callee is a call expression whose argument list contains a
/// straight-line `&Name` naming one of Function's own locals/params —
/// the address is handed to an unmodeled callee, which this unit does
/// not follow into (it cannot read whether the callee stores, returns,
/// or discards that address).
bool callArgumentTakesLocalAddress(const clang::CallExpr *Call,
                                    const clang::FunctionDecl *Function) {
  for (const clang::Expr *Arg : Call->arguments()) {
    const clang::ValueDecl *Target = addressOfTarget(Arg);
    if (Target && designatesOwnAutomaticStorage(Target, Function))
      return true;
  }
  return false;
}

/// Reads one ReturnStmt's operand, either determining a fire/no-fire
/// verdict outright (the straight-line shapes) or naming a decline for
/// a recognized-but-unread escape construct. Returns std::nullopt when
/// the return does not touch a local's address at all (an ordinary
/// value return) — nothing to report either way.
std::optional<ReturnFinding> readReturn(const clang::ReturnStmt *Ret,
                                         const clang::FunctionDecl *Function,
                                         const clang::CompoundStmt &Body,
                                         clang::ASTContext &Context) {
  const clang::Expr *Operand = Ret->getRetValue();
  if (!Operand)
    return std::nullopt;
  Operand = Operand->IgnoreParenImpCasts();
  clang::SourceLocation Loc = Ret->getBeginLoc();

  // Shape 1: `return &local;` — a direct address-of.
  if (const clang::ValueDecl *Target = addressOfTarget(Operand)) {
    if (designatesOwnAutomaticStorage(Target, Function))
      return ReturnFinding{Loc, Target, nullptr};
    // The address of something this unit does not recognize as an
    // own local/parameter (a static, a global, a member) — not this
    // construct; nothing to report.
    return std::nullopt;
  }

  // Shape 2: a reference-typed return, `return name;`, naming a local
  // or parameter directly. A pointer/reference-typed PARAMETER
  // returned by value is read below (Shape 4) as the no-fire case;
  // this shape only fires when Function's OWN return type is a
  // reference AND the returned name is a local/parameter whose
  // storage the reference would outlive.
  if (Function->getReturnType()->isReferenceType()) {
    if (const clang::DeclRefExpr *Ref = asDeclRef(Operand)) {
      const clang::ValueDecl *Decl = Ref->getDecl();
      if (designatesOwnAutomaticStorage(Decl, Function))
        return ReturnFinding{Loc, Decl, nullptr};
    }
  }

  // Shape 3: `return p;` where p is a pointer LOCAL carrying a
  // straight-line `&local` value at this use (Shape 4, immediately
  // below, handles a pointer PARAMETER the same DeclRefExpr shape
  // would otherwise also match — a parameter is read as the no-fire
  // case since it does not designate this function's own storage).
  if (const clang::DeclRefExpr *Ref = asDeclRef(Operand)) {
    if (const auto *PointerVar = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (PointerVar->isLocalVarDecl() &&
          PointerVar->getType().getCanonicalType()->isPointerType()) {
        const clang::ValueDecl *Target = pointerCarriesAddressOfAtUse(
            Body, *PointerVar, Ref->getBeginLoc(), Context);
        if (Target && designatesOwnAutomaticStorage(Target, Function))
          return ReturnFinding{Loc, Target, nullptr};
        // A pointer local this unit cannot prove carries a local's
        // address at this use (uninitialized, assigned from a call,
        // or reassigned inside a branch/loop) is not a construct this
        // unit reads at all — nothing to report, the same
        // "unread shape reports nothing" posture
        // WindowNarrowing.cpp's own decline list takes.
        return std::nullopt;
      }
    }
    // Shape 4: a pointer/reference-typed PARAMETER returned by name —
    // it does not designate this function's own automatic storage
    // (the caller supplied it), so this is a determined fit, not a
    // fire. Falls through to "nothing to report" below.
    return std::nullopt;
  }

  // Shape 5 (decline): the address of a local handed to an unmodeled
  // call whose result is what gets returned — `return escape(&local);`
  // — this unit cannot read what the callee does with that address.
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Operand)) {
    if (callArgumentTakesLocalAddress(Call, Function))
      return ReturnFinding{Loc, nullptr, "call"};
    return std::nullopt;
  }

  // Shape 6 (decline): a member-access expression whose base is a
  // local this function owns AND whose named member is itself
  // pointer- or reference-typed — `return holder.p;` where `p` is
  // `int*`, `return holder->p;` — reading whatever that member field
  // carries is a container/member question this unit does not follow
  // into. A member read BY VALUE (`return holder.value;` where `value`
  // is `int`) is not this construct at all: an int copied out of a
  // local carries no address or reference anywhere, so it is not a
  // shape this unit's own scope (its header: "returning the address of
  // (or a reference to) its own local or parameter") reaches — that
  // row is an ordinary value return, ruled out here rather than
  // reported as an unread escape.
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Operand)) {
    clang::QualType MemberType = Member->getType().getCanonicalType();
    if (!MemberType->isPointerType() && !MemberType->isReferenceType())
      return std::nullopt;
    const clang::Expr *Base = Member->getBase()->IgnoreParenImpCasts();
    const clang::DeclRefExpr *BaseRef = asDeclRef(Base);
    if (BaseRef && designatesOwnAutomaticStorage(BaseRef->getDecl(), Function))
      return ReturnFinding{Loc, nullptr, "member"};
    return std::nullopt;
  }

  return std::nullopt;
}

} // namespace

void checkLocalEscapes(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  for (const clang::Stmt *S : Body->body()) {
    const auto *Ret = clang::dyn_cast<clang::ReturnStmt>(S);
    if (!Ret)
      continue;
    std::optional<ReturnFinding> Finding =
        readReturn(Ret, Function, *Body, Function->getASTContext());
    if (!Finding)
      continue;

    if (Finding->DeclinedConstruct) {
      std::string Message =
          std::string("undetermined: escape-through-") +
          Finding->DeclinedConstruct + "-not-derived";
      Report(Finding->Loc, Message);
      continue;
    }

    // The decided fire: Finding->Target's own storage
    // ([basic.stc.auto], basic.tex line 4449-4462) ends when
    // Function's block exits — at (or before) this very return — so
    // the pointer/reference this statement hands to the caller
    // designates storage that has already ended by the time the
    // caller can read it.
    Report(Finding->Loc,
           "local-escape: the returned pointer/reference designates "
           "automatic storage that ends at return");
  }
}

} // namespace clang::tidy::refined
