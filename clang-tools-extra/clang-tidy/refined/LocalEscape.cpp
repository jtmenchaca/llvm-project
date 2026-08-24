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
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringRef.h"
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
/// escaping local/parameter, using the generic "automatic storage"
/// wording unless Message is set) or a named decline (Construct names
/// the unread escape shape, Target is nullptr). Message, when set,
/// overrides the generic fire wording entirely (Shape 7's own iterator-
/// into-local-container fire names the CONTAINER by kind, the same
/// "not the generic wording" need the block-scope escape's own
/// IsView/ContainerWord split has).
struct ReturnFinding {
  clang::SourceLocation Loc;
  const clang::ValueDecl *Target = nullptr;
  const char *DeclinedConstruct = nullptr;
  std::string Message;
};

/// The bare container word this unit's own message names for T's
/// canonical record — "vector" for std::vector, the only container
/// word this unit currently reads (over both the block-scope escape's
/// own std::span-construction shape and Shape 7's own iterator-return
/// shape below). Any other class-typed argument falls through to
/// empty: callers read an empty word as "not a recognized container,"
/// the same "unread shape reports nothing new" posture the rest of
/// this unit takes for a construct beyond its own named list.
llvm::StringRef containerWordFor(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return llvm::StringRef();
  if (Record->getQualifiedNameAsString() == "std::vector")
    return "vector";
  return llvm::StringRef();
}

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

/// True when Call is `Receiver.begin()`/`.end()`/`.rbegin()`/`.rend()`/
/// `.cbegin()`/`.cend()` — a member call by one of the six ordinary
/// [container.requirements] iterator-producing method names, matched by
/// identifier the same way LockDiscipline.cpp's own
/// plainMethodCallReceiver reads "lock"/"unlock"/"try_lock" — whose
/// implicit object argument is a local, own-automatic-storage container
/// this function declares directly (designatesOwnAutomaticStorage).
/// [container.requirements.general]'s own iterator contract ties every
/// iterator's validity to its underlying container's own storage; once
/// that container's storage ends ([basic.stc.auto]), an iterator into
/// it designates ended storage the identical way a returned pointer
/// into a local does — Shape 4a's own decided fire, checked BEFORE
/// Shape 5's generic unmodeled-call decline (a CXXMemberCallExpr IS-A
/// CallExpr, so Shape 5 would otherwise intercept this exact shape
/// under its own less specific "call" decline).
const clang::ValueDecl *
iteratorIntoOwnContainerTarget(const clang::Expr *Operand,
                                const clang::FunctionDecl *Function) {
  const auto *Call =
      clang::dyn_cast<clang::CXXMemberCallExpr>(Operand);
  if (!Call)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !Method->getIdentifier())
    return nullptr;
  static const llvm::StringRef IteratorMethods[] = {
      "begin", "end", "rbegin", "rend", "cbegin", "cend"};
  bool Recognized = false;
  for (llvm::StringRef Name : IteratorMethods)
    if (Method->getIdentifier()->getName() == Name)
      Recognized = true;
  if (!Recognized)
    return nullptr;
  const clang::Expr *Base =
      Call->getImplicitObjectArgument()->IgnoreParenImpCasts();
  const clang::DeclRefExpr *Ref = asDeclRef(Base);
  if (!Ref)
    return nullptr;
  const clang::ValueDecl *Target = Ref->getDecl();
  return designatesOwnAutomaticStorage(Target, Function) ? Target : nullptr;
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

  // Shape 4a: `return v.begin();` (or .end()/.rbegin()/.rend()/.cbegin()/
  // .cend()) — an iterator into a local container this function
  // declares directly. Checked BEFORE Shape 5's generic CallExpr
  // decline: a CXXMemberCallExpr is itself a CallExpr, so Shape 5 would
  // otherwise claim this exact site under its own less specific "call"
  // decline rather than this shape's own decided fire.
  if (const clang::ValueDecl *Target =
          iteratorIntoOwnContainerTarget(Operand, Function)) {
    llvm::StringRef ContainerWord = containerWordFor(
        Target->getType().getCanonicalType()->getAsCXXRecordDecl());
    if (!ContainerWord.empty()) {
      ReturnFinding Finding;
      Finding.Loc = Loc;
      Finding.Message =
          "local-escape: the returned iterator designates the storage "
          "of a " +
          ContainerWord.str() + " whose lifetime ends at return";
      return Finding;
    }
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

/// True when Init is a construction call taking Inner's own local
/// DIRECTLY as its sole argument — `std::span<T>(v)`, the VIEW-seeding
/// shape a std::span/std::string_view construction takes over a
/// container/string local, as opposed to innerBlockTarget's own
/// `&Name`/`Name` address/reference shapes. Reads a CXXConstructExpr
/// (the ordinary direct-init shape a functional-style cast like
/// `std::span<int32_t>(v)` produces) or, defensively, a bare CallExpr
/// (a factory-function spelling this construct's fixture does not use
/// but a sibling recognizer elsewhere in this unit already treats as an
/// equally valid single-argument wrapper shape). Returns the wrapped
/// argument's own named ValueDecl, or nullptr when Init does not carry
/// exactly one argument that peels to a bare DeclRefExpr.
const clang::ValueDecl *viewConstructionTarget(const clang::Expr *Init) {
  Init = Init->IgnoreParenImpCasts();
  // `std::span<int32_t>(v)` — a functional-style cast-to-construct
  // notation — wraps its own CXXConstructExpr in a
  // CXXFunctionalCastExpr; IgnoreParenImpCasts (implicit casts and
  // parens only) does not strip this EXPLICIT cast node, so it is
  // peeled here explicitly before the CXXConstructExpr check below.
  if (const auto *Functional =
          clang::dyn_cast<clang::CXXFunctionalCastExpr>(Init))
    Init = Functional->getSubExpr()->IgnoreParenImpCasts();
  const clang::Expr *Arg = nullptr;
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init)) {
    if (Construct->getNumArgs() != 1)
      return nullptr;
    Arg = Construct->getArg(0);
  } else if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Init)) {
    if (Call->getNumArgs() != 1)
      return nullptr;
    Arg = Call->getArg(0);
  } else {
    return nullptr;
  }
  const clang::DeclRefExpr *Ref = asDeclRef(Arg->IgnoreParenImpCasts());
  return Ref ? Ref->getDecl() : nullptr;
}

/// One recognized block-scope-escape SEED: the wrapped ValueDecl, and
/// whether it was recognized through the view-construction shape
/// (viewConstructionTarget) rather than the plain address/reference
/// shapes — the two report different message wording below (a view
/// names the CONTAINER's own storage; a raw pointer/reference names its
/// own "automatic storage" generically).
struct InnerBlockSeed {
  const clang::ValueDecl *Target = nullptr;
  bool IsView = false;
  llvm::StringRef ContainerWord;
};

/// True when Init (an outer-scope pointer/reference local's own
/// initializer or a plain assignment's RHS) is `&Name`/`Name` naming a
/// ValueDecl declared INSIDE Inner — the block-scope escape's own
/// seed shape: `p = &x;`/`r = x;` where x is Inner's own local, not a
/// name from any enclosing scope. Reads the address-of shape
/// (addressOfTarget) for a pointer target and a bare DeclRefExpr for a
/// reference target (a reference binds its operand directly, no `&`
/// written), mirroring readReturn's own Shape 1 vs. Shape 2 split. A
/// third shape, viewConstructionTarget, reads a std::span/view
/// CONSTRUCTED directly from Inner's own local (`s = std::span<T>(v);`)
/// — the same dangling-alias fact, just seeded through a constructor
/// call rather than `&`/a bare name.
std::optional<InnerBlockSeed> innerBlockTarget(const clang::Expr *Init,
                                                const clang::CompoundStmt *Inner) {
  const clang::ValueDecl *Target = addressOfTarget(Init);
  bool IsView = false;
  llvm::StringRef ContainerWord;
  if (!Target) {
    if (const clang::DeclRefExpr *Ref = asDeclRef(Init))
      Target = Ref->getDecl();
  }
  if (!Target) {
    Target = viewConstructionTarget(Init);
    IsView = Target != nullptr;
    if (Target)
      ContainerWord = containerWordFor(
          Target->getType().getCanonicalType()->getAsCXXRecordDecl());
  }
  if (!Target)
    return std::nullopt;
  const auto *TargetVar = clang::dyn_cast<clang::VarDecl>(Target);
  if (!TargetVar || !TargetVar->isLocalVarDecl())
    return std::nullopt;
  for (const clang::Stmt *S : Inner->body())
    if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S))
      for (const clang::Decl *D : DS->decls())
        if (D == TargetVar)
          return InnerBlockSeed{Target, IsView, ContainerWord};
  return std::nullopt;
}

/// True when S, anywhere inside it, dereferences or member-accesses
/// Var (`*p`, `p->x`, `p.x` for a reference) — the same read shape
/// UninitializedRead.cpp's RefCollector-style walk uses, restricted
/// here to the two positions that actually read THROUGH the
/// pointer/reference rather than merely naming it. Returns the first
/// such DeclRefExpr's own location, or nullopt.
class ThroughUseVisitor
    : public clang::RecursiveASTVisitor<ThroughUseVisitor> {
public:
  explicit ThroughUseVisitor(const clang::ValueDecl &Var) : Var(Var) {}
  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() != clang::UO_Deref)
      return true;
    if (const clang::DeclRefExpr *Ref = asDeclRef(UO->getSubExpr()))
      if (Ref->getDecl() == &Var)
        Loc = UO->getBeginLoc();
    return !Loc.isValid();
  }
  bool VisitMemberExpr(clang::MemberExpr *ME) {
    const clang::Expr *Base = ME->getBase()->IgnoreParenImpCasts();
    if (const clang::DeclRefExpr *Ref = asDeclRef(Base))
      if (Ref->getDecl() == &Var)
        Loc = ME->getBeginLoc();
    return !Loc.isValid();
  }
  /// `s[0]` on a std::span (or any class type with an overloaded
  /// operator[]/operator*/operator->) desugars to a CXXOperatorCallExpr
  /// whose first argument is the receiver — the same "reads THROUGH
  /// Var" fact VisitUnaryOperator's UO_Deref reads for a raw pointer,
  /// restated for a class-typed view's own subscript/dereference
  /// operator (C5.scope's own `s[0]` read of a std::span).
  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Call) {
    if (Call->getOperator() != clang::OO_Subscript &&
        Call->getOperator() != clang::OO_Star &&
        Call->getOperator() != clang::OO_Arrow)
      return true;
    if (Call->getNumArgs() < 1)
      return true;
    if (const clang::DeclRefExpr *Ref =
            asDeclRef(Call->getArg(0)->IgnoreParenImpCasts()))
      if (Ref->getDecl() == &Var)
        Loc = Call->getBeginLoc();
    return !Loc.isValid();
  }
  clang::SourceLocation Loc;

private:
  const clang::ValueDecl &Var;
};

std::optional<clang::SourceLocation> firstThroughUse(const clang::Stmt *S,
                                                       const clang::ValueDecl &Var) {
  ThroughUseVisitor Visitor(Var);
  Visitor.TraverseStmt(const_cast<clang::Stmt *>(S));
  if (Visitor.Loc.isValid())
    return Visitor.Loc;
  return std::nullopt;
}

/// One block-scope escape: an outer-scope pointer/reference local
/// (Var, declared with no initializer directly in Body's own top-level
/// statement list) assigned `&innerLocal`/`innerLocal` inside a nested
/// CompoundStmt also at Body's top level — innerLocal itself declared
/// in that SAME nested block — and then read (dereferenced or
/// member-accessed) at a later top-level statement of Body, after the
/// nested block has closed. [basic.stc.auto] (basic.tex line
/// 4449-4462): "The storage for such variables lasts until the block
/// in which they are created exits" — innerLocal's own storage has
/// already ended by the time Var is read outside that block, the same
/// dangling-alias fact readReturn's function-return shapes state, just
/// scoped to an inner block's close rather than the function's own
/// return.
///
/// Scope, mirroring readReturn's own straight-line cut: ONE nested
/// block, assigned to directly (no further indirection), read at a
/// plain top-level statement of Body (no further nested if/loop on the
/// read side). A local this walk cannot place both a target and a
/// later through-use for is not reported at all — the same
/// "unread shape reports nothing" posture the rest of this unit takes.
struct BlockScopeFinding {
  clang::SourceLocation Loc;
  const clang::ValueDecl *Var = nullptr;
  bool IsView = false;
  llvm::StringRef ContainerWord;
};

/// True when S is a plain `Name = RHS;` assignment — a
/// BinaryOperator(BO_Assign) whose LHS peels to a DeclRefExpr. Returns
/// the assigned ValueDecl and the RHS expression; nullptr/nullptr for
/// any other statement shape. Unlike UninitializedRead.cpp's
/// isPlainAssignmentToVar, this reads the LHS's OWN identity rather
/// than testing it against one fixed Var, since findBlockScopeEscape
/// does not know which outer local it is looking for until it sees
/// this assignment.
const clang::ValueDecl *plainAssignmentTarget(const clang::Stmt *S,
                                               const clang::Expr **RHSOut) {
  const auto *E = clang::dyn_cast<clang::Expr>(S);
  if (!E)
    return nullptr;
  E = E->IgnoreParenImpCasts();
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(E)) {
    if (BO->getOpcode() != clang::BO_Assign)
      return nullptr;
    const clang::DeclRefExpr *LHSRef = asDeclRef(BO->getLHS());
    if (!LHSRef)
      return nullptr;
    *RHSOut = BO->getRHS();
    return LHSRef->getDecl();
  }
  // A class-typed `s = expr;` (std::span, e.g.) is a
  // CXXOperatorCallExpr for operator= whose first argument is the
  // target — the same dual BinaryOperator/CXXOperatorCallExpr shape
  // UninitializedRead.cpp's own isPlainAssignmentToVar reads for the
  // identical distinction (a class-typed assignment statement is never
  // a plain BinaryOperator).
  if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
    if (Op->getOperator() != clang::OO_Equal || Op->getNumArgs() != 2)
      return nullptr;
    const clang::DeclRefExpr *LHSRef =
        asDeclRef(Op->getArg(0)->IgnoreParenImpCasts());
    if (!LHSRef)
      return nullptr;
    *RHSOut = Op->getArg(1);
    return LHSRef->getDecl();
  }
  return nullptr;
}

/// True when OuterLocal is declared directly in Body's own top-level
/// statement list, at a position BEFORE Inner — the lexical-nesting
/// fact this construct actually needs (a Decl-tree DeclContext
/// question is the wrong axis: a block-scope local's DeclContext is
/// still the enclosing FunctionDecl, not its own CompoundStmt).
bool declaredBeforeInnerBlock(const clang::CompoundStmt &Body,
                              const clang::CompoundStmt *Inner,
                              const clang::VarDecl *OuterLocal) {
  for (const clang::Stmt *OuterS : Body.body()) {
    if (OuterS == Inner)
      return false;
    if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(OuterS))
      for (const clang::Decl *D : DS->decls())
        if (D == OuterLocal)
          return true;
  }
  return false;
}

std::optional<BlockScopeFinding> findBlockScopeEscape(
    const clang::CompoundStmt &Body) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *Inner = clang::dyn_cast<clang::CompoundStmt>(S);
    if (!Inner)
      continue;

    // Every outer-scope pointer/reference local this nested block's own
    // top-level assignment sets to one of the block's own locals.
    for (const clang::Stmt *InnerS : Inner->body()) {
      const clang::Expr *RHS = nullptr;
      const clang::ValueDecl *OuterVar = plainAssignmentTarget(InnerS, &RHS);
      if (!OuterVar)
        continue;
      const auto *OuterLocal = clang::dyn_cast<clang::VarDecl>(OuterVar);
      if (!OuterLocal || !OuterLocal->isLocalVarDecl())
        continue;
      if (!declaredBeforeInnerBlock(Body, Inner, OuterLocal))
        continue;

      std::optional<InnerBlockSeed> Seed =
          innerBlockTarget(RHS->IgnoreParenImpCasts(), Inner);
      if (!Seed)
        continue;

      // A later top-level statement of Body (after Inner) that reads
      // through OuterVar.
      bool PastInner = false;
      for (const clang::Stmt *OuterS : Body.body()) {
        if (!PastInner) {
          if (OuterS == Inner)
            PastInner = true;
          continue;
        }
        if (std::optional<clang::SourceLocation> Loc =
                firstThroughUse(OuterS, *OuterVar))
          return BlockScopeFinding{*Loc, OuterVar, Seed->IsView,
                                   Seed->ContainerWord};
      }
    }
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

  // The block-scope escape: an outer local assigned a nested block's
  // own local's address/reference, read after that block closes. Read
  // first and reported at most once per function (the same
  // single-finding-per-walk granularity findBlockScopeEscape's own
  // scope comment states) — a straight-line construct entirely
  // separate from the return-escape shapes readReturn covers below, so
  // checking it first does not shadow any return-site finding.
  if (std::optional<BlockScopeFinding> Finding = findBlockScopeEscape(*Body)) {
    if (Finding->IsView && !Finding->ContainerWord.empty()) {
      // A view (std::span, e.g.) constructed directly from the inner
      // block's own container: the dangling fact is about the
      // CONTAINER's storage, not the view local's own (the view local
      // itself is outer-scope automatic storage that has not ended) —
      // C5.scope's own wording names the wrapped container by kind.
      Report(Finding->Loc,
             "local-escape: " + Finding->Var->getNameAsString() +
                 " designates the storage of a " +
                 Finding->ContainerWord.str() +
                 " whose lifetime ended at the enclosing block's close");
    } else {
      Report(Finding->Loc,
             "local-escape: " + Finding->Var->getNameAsString() +
                 " designates automatic storage that ended at the "
                 "enclosing block's close");
    }
  }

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

    if (!Finding->Message.empty()) {
      // Shape 4a's own iterator-into-container fire: a distinct message
      // naming the wrapped container by kind, not the generic
      // pointer/reference wording below.
      Report(Finding->Loc, Finding->Message);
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
