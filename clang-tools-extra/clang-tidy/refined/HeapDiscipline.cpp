//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "HeapDiscipline.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True for a local pointer-to-object VarDecl — the same scope cut
/// UseAfterMove.cpp's isPlainValueTypedLocal states for its own axis,
/// mirrored here for the heap axis: a raw pointer, declared directly
/// inside the function's top-level statement list, no fields, no
/// aliasing. This is a TYPE-SHAPE check only; it does not by itself
/// mean this unit tracks the pointer — see hasNewProvenance below for
/// the provenance gate that actually decides candidacy.
bool isLocalObjectPointer(const clang::VarDecl *Var) {
  clang::QualType T = Var->getType().getCanonicalType();
  return T->isPointerType() && T->getPointeeType()->isObjectType();
}

/// Peels casts/parens down to a DeclRefExpr naming Var, or nullptr —
/// UseAfterMove.cpp's refToVar, mirrored for a pointer local instead of
/// a value-typed one.
const clang::DeclRefExpr *refToVar(const clang::Expr *E,
                                    const clang::VarDecl *Var) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref || Ref->getDecl() != Var)
    return nullptr;
  return Ref;
}

/// True when E (cast/paren-peeled) is a CXXNewExpr — `new T` or
/// `new T[n]`. This unit's own delete-discipline axis only means
/// anything for a pointer this program itself allocated with `new`:
/// [expr.delete] p2 defines delete's operand set as "a null pointer
/// value, a pointer value that resulted from a previous non-array
/// new-expression, or a pointer to a base class subobject of an
/// object created by such a new-expression" — the delete/double-free/
/// use-after-free tracking this unit performs is about THAT
/// new-expression's own lifetime, not about a pointer some unrelated
/// API (POSIX popen's FILE*, e.g.) handed back. A FILE* (or any other
/// pointer-to-object-typed value) never seeded from `new` is simply
/// not this unit's subject matter.
bool isNewExprValue(const clang::Expr *E) {
  return clang::isa<clang::CXXNewExpr>(E->IgnoreParenImpCasts());
}

/// True when Var's own top-level statement list in Body shows AT LEAST
/// ONE point where Var is seeded from a CXXNewExpr — either the
/// declaration's own initializer, or a later plain assignment
/// (`p = new T;`) — anywhere in Body, not only before the first use.
/// A pointer this unit never sees assigned from `new` anywhere in the
/// function (a FILE* from popen(), a pointer received as a parameter,
/// a pointer copied from another variable, ...) has no new-provenance
/// at all and is OUT OF SCOPE for this unit's delete/free tracking —
/// silently: no diagnostic of any kind is owed for a pointer this unit
/// was never asked to track.
bool hasNewProvenance(const clang::CompoundStmt &Body,
                      const clang::VarDecl *Var) {
  for (const clang::Stmt *S : Body.body()) {
    if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S)) {
      for (const clang::Decl *D : DS->decls()) {
        if (D == Var) {
          if (Var->hasInit() && isNewExprValue(Var->getInit()))
            return true;
        }
      }
      continue;
    }
    const auto *Expr = clang::dyn_cast<clang::Expr>(S);
    if (!Expr)
      continue;
    const auto *BinOp =
        clang::dyn_cast<clang::BinaryOperator>(Expr->IgnoreParenImpCasts());
    if (!BinOp || BinOp->getOpcode() != clang::BO_Assign)
      continue;
    if (refToVar(BinOp->getLHS(), Var) && isNewExprValue(BinOp->getRHS()))
      return true;
  }
  return false;
}

/// One local pointer's own state across Body's top-level statement
/// list — DEAD after a `delete p`/`delete[] p` with no intervening
/// reassignment, LIVE otherwise. This is exactly the two-value cut
/// UseAfterMove.cpp's LifetimeCode carries (there: live/moved), applied
/// here to the delete axis UseAfterMove.cpp's own header comment names
/// as "freed ... left for a later unit."
enum class HeapState { Live, Dead };

/// True when S is `delete p;` or `delete[] p;` — a CXXDeleteExpr whose
/// (cast/paren-peeled) argument names Var. [expr.delete] (line 6632):
/// "The delete-expression operator destroys a most derived object or
/// array created by a new-expression." [basic.life] (line 3928) then
/// ends the pointee's lifetime at this statement (its own note: "A
/// delete-expression invokes the destructor prior to releasing the
/// storage").
const clang::CXXDeleteExpr *deleteOf(const clang::Stmt *S,
                                      const clang::VarDecl *Var) {
  const auto *Expr = clang::dyn_cast<clang::Expr>(S);
  if (!Expr)
    return nullptr;
  const auto *Delete =
      clang::dyn_cast<clang::CXXDeleteExpr>(Expr->IgnoreParenImpCasts());
  if (!Delete)
    return nullptr;
  return refToVar(Delete->getArgument(), Var) ? Delete : nullptr;
}

/// True when S reassigns Var (`p = new T;`, `p = nullptr;`,
/// `p = other;`) — a BinaryOperator(BO_Assign) with Var on the LHS.
/// Reassignment clears the dead mark regardless of the RHS's shape:
/// once p names a different value (a fresh allocation, null, or
/// another pointer's value), the delete that made the OLD pointee dead
/// no longer says anything about what p names now.
bool isReassignmentOf(const clang::Stmt *S, const clang::VarDecl *Var) {
  const auto *Expr = clang::dyn_cast<clang::Expr>(S);
  if (!Expr)
    return false;
  const auto *BinOp = clang::dyn_cast<clang::BinaryOperator>(
      Expr->IgnoreParenImpCasts());
  if (!BinOp || BinOp->getOpcode() != clang::BO_Assign)
    return false;
  return refToVar(BinOp->getLHS(), Var) != nullptr;
}

/// One RecursiveASTVisitor collecting every DeclRefExpr naming Var
/// inside S that is a DEREFERENCE or MEMBER ACCESS through p (`*p`,
/// `p->x`) — the use-after-free axis — and, separately, whether Var's
/// address is taken or Var is passed as a call argument anywhere in S
/// (the escape axis this unit refuses rather than tracks through).
/// UseAfterMove.cpp's UseCollector collects every read; this collector
/// narrows to the shape [basic.life]'s outside-lifetime paragraph names
/// as UB for a pointer (member access through it — its own use as a
/// delete-expression operand is a SEPARATE shape, handled by deleteOf
/// and walkPointer's own double-free branch, not by this collector)
/// and separately flags anything this unit cannot follow.
class PointerUseCollector : public clang::RecursiveASTVisitor<PointerUseCollector> {
public:
  explicit PointerUseCollector(const clang::VarDecl *Var) : Var(Var) {}

  bool VisitUnaryOperator(clang::UnaryOperator *Op) {
    if (Op->getOpcode() == clang::UO_Deref) {
      if (const clang::DeclRefExpr *Ref =
              refToVar(Op->getSubExpr(), Var))
        Derefs.push_back(Ref);
    }
    if (Op->getOpcode() == clang::UO_AddrOf) {
      if (const clang::DeclRefExpr *Ref = refToVar(Op->getSubExpr(), Var))
        AddressTaken.push_back(Ref);
    }
    return true;
  }

  bool VisitMemberExpr(clang::MemberExpr *ME) {
    if (!ME->isArrow())
      return true;
    if (const clang::DeclRefExpr *Ref = refToVar(ME->getBase(), Var))
      Derefs.push_back(Ref);
    return true;
  }

  bool VisitCallExpr(clang::CallExpr *Call) {
    for (const clang::Expr *Arg : Call->arguments()) {
      if (refToVar(Arg, Var))
        CallArguments.push_back(Call);
    }
    return true;
  }

  std::vector<const clang::DeclRefExpr *> Derefs;
  std::vector<const clang::DeclRefExpr *> AddressTaken;
  std::vector<const clang::CallExpr *> CallArguments;

private:
  const clang::VarDecl *Var;
};

/// Every local pointer VarDecl declared directly in Body's top-level
/// statement list — the same DeclStmt-at-top-level scope
/// UseAfterMove.cpp's findMoveThenUses reads its candidates from — that
/// ALSO shows new-provenance somewhere in Body (hasNewProvenance). A
/// pointer-shaped local this unit never sees seeded from `new` (a
/// FILE* from popen(), e.g.) is filtered out here, before any walk
/// begins: it is not a candidate, not an escape, not anything this
/// unit reports on at all.
std::vector<const clang::VarDecl *>
localPointerCandidates(const clang::CompoundStmt &Body) {
  std::vector<const clang::VarDecl *> Candidates;
  for (const clang::Stmt *S : Body.body()) {
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls())
      if (const auto *VD = clang::dyn_cast<clang::VarDecl>(D))
        if (isLocalObjectPointer(VD) && hasNewProvenance(Body, VD))
          Candidates.push_back(VD);
  }
  return Candidates;
}

/// Walks Body's own top-level statement list once per candidate
/// pointer, threading HeapState forward: DEAD after a delete with no
/// intervening reassignment, LIVE at declaration and after any
/// reassignment. At each statement, reports (through Report) whatever
/// this unit determines about that statement given the CURRENT state,
/// then updates the state for the next statement — the same
/// single-pass, sequential-statement-list shape UseAfterMove.cpp's own
/// walk takes (it does not attempt a general dominance computation
/// either).
void walkPointer(const clang::CompoundStmt &Body, const clang::VarDecl *Var,
                  const std::function<void(clang::SourceLocation,
                                            llvm::StringRef)> &Report) {
  // A delete of a pointer already reassigned to nullptr (or to a fresh
  // allocation, or to another pointer's value) is not a double-free:
  // the isReassignmentOf branch below resets State to Live on ANY
  // reassignment, so a later delete of a reassigned-to-null Var is
  // read as a delete of a live (here, null) pointer value — defined
  // per [expr.delete] p2's null-operand clause — and never reaches the
  // State == Dead branch that reports double-free.
  HeapState State = HeapState::Live;

  for (const clang::Stmt *S : Body.body()) {
    if (isReassignmentOf(S, Var)) {
      State = HeapState::Live;
      continue;
    }

    if (const clang::CXXDeleteExpr *Delete = deleteOf(S, Var)) {
      if (State == HeapState::Dead) {
        // A second delete with no intervening reassignment. Reaching
        // this branch means Var was not reassigned since the first
        // delete, so the first delete's operand was the still-live
        // pointee (not a reassigned-to-null pointer — see the comment
        // above State's declaration): this second delete's operand is
        // a pointer whose pointee's lifetime already ended, per
        // [basic.life]'s lifetime.outside.pointer.delete anchor.
        Report(Delete->getBeginLoc(),
               "double-free: " + Var->getNameAsString() +
                   " is deleted again with no intervening reassignment");
      }
      State = HeapState::Dead;
      continue;
    }

    // Any other statement: read for a dereference/member-access use of
    // Var (use-after-free, only reportable while State is Dead) and for
    // an escape (address taken, passed as a call argument) — reported
    // once per escaping statement, regardless of State, since this
    // unit's local tracking cannot follow Var through an alias or a
    // callee.
    PointerUseCollector Collector(Var);
    Collector.TraverseStmt(const_cast<clang::Stmt *>(S));

    for (const clang::DeclRefExpr *Ref : Collector.AddressTaken)
      Report(Ref->getLocation(),
             "undetermined: heap-state-through-address-taken-not-derived");
    for (const clang::CallExpr *Call : Collector.CallArguments)
      Report(Call->getBeginLoc(),
             "undetermined: heap-state-through-call-argument-not-derived");

    if (State == HeapState::Dead) {
      for (const clang::DeclRefExpr *Ref : Collector.Derefs)
        Report(Ref->getLocation(),
               "use-after-free: " + Var->getNameAsString() +
                   " designates an object whose lifetime ended at the "
                   "delete above");
    }
  }
}

} // namespace

void checkHeapDiscipline(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  for (const clang::VarDecl *Var : localPointerCandidates(*Body))
    walkPointer(*Body, Var, Report);
}

} // namespace clang::tidy::refined
