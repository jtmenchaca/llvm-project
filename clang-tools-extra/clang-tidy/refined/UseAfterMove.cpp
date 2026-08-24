//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "UseAfterMove.h"
#include "KernelSeam.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// The three-value lifetime tag this unit reads, exactly the finding's
/// §1c transfer-table codes: live=0, moved=1, freed=2. This unit only
/// ever asks about `moved`; `freed` (row 3, `delete`/destructor) is out
/// of scope for a value-typed local and left for a later unit.
enum class LifetimeCode : int64_t { Live = 0, Moved = 1, Freed = 2 };

/// The wire literal for a `oneOf` singleton over one lifetime code —
/// the same `oneOf` spelling GuardedDivide.cpp's ZeroSetWire uses,
/// generalized to the code this unit needs. Numbers wire as
/// {"num": N, "exp": 0}, encodeNumber's .fin case
/// (boundary/encode_sets.lean).
std::string lifetimeCodeWire(LifetimeCode Code) {
  std::string Wire;
  Wire += R"({"forms":[{"form":"oneOf","w":[{"num":)";
  Wire += std::to_string(static_cast<int64_t>(Code));
  Wire += R"(,"exp":0}]}]})";
  return Wire;
}

/// The forbidden-on-use subset {moved, freed} — a two-element `oneOf`
/// set, the same `oneOf` form the current-state singleton wires with,
/// just carrying two members instead of one.
const char *const MovedOrFreedSetWire =
    R"({"forms":[{"form":"oneOf","w":[{"num":1,"exp":0},{"num":2,"exp":0}]}]})";

/// True for a std::unique_ptr/std::shared_ptr/std::weak_ptr local —
/// NullDereference.cpp's own named construct (isSmartPointerRecord,
/// restated here since the two files share no header for it). Excluded
/// from isPlainValueTypedLocal below for the same "one unit's more
/// specific construct owns the site" reason NullDereference.cpp itself
/// excludes a weak_ptr's own `.lock()` result from its generic aliasing
/// decline (isWeakPointerLockResult's own doc comment): a smart
/// pointer's post-move null-state is [unique.ptr.single.ctor]'s own
/// \ensures clause, a fact NullDereference.cpp's smartPointerStateAtUse
/// already reads directly, never a moved-from CONTENT question this
/// unit's kernel-seam disjointness ask has any premise for. Without this
/// exclusion, `auto t = std::move(u); return u->value;` was reported
/// TWICE at the same site — this unit's own generic
/// undetermined-use-after-move alongside NullDereference.cpp's more
/// specific determined null-dereference fire.
bool isSmartPointerRecord(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return false;
  const std::string Name = Record->getQualifiedNameAsString();
  return Name == "std::unique_ptr" || Name == "std::shared_ptr" ||
         Name == "std::weak_ptr";
}

/// True for a value-typed (non-pointer, non-reference) class/struct
/// local — the finding's own scope cut: "no pointers, no fields, no
/// aliasing." A pointer or reference-typed local is left alone; this
/// unit does not attempt the aliasing question the finding names as
/// genuinely unresolved (§1c's aliasing subsection). A std::unique_ptr/
/// std::shared_ptr/std::weak_ptr local is also left alone: it is a
/// class type, but its own null-state (including its post-move value)
/// is NullDereference.cpp's own construct, not this unit's generic
/// moved-from-content question.
bool isPlainValueTypedLocal(const clang::VarDecl *Var) {
  clang::QualType T = Var->getType().getCanonicalType();
  if (T->isPointerType() || T->isReferenceType())
    return false;
  if (isSmartPointerRecord(T->getAsCXXRecordDecl()))
    return false;
  return T->isRecordType();
}

/// Peels casts/parens down to a DeclRefExpr naming Var, or nullptr —
/// the same "read the local a set rides on" shape GuardedDivide.cpp's
/// divisorParam uses for a parameter, applied to a local VarDecl.
const clang::DeclRefExpr *refToVar(const clang::Expr *E,
                                    const clang::VarDecl *Var) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref || Ref->getDecl() != Var)
    return nullptr;
  return Ref;
}

/// True when Call is `std::move(Arg)` — a CallExpr naming a function
/// with the identifier "move" whose single argument, after peeling
/// casts/parens, names Var. Scoped to the identifier rather than a
/// fully-qualified-name lookup: the fixture's own construct is a plain
/// `std::move` call, and a broader name-recognition question (ADL,
/// aliases) is not this unit's scope.
const clang::Expr *moveArgumentIfNamesVar(const clang::CallExpr *Call,
                                           const clang::VarDecl *Var) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || !Callee->getIdentifier() ||
      Callee->getIdentifier()->getName() != "move")
    return nullptr;
  if (Call->getNumArgs() != 1)
    return nullptr;
  const clang::Expr *Arg = Call->getArg(0)->IgnoreParenImpCasts();
  if (const auto *Materialize =
          clang::dyn_cast<clang::MaterializeTemporaryExpr>(Arg))
    Arg = Materialize->getSubExpr()->IgnoreParenImpCasts();
  return refToVar(Arg, Var) ? Arg : nullptr;
}

/// True when S is the move-construction/move-assignment statement that
/// transfers Var to moved — `T y = std::move(x);` (a DeclStmt whose
/// VarDecl init is a std::move call on Var) or `y = std::move(x);` (a
/// BinaryOperator(BO_Assign) whose RHS is a std::move call on Var), the
/// finding's transfer-table row 2 (§1c). Nested std::move calls inside
/// a larger expression (e.g. passed to an unmodeled function) are not
/// recognized — the same "mirror the nearest existing shape, do not
/// invent structure" discipline GuardedDivide.cpp's guard recognizer
/// follows.
bool isMoveTransferOf(const clang::Stmt *S, const clang::VarDecl *Var) {
  if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S)) {
    for (const clang::Decl *D : DS->decls()) {
      const auto *VD = clang::dyn_cast<clang::VarDecl>(D);
      if (!VD || !VD->hasInit())
        continue;
      const clang::Expr *Init = VD->getInit()->IgnoreParenImpCasts();
      if (const auto *Construct =
              clang::dyn_cast<clang::CXXConstructExpr>(Init)) {
        if (Construct->getNumArgs() == 1) {
          const clang::Expr *Arg =
              Construct->getArg(0)->IgnoreParenImpCasts();
          if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Arg))
            if (moveArgumentIfNamesVar(Call, Var))
              return true;
        }
      }
      if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Init))
        if (moveArgumentIfNamesVar(Call, Var))
          return true;
    }
    return false;
  }

  if (const auto *Expr = clang::dyn_cast<clang::Expr>(S)) {
    const clang::Expr *E = Expr->IgnoreParenImpCasts();
    if (const auto *BinOp = clang::dyn_cast<clang::BinaryOperator>(E)) {
      if (BinOp->getOpcode() != clang::BO_Assign)
        return false;
      const clang::Expr *RHS = BinOp->getRHS()->IgnoreParenImpCasts();
      if (const auto *Call = clang::dyn_cast<clang::CallExpr>(RHS))
        return moveArgumentIfNamesVar(Call, Var) != nullptr;
    }
    if (const auto *OpCall =
            clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
      if (OpCall->getOperator() != clang::OO_Equal ||
          OpCall->getNumArgs() != 2)
        return false;
      const clang::Expr *RHS = OpCall->getArg(1)->IgnoreParenImpCasts();
      if (const auto *Call = clang::dyn_cast<clang::CallExpr>(RHS))
        return moveArgumentIfNamesVar(Call, Var) != nullptr;
    }
  }
  return false;
}

/// A RecursiveASTVisitor collecting every DeclRefExpr naming Var inside
/// S, EXCEPT the ones belonging to MoveStmt itself (the move-transfer
/// statement's own reference to Var — `std::move(x)`'s own `x` — is the
/// transfer, not a subsequent use). One visitor instance per candidate
/// (Var, statements-after-the-move) span.
class UseCollector : public clang::RecursiveASTVisitor<UseCollector> {
public:
  UseCollector(const clang::VarDecl *Var) : Var(Var) {}

  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == Var)
      Uses.push_back(Ref);
    return true;
  }

  std::vector<const clang::DeclRefExpr *> Uses;

private:
  const clang::VarDecl *Var;
};

/// Walks Body's own top-level statement list (mirroring
/// hasDominatingZeroGuard's own non-general-dominance shape: the
/// fixture's move and use sit directly in the function, not nested in
/// an unrelated block) looking for a moved-from local whose transfer
/// statement is followed, later in the SAME statement list, by a
/// statement that reads the moved-from name again. Returns the moved
/// VarDecl and the first re-read DeclRefExpr, or nullptr/nullptr when
/// no move-then-use pair of this shape exists.
struct MoveThenUse {
  const clang::VarDecl *Var = nullptr;
  const clang::DeclRefExpr *Use = nullptr;
};

std::vector<MoveThenUse> findMoveThenUses(const clang::CompoundStmt *Body) {
  std::vector<MoveThenUse> Found;

  // Every local VarDecl this unit is scoped to: value-typed, declared
  // directly inside Body (a DeclStmt at the top level), so the move
  // and every candidate use both sit in the same statement list this
  // walk actually traverses.
  std::vector<const clang::VarDecl *> Candidates;
  for (const clang::Stmt *S : Body->body()) {
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls())
      if (const auto *VD = clang::dyn_cast<clang::VarDecl>(D))
        if (isPlainValueTypedLocal(VD))
          Candidates.push_back(VD);
  }

  for (const clang::VarDecl *Var : Candidates) {
    bool SeenMove = false;
    for (const clang::Stmt *S : Body->body()) {
      if (!SeenMove) {
        if (isMoveTransferOf(S, Var))
          SeenMove = true;
        continue;
      }
      // Past the move: the first statement that reads Var again is the
      // use-after-move site. A statement that re-seeds Var (another
      // DeclStmt cannot re-declare the same name, so the only re-seed
      // shape in scope is a plain assignment `x = ...;` with Var on
      // the LHS and no std::move on the RHS) would need its own
      // recognizer to clear the tag — out of scope for this unit's
      // single-move-single-use shape, so any subsequent read is
      // reported.
      UseCollector Collector(Var);
      Collector.TraverseStmt(const_cast<clang::Stmt *>(S));
      if (!Collector.Uses.empty()) {
        Found.push_back({Var, Collector.Uses.front()});
        break;
      }
    }
  }
  return Found;
}

} // namespace

void checkUseAfterMove(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  for (const MoveThenUse &Pair : findMoveThenUses(Body)) {
    clang::SourceLocation Loc = Pair.Use->getLocation();
    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "use-after-move premise could not be asked)");
      continue;
    }

    // The transfer is fixed by construction (transfer-table row 2,
    // findings/resource-and-layout-domains.md §1c): the move leaves
    // Var's tag at exactly {moved}. The ask that actually determines
    // something is whether that singleton is disjoint from the
    // forbidden {moved, freed} subset the deref/use axis excludes —
    // kernel_scalar_disjoint, the same seam call GuardedDivide.cpp
    // uses for the division axis, applied to the lifetime tag instead
    // of a divisor window. The walk does not assume the tag is
    // forbidden by construction; the kernel's own disjointness decider
    // confirms it, so a refusal or an unanswered seam still surfaces
    // as undetermined rather than an assumed verdict without naming it.
    std::string MovedWire = lifetimeCodeWire(LifetimeCode::Moved);
    std::optional<std::string> Answer =
        Seam->Ask2("kernel_scalar_disjoint", MovedWire, MovedOrFreedSetWire);
    if (!Answer) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "disjointness question returned nothing)");
      continue;
    }
    // disjoint:false confirms the moved tag sits inside the forbidden
    // {moved, freed} subset — the use-after-move axis's definedness
    // premise is violated. A refusal or disjoint:true (which should
    // not occur for this fixed tag, but is read rather than assumed)
    // both mean the walk does not report a violation from this ask
    // alone.
    if (Answer->find(R"("disjoint":false)") != std::string::npos) {
      Report(Loc, "undetermined: use-after-move (the kernel confirmed the "
                  "moved-from tag is not disjoint from the live/valid "
                  "state)");
    } else {
      Report(Loc, "undetermined: the kernel did not confirm the "
                  "moved-from tag as forbidden (the disjointness ask did "
                  "not return disjoint:false)");
    }
  }
}

} // namespace clang::tidy::refined
