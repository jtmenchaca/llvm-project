//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "UninitializedRead.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when Var carries a SOURCE-WRITTEN initializer — `= ...`,
/// `(...)`, or `{...}` actually present at the declaration. Var::
/// hasInit() alone is NOT this: for a class-typed local declared with
/// no initializer at all (`Pair pair;`), clang still attaches an
/// implicit CXXConstructExpr calling the type's default constructor as
/// the VarDecl's own Init expression, so hasInit() reads true even
/// though [dcl.init.general] (declarations.tex line 5241, "If no
/// initializer is specified for an object, the object is
/// default-initialized") is exactly the ruling this unit exists to
/// read as un-initializing for a class type with no user-provided
/// default constructor. The tell is CXXConstructExpr::
/// getParenOrBraceRange(): invalid when the call is implicit (no `()`/
/// `{}` written), valid for `Pair pair();`/`Pair pair{};`, which DO
/// carry a real (if empty) direct-initialization the source states
/// explicitly. A non-CXXConstructExpr Init (a literal, a DeclRefExpr,
/// ...) is always source-written by construction — only the class-type
/// implicit-constructor-call shape needs this extra read.
bool hasExplicitInitializer(const clang::VarDecl &Var) {
  if (!Var.hasInit())
    return false;
  const auto *Construct =
      clang::dyn_cast<clang::CXXConstructExpr>(Var.getInit());
  if (!Construct)
    return true;
  // A copy-initialization `T y = expr;` also lacks a written `()`/`{}`
  // but carries the initializer as the constructor's argument — measured
  // on e-lifetime.cpp's `Holder y = std::move(x);` rows, which are
  // source-initialized. Only the ZERO-argument, range-less construction
  // is the implicit default-initialization this unit reads as
  // un-initializing.
  if (Construct->getNumArgs() > 0)
    return true;
  if (Construct->getParenOrBraceRange().isValid())
    return true;
  // An implicit default-construction of a class whose default
  // constructor is NON-TRIVIAL runs that constructor
  // ([dcl.init.general]: default-initialization of a class type calls
  // the default constructor) — `std::optional<T> opt;`, `std::string
  // s;` are initialized, never indeterminate. Measured on
  // p-surface-c.cpp's optionals. Only a trivially-default-constructible
  // class (an aggregate of scalars) leaves its members indeterminate.
  const clang::CXXRecordDecl *Record =
      Var.getType().getCanonicalType()->getAsCXXRecordDecl();
  return Record && Record->hasDefinition() &&
         !Record->hasTrivialDefaultConstructor();
}

/// True for a scalar or pointer-typed local this unit reads at all —
/// an integer/float/bool/enum/pointer VarDecl. Excludes reference
/// types (a reference has no storage of its own to leave
/// uninitialized the way [basic.indet] describes; it must itself be
/// bound to something at declaration, so C++ does not admit an
/// uninitialized-reference shape this unit would ever see).
bool isScalarOrPointerLocal(const clang::VarDecl &Var) {
  clang::QualType T = Var.getType().getCanonicalType();
  if (T->isReferenceType())
    return false;
  return T->isScalarType();
}

/// Names the construct this unit declines to read for Var's own
/// declared type or storage class, or nullptr when Var is one of the
/// plain scalar/pointer locals this unit does read. Checked BEFORE
/// isScalarOrPointerLocal's own recognition, so every decline names
/// the true reason rather than falling through to a generic "not
/// scalar" skip.
const char *declinedConstructFor(const clang::VarDecl &Var) {
  if (Var.getType().getCanonicalType()->isArrayType())
    return "array";
  // getStorageDuration (Decl.h, "per C++ [basic.stc]") reads
  // SD_Automatic only for a local with genuine block-scope automatic
  // storage; a `static`/`thread_local` local reads SD_Static/SD_Thread
  // instead — [basic.indet]'s own note (basic.tex line 4253-4255)
  // states such an object is zero-initialized, never indeterminate, so
  // this unit does not read it as the same construct at all.
  if (Var.getStorageDuration() != clang::SD_Automatic)
    return "static";
  if (!isScalarOrPointerLocal(Var))
    return "aggregate";
  return nullptr;
}

/// True when Var's address is ever taken anywhere under Body — the
/// same AddressTakenVisitor shape WindowNarrowing.cpp's
/// isAddressTakenAnywhere already reads, restated here since this
/// unit has no shared header with that one for it.
class AddressTakenVisitor
    : public clang::RecursiveASTVisitor<AddressTakenVisitor> {
public:
  explicit AddressTakenVisitor(const clang::VarDecl &Var) : Var(Var) {}
  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() != clang::UO_AddrOf)
      return true;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        UO->getSubExpr()->IgnoreParenImpCasts());
    if (Ref && Ref->getDecl() == &Var)
      AddressTaken = true;
    return true;
  }
  bool AddressTaken = false;

private:
  const clang::VarDecl &Var;
};

bool isAddressTakenAnywhere(const clang::CompoundStmt &Body,
                            const clang::VarDecl &Var) {
  AddressTakenVisitor Visitor(Var);
  Visitor.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return Visitor.AddressTaken;
}

/// True when S is the LHS DeclRefExpr of a plain `Var = RHS;`
/// assignment — the one position that WRITES Var rather than reading
/// it, per this unit's own read/write split ("any DeclRefExpr use ...
/// EXCEPT the LHS of a plain assignment").
bool isPlainAssignmentToVar(const clang::Stmt *S, const clang::VarDecl &Var,
                            const clang::Expr **RHSOut) {
  const auto *E = clang::dyn_cast<clang::Expr>(S);
  if (!E)
    return false;
  // Peel ExprWithCleanups/implicit wrappers: a class-type assignment
  // statement often arrives wrapped around the operator call.
  E = E->IgnoreImplicit()->IgnoreParens();
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(E)) {
    if (BO->getOpcode() != clang::BO_Assign)
      return false;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    if (!Ref || Ref->getDecl() != &Var)
      return false;
    if (RHSOut)
      *RHSOut = BO->getRHS();
    return true;
  }
  // A class-type `y = expr;` is a CXXOperatorCallExpr for operator=
  // whose first argument is the target — measured on e-lifetime.cpp's
  // `y = std::move(x);` row, which WRITES y rather than reading it.
  if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
    if (Op->getOperator() != clang::OO_Equal || Op->getNumArgs() != 2)
      return false;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        Op->getArg(0)->IgnoreParenImpCasts());
    if (!Ref || Ref->getDecl() != &Var)
      return false;
    if (RHSOut)
      *RHSOut = Op->getArg(1);
    return true;
  }
  return false;
}

/// Collects every DeclRefExpr naming Var inside Root — used to find a
/// read (Root is a statement/expression this walk treats as a read
/// position, e.g. an if-condition or a plain assignment's RHS) or to
/// check whether a branch assigns Var at all (Root is a branch body).
class RefCollector : public clang::RecursiveASTVisitor<RefCollector> {
public:
  explicit RefCollector(const clang::VarDecl &Var) : Var(Var) {}
  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == &Var)
      Refs.push_back(Ref);
    return true;
  }
  std::vector<const clang::DeclRefExpr *> Refs;

private:
  const clang::VarDecl &Var;
};

/// The first DeclRefExpr naming Var inside Root, or nullptr.
const clang::DeclRefExpr *firstRefTo(const clang::Stmt *Root,
                                      const clang::VarDecl &Var) {
  RefCollector Collector(Var);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Root));
  return Collector.Refs.empty() ? nullptr : Collector.Refs.front();
}

/// The first READ of Var among Body's top-level statements that
/// precedes any plain assignment to Var, or nullptr once an assignment
/// discharges it (or no read exists). An assignment's own RHS is
/// checked for a read first (`y = f(y);` reads before it writes);
/// the assignment target itself is a write, never a read — measured
/// on e-lifetime.cpp's `Holder y; y = std::move(x);` row.
const clang::DeclRefExpr *firstPreAssignmentRead(const clang::CompoundStmt &Body,
                                                  const clang::VarDecl &Var) {
  for (const clang::Stmt *S : Body.body()) {
    const clang::Expr *RHS = nullptr;
    if (isPlainAssignmentToVar(S, Var, &RHS)) {
      if (const clang::DeclRefExpr *Read = firstRefTo(RHS, Var))
        return Read;
      return nullptr;
    }
    if (const clang::DeclRefExpr *Read = firstRefTo(S, Var))
      return Read;
  }
  return nullptr;
}

/// True when Branch contains a nested if, a loop (for/while/do), or a
/// nested function/lambda — the forms this straight-line-plus-one-level
/// walk declines rather than reads, the same shape
/// WindowNarrowing.cpp's NestedFormVisitor/branchReadable already use.
class NestedFormVisitor
    : public clang::RecursiveASTVisitor<NestedFormVisitor> {
public:
  bool VisitIfStmt(clang::IfStmt *) {
    Found = true;
    return false;
  }
  bool VisitForStmt(clang::ForStmt *) {
    Found = true;
    return false;
  }
  bool VisitWhileStmt(clang::WhileStmt *) {
    Found = true;
    return false;
  }
  bool VisitDoStmt(clang::DoStmt *) {
    Found = true;
    return false;
  }
  bool VisitFunctionDecl(clang::FunctionDecl *) {
    Found = true;
    return false;
  }
  bool VisitLambdaExpr(clang::LambdaExpr *) {
    Found = true;
    return false;
  }
  bool Found = false;
};

bool branchReadable(const clang::Stmt *Branch) {
  if (!Branch)
    return true;
  NestedFormVisitor Visitor;
  Visitor.TraverseStmt(const_cast<clang::Stmt *>(Branch));
  return !Visitor.Found;
}

/// One outcome of walking a branch's own top-level statements for
/// Var: the first pre-assignment read found inside it (Read), and
/// whether the branch assigns Var at all by its end (Assigns) —
/// mirroring WindowNarrowing.cpp's foldBranchAssignments, but tracking
/// a read/assigned pair instead of a folded window.
struct BranchOutcome {
  const clang::DeclRefExpr *Read = nullptr;
  bool Assigns = false;
};

/// Walks Branch's own top-level statements (a single statement, or
/// every top-level statement of a CompoundStmt) for Var, starting from
/// AssignedOnEntry. Stops at (and records) the first read found before
/// Var is assigned WITHIN this branch. A statement's own RHS (for a
/// plain assignment to Var) is itself checked for a read first — `x =
/// x + 1;` reads x before the assignment discharges it.
BranchOutcome walkBranchForVar(const clang::Stmt *Branch,
                               const clang::VarDecl &Var,
                               bool AssignedOnEntry) {
  BranchOutcome Outcome;
  bool Assigned = AssignedOnEntry;

  auto visitStmt = [&](const clang::Stmt *S) {
    if (Outcome.Read)
      return;
    const clang::Expr *RHS = nullptr;
    if (isPlainAssignmentToVar(S, Var, &RHS)) {
      if (!Assigned) {
        if (const clang::DeclRefExpr *Read = firstRefTo(RHS, Var))
          Outcome.Read = Read;
      }
      Assigned = true;
      return;
    }
    if (!Assigned) {
      if (const clang::DeclRefExpr *Read = firstRefTo(S, Var))
        Outcome.Read = Read;
    }
  };

  // Branch is nullptr for an absent `else` — dyn_cast (unlike
  // dyn_cast_or_null) asserts its argument is non-null, so the
  // null check comes first rather than folding into the cast.
  if (!Branch) {
    // No statements to walk; Outcome.Assigns is set from Assigned
    // (== AssignedOnEntry) below.
  } else if (const auto *Compound =
                 clang::dyn_cast<clang::CompoundStmt>(Branch)) {
    for (const clang::Stmt *S : Compound->body())
      visitStmt(S);
  } else {
    visitStmt(Branch);
  }

  Outcome.Assigns = Assigned;
  return Outcome;
}

/// Walks Body's own top-level statement list for Var (declared without
/// an initializer, address never taken, scalar/pointer-typed —
/// callers filter to that shape before calling this), reporting the
/// FIRST DeclRefExpr this unit reads as a pre-assignment read. A
/// single-level if joins its two arms: Var is "assigned after the if"
/// only when BOTH arms assign it (an absent else counts as an arm that
/// never assigns, matching the "no discharge on the fall-through path"
/// reading [dcl.init.general]/[basic.indet] give an unconditionally
/// uninitialized local). A nested if/loop/lambda inside either arm
/// stops this walk from reading past that if at all (returns whatever
/// it already found, i.e. nothing beyond the nested form) — this
/// reader does not attempt a shape beyond straight-line-plus-one-level,
/// mirroring localVarWindowAtUse's own decline list.
const clang::DeclRefExpr *findFirstUninitializedRead(
    const clang::CompoundStmt &Body, const clang::VarDecl &Var) {
  bool Assigned = false;

  for (const clang::Stmt *S : Body.body()) {
    if (clang::isa<clang::DeclStmt>(S))
      continue;

    const clang::Expr *RHS = nullptr;
    if (isPlainAssignmentToVar(S, Var, &RHS)) {
      if (!Assigned) {
        if (const clang::DeclRefExpr *Read = firstRefTo(RHS, Var))
          return Read;
      }
      Assigned = true;
      continue;
    }

    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      if (!Assigned) {
        if (const clang::DeclRefExpr *Read = firstRefTo(If->getCond(), Var))
          return Read;
      }
      // A nested if/loop/lambda inside either arm is beyond this
      // reader's straight-line-plus-one-level scope — stop reading
      // this local at all rather than approximate past it.
      if (!branchReadable(If->getThen()) || !branchReadable(If->getElse()))
        return nullptr;

      BranchOutcome ThenOutcome =
          walkBranchForVar(If->getThen(), Var, Assigned);
      if (ThenOutcome.Read)
        return ThenOutcome.Read;
      BranchOutcome ElseOutcome =
          walkBranchForVar(If->getElse(), Var, Assigned);
      if (ElseOutcome.Read)
        return ElseOutcome.Read;

      Assigned = Assigned || (ThenOutcome.Assigns && ElseOutcome.Assigns);
      continue;
    }

    if (!Assigned) {
      if (const clang::DeclRefExpr *Read = firstRefTo(S, Var))
        return Read;
    }
  }
  return nullptr;
}

} // namespace

void checkUninitializedReads(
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
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls()) {
      const auto *Var = clang::dyn_cast<clang::VarDecl>(D);
      if (!Var || hasExplicitInitializer(*Var))
        continue;

      if (const char *Declined = declinedConstructFor(*Var)) {
        // A declared-but-unread construct still needs a use to attach
        // the diagnostic to and to confirm this is genuinely a
        // pre-assignment read, not a dead declaration — the same
        // "only report a recognized use" posture the scalar path
        // takes, restricted to the first read found by a plain,
        // unconditional statement-list scan (no if-join attempted for
        // a construct this unit does not otherwise read).
        if (const clang::DeclRefExpr *Read =
                firstPreAssignmentRead(*Body, *Var)) {
          std::string Message = std::string("undetermined: "
                                            "uninitialized-read-") +
                                Declined + "-not-derived";
          Report(Read->getLocation(), Message);
        }
        continue;
      }

      if (isAddressTakenAnywhere(*Body, *Var)) {
        if (const clang::DeclRefExpr *Read =
                firstPreAssignmentRead(*Body, *Var)) {
          Report(Read->getLocation(),
                "undetermined: uninitialized-read-address-taken-not-derived");
        }
        continue;
      }

      const clang::DeclRefExpr *Read = findFirstUninitializedRead(*Body, *Var);
      if (!Read)
        continue;

      std::string Message =
          std::string("uninitialized-read: ") +
          Var->getNameAsString() +
          " is read before any assignment; its value is indeterminate";
      Report(Read->getLocation(), Message);
    }
  }
}

} // namespace clang::tidy::refined
