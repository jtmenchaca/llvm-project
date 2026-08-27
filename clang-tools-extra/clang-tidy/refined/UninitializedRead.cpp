#include "UninitializedRead.h"
#include "DerivationTrace.h"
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

/// Collects every DeclRefExpr naming Var inside Root that is a READ —
/// used to find a read (Root is a statement/expression this walk
/// treats as a read position, e.g. an if-condition or a plain
/// assignment's RHS) or to check whether a branch assigns Var at all
/// (Root is a branch body). Root is traversed RECURSIVELY (it may be
/// an arbitrary nested block, not just one statement), so this
/// collector must itself skip the LHS of any plain `Var = RHS;`/
/// `Var = &Name;` assignment found anywhere inside Root — the same
/// write position isPlainAssignmentToVar names at the top level —
/// rather than reporting that DeclRefExpr as a read. Overriding the
/// Traverse* (not Visit*) hooks for assignment lets this collector
/// skip descending into the LHS subtree at all while still
/// traversing the RHS for reads of Var there.
class RefCollector : public clang::RecursiveASTVisitor<RefCollector> {
public:
  explicit RefCollector(const clang::VarDecl &Var) : Var(Var) {}
  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == &Var)
      Refs.push_back(Ref);
    return true;
  }
  bool TraverseBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() == clang::BO_Assign && isVarLHS(BO->getLHS()))
      return clang::RecursiveASTVisitor<RefCollector>::TraverseStmt(
          BO->getRHS());
    return clang::RecursiveASTVisitor<RefCollector>::TraverseBinaryOperator(
        BO);
  }
  bool TraverseCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Op) {
    if (Op->getOperator() == clang::OO_Equal && Op->getNumArgs() == 2 &&
        isVarLHS(Op->getArg(0)))
      return clang::RecursiveASTVisitor<RefCollector>::TraverseStmt(
          Op->getArg(1));
    return clang::RecursiveASTVisitor<RefCollector>::
        TraverseCXXOperatorCallExpr(Op);
  }
  std::vector<const clang::DeclRefExpr *> Refs;

private:
  bool isVarLHS(const clang::Expr *E) const {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        E->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == &Var;
  }

  const clang::VarDecl &Var;
};

/// The first DeclRefExpr naming Var inside Root, or nullptr.
const clang::DeclRefExpr *firstRefTo(const clang::Stmt *Root,
                                      const clang::VarDecl &Var) {
  RefCollector Collector(Var);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Root));
  return Collector.Refs.empty() ? nullptr : Collector.Refs.front();
}

/// True when Param (a non-const reference parameter of some callee)
/// is WRITTEN before any READ of it, straight-line, among Body's own
/// top-level statements — Body is the callee's own CompoundStmt. This
/// is exactly findFirstUninitializedRead's own read/write-ordering
/// question, restated for a ParmVarDecl that starts the callee's body
/// already bound to the caller's object (a parameter is never itself
/// "uninitialized" the way a local is — the question here is only
/// which happens first, a write or a read, since a caller passing an
/// indeterminate object by reference needs the callee to write it
/// before reading it, exactly the way an ordinary local does after its
/// own first assignment). Scope: straight-line callee body only (no
/// if/loop) — a callee whose write is inside a branch is beyond this
/// reader's straight-line-plus-one-level scope elsewhere in this file,
/// so it is read the same way here: false, not approximated.
bool paramWrittenBeforeRead(const clang::CompoundStmt &CalleeBody,
                            const clang::ParmVarDecl &Param) {
  for (const clang::Stmt *S : CalleeBody.body()) {
    const clang::Expr *RHS = nullptr;
    if (isPlainAssignmentToVar(S, Param, &RHS)) {
      // The assignment's own RHS is itself checked for a read first —
      // `y = y + 1;` reads y before this assignment writes it.
      return !firstRefTo(RHS, Param);
    }
    if (firstRefTo(S, Param))
      return false; // a read before any write.
  }
  return false; // never written at all on this straight-line body.
}

/// True when S is a top-level call statement (a CallExpr, or a
/// CallExpr wrapped in an ExprWithCleanups) whose direct callee has a
/// definition available in this translation unit (getDirectCallee's
/// own hasBody()) and whose argument list passes Var — peeled to a
/// DeclRefExpr — to a non-const LVALUE-REFERENCE parameter (`T &p`,
/// never `const T &p`, which only reads the caller's object) that
/// paramWrittenBeforeRead confirms is written before any read inside
/// the callee's own straight-line body. Under that shape the call
/// itself is Var's own initializing write, by the same reasoning
/// isPlainAssignmentToVar's RHS check applies to a direct `Var = ...;`
/// — the callee genuinely writes Var's storage through the reference
/// before it could read the caller's indeterminate value.
bool isReferenceWriteBeforeReadCall(const clang::Stmt *S,
                                    const clang::VarDecl &Var) {
  const auto *E = clang::dyn_cast<clang::Expr>(S);
  if (!E)
    return false;
  E = E->IgnoreImplicit()->IgnoreParens();
  const auto *Call = clang::dyn_cast<clang::CallExpr>(E);
  if (!Call)
    return false;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || !Callee->hasBody())
    return false;
  const auto *CalleeBody =
      clang::dyn_cast<clang::CompoundStmt>(Callee->getBody());
  if (!CalleeBody)
    return false;

  for (unsigned I = 0; I < Call->getNumArgs() && I < Callee->getNumParams();
       ++I) {
    const clang::DeclRefExpr *ArgRef = clang::dyn_cast<clang::DeclRefExpr>(
        Call->getArg(I)->IgnoreParenImpCasts());
    if (!ArgRef || ArgRef->getDecl() != &Var)
      continue;
    const clang::ParmVarDecl *Param = Callee->getParamDecl(I);
    clang::QualType ParamType = Param->getType();
    if (!ParamType->isLValueReferenceType())
      continue;
    if (ParamType.getNonReferenceType().isConstQualified())
      continue; // a const& only reads Var; it does not write it.
    if (paramWrittenBeforeRead(*CalleeBody, *Param))
      return true;
  }
  return false;
}

/// True when Arg, peeled, is `Var` (the array's own decayed pointer,
/// naming its first element) or `Var + <anything>` (an offset from
/// it, `buf + sizeof(buf)` being the fixture's own upper-bound shape)
/// — either endpoint of the `[first, last)` range std::to_chars'
/// own \range{first}{last} argument pair names.
bool isArrayRangeEndpoint(const clang::Expr *Arg, const clang::VarDecl &Var) {
  Arg = Arg->IgnoreParenImpCasts();
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Arg))
    return Ref->getDecl() == &Var;
  if (const auto *BinOp = clang::dyn_cast<clang::BinaryOperator>(Arg);
      BinOp && BinOp->getOpcode() == clang::BO_Add) {
    const auto *LHSRef = clang::dyn_cast<clang::DeclRefExpr>(
        BinOp->getLHS()->IgnoreParenImpCasts());
    return LHSRef && LHSRef->getDecl() == &Var;
  }
  return false;
}

/// True when S is `std::to_chars(<range endpoint of Var>,
/// <range endpoint of Var>, ...)` — specifications/cpp/source/
/// text.tex [charconv.to.chars] line 96: "All functions named
/// to_chars convert value into a character string by successively
/// FILLING the range [first, last)" — a pure-write library contract
/// naming Var's own array storage as its output buffer, never reading
/// what that storage already holds. Matched by the callee's bare
/// identifier (the fixture's own unqualified-lookup spelling via
/// `using namespace std;`-free `std::to_chars`, read the same
/// identifier-only way UseAfterMove.cpp's moveArgumentIfNamesVar reads
/// `std::move`), with both of the first two arguments recognized as
/// one of Var's own [first, last) endpoints — the shape this unit
/// reads as "writes Var, never reads it," so a call of this exact
/// shape does not count as a read the way an ordinary call argument
/// naming Var otherwise would.
bool isToCharsFillOf(const clang::Stmt *S, const clang::VarDecl &Var) {
  // The call may stand as its own expression statement (`to_chars(buf,
  // buf + sizeof(buf), x);`) or initialize a local holding the
  // to_chars_result (`auto written = to_chars(buf, ...);`). Both fill
  // Var's array the same way; the second keeps the returned `ptr`, which
  // is the one-past-the-end pointer [charconv.to.chars] names, so a
  // round-trip through from_chars can bound the written text. Peel a
  // single-variable DeclStmt to its initializer before matching.
  const clang::Expr *Expr = clang::dyn_cast<clang::Expr>(S);
  if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S)) {
    if (!DS->isSingleDecl())
      return false;
    const auto *Init = clang::dyn_cast<clang::VarDecl>(DS->getSingleDecl());
    if (!Init || !Init->hasInit())
      return false;
    Expr = Init->getInit();
  }
  if (!Expr)
    return false;
  const auto *Call =
      clang::dyn_cast<clang::CallExpr>(Expr->IgnoreParenImpCasts());
  if (!Call || Call->getNumArgs() < 2)
    return false;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || !Callee->getIdentifier() ||
      Callee->getIdentifier()->getName() != "to_chars")
    return false;
  return isArrayRangeEndpoint(Call->getArg(0), Var) &&
         isArrayRangeEndpoint(Call->getArg(1), Var);
}

/// The first READ of Var among Body's top-level statements that
/// precedes any plain assignment to Var, or nullptr once an assignment
/// discharges it (or no read exists). An assignment's own RHS is
/// checked for a read first (`y = f(y);` reads before it writes);
/// the assignment target itself is a write, never a read — measured
/// on e-lifetime.cpp's `Holder y; y = std::move(x);` row. A
/// std::to_chars call naming Var as its own [first, last) output range
/// (isToCharsFillOf) is likewise a write, never a read, per that
/// function's own library-contract citation.
const clang::DeclRefExpr *firstPreAssignmentRead(const clang::CompoundStmt &Body,
                                                  const clang::VarDecl &Var) {
  for (const clang::Stmt *S : Body.body()) {
    const clang::Expr *RHS = nullptr;
    if (isPlainAssignmentToVar(S, Var, &RHS)) {
      if (const clang::DeclRefExpr *Read = firstRefTo(RHS, Var))
        return Read;
      return nullptr;
    }
    if (isToCharsFillOf(S, Var))
      return nullptr; // a recognized write, not a read — Var discharges here.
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

/// True when Branch (a single statement or a CompoundStmt, walked at
/// its own top level only — no nested if/loop) contains a plain
/// `Flag = true;` assignment to Flag, a bool-typed VarDecl. The same
/// shape isPlainAssignmentToVar reads for Var, applied to a boolean
/// flag's own true-literal assignment.
bool assignsTrueTo(const clang::Stmt *Branch, const clang::VarDecl &Flag) {
  if (!Branch)
    return false;
  auto isTrueAssignTo = [&Flag](const clang::Stmt *S) {
    const clang::Expr *RHS = nullptr;
    if (!isPlainAssignmentToVar(S, Flag, &RHS))
      return false;
    const auto *BL =
        clang::dyn_cast<clang::CXXBoolLiteralExpr>(RHS->IgnoreParenImpCasts());
    return BL && BL->getValue();
  };
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Branch)) {
    for (const clang::Stmt *S : Compound->body())
      if (isTrueAssignTo(S))
        return true;
    return false;
  }
  return isTrueAssignTo(Branch);
}

/// True when Branch (straight-line, no nested if/loop — branchReadable
/// already confirms this at the call site) contains a plain assignment
/// to Var anywhere at its own top level, regardless of Var's own RHS
/// value — the same "does this branch assign Var at all" question
/// BranchOutcome::Assigns answers, restated as a standalone predicate
/// since the flag-guard recognizer below needs it without the rest of
/// walkBranchForVar's read-tracking machinery.
bool assignsVarAnywhere(const clang::Stmt *Branch, const clang::VarDecl &Var) {
  if (!Branch)
    return false;
  auto isAssignTo = [&Var](const clang::Stmt *S) {
    const clang::Expr *RHS = nullptr;
    return isPlainAssignmentToVar(S, Var, &RHS);
  };
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Branch)) {
    for (const clang::Stmt *S : Compound->body())
      if (isAssignTo(S))
        return true;
    return false;
  }
  return isAssignTo(Branch);
}

/// True when Cond is a bare read of a bool-typed local Flag (`if
/// (initialized)`), and Body's own top-level statement list carries an
/// EARLIER single-level if whose THEN branch both assigns Var
/// (assignsVarAnywhere) and sets Flag true (assignsTrueTo), while its
/// ELSE branch (absent counts as not setting it) never sets Flag true.
/// Under that shape, Flag can only read true on a path where Var was
/// also assigned — Flag IS the initialization state made a value, the
/// same reading C1.guard's own header comment gives std::optional's
/// has_value(). A read of Var inside Cond's own THEN branch is
/// therefore admitted: Flag's truth already proves Var was written,
/// independent of this file's ordinary straight-line Assigned
/// tracking. Scope: ONE flag, ONE earlier if, straight-line branches
/// only — a nested form on either the seeding or the guarding if falls
/// through to the ordinary (undetermined-if-unread) tracking instead
/// of being approximated.
bool boolFlagGuardsVar(const clang::CompoundStmt &Body,
                       const clang::Expr *Cond, const clang::Stmt *GuardIf,
                       const clang::VarDecl &Var) {
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Cond->IgnoreParenImpCasts());
  if (!Ref)
    return false;
  const auto *Flag = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Flag || !Flag->getType().getCanonicalType()->isBooleanType())
    return false;

  for (const clang::Stmt *S : Body.body()) {
    if (S == GuardIf)
      break; // only an EARLIER if seeds the flag-guard relationship.
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If)
      continue;
    if (!branchReadable(If->getThen()) || !branchReadable(If->getElse()))
      continue;
    if (assignsTrueTo(If->getThen(), *Flag) &&
        assignsVarAnywhere(If->getThen(), Var) &&
        !assignsTrueTo(If->getElse(), *Flag))
      return true;
  }
  return false;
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
/// mirroring localVarWindowAtUse's own decline list. A DeclStmt
/// declaring some OTHER local is itself a read position: that other
/// local's own initializer expression (`int32_t copy = x;`) is checked
/// for a read of Var the same way an if-condition or an assignment's
/// RHS is — the newly-declared name itself never assigns Var (only a
/// plain `Var = ...;` statement does), so this only adds a read check,
/// never a write.
const clang::DeclRefExpr *findFirstUninitializedRead(
    const clang::CompoundStmt &Body, const clang::VarDecl &Var) {
  bool Assigned = false;

  for (const clang::Stmt *S : Body.body()) {
    // A bare nested block `{ ...; Var = ...; }` — not attached to an
    // if/loop, so it runs UNCONDITIONALLY, unlike an if's own
    // then/else arm. walkBranchForVar already reads exactly this
    // straight-line "does this branch assign Var, and does it read Var
    // first" question for an if's arm; a plain CompoundStmt at Body's
    // own top level is the same shape, just unconditionally executed
    // rather than gated by a condition. Reading it here — rather than
    // falling through to the generic firstRefTo(S, Var) below, which
    // finds no LHS-of-assignment read inside it (RefCollector already
    // skips that position) but also never sets Assigned — is what
    // C2.scope/C8.scope need: `int *p; { int x = 7; p = &x; }
    // return *p;` assigns p inside the nested block, so the return's
    // own read of p is NOT a pre-assignment read (LocalEscape.cpp owns
    // the real defect there — p is assigned, then dangling, not
    // uninitialized). Without this branch, the missing Assigned update
    // left every such read misreported as uninitialized-read alongside
    // LocalEscape's own correct local-escape finding on the identical
    // site.
    if (const auto *Nested = clang::dyn_cast<clang::CompoundStmt>(S)) {
      BranchOutcome NestedOutcome = walkBranchForVar(Nested, Var, Assigned);
      if (!Assigned && NestedOutcome.Read)
        return NestedOutcome.Read;
      Assigned = Assigned || NestedOutcome.Assigns;
      continue;
    }

    if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S)) {
      // A DeclStmt declares a NEW name; it can never itself assign Var
      // (only a plain `Var = ...;` statement, handled below, does
      // that) — but a declared VarDecl's own initializer is a read
      // position exactly like an if-condition or an assignment's RHS:
      // `int32_t copy = x;` reads x through copy's own Init expression.
      // Every declared VarDecl in this DeclStmt is checked (a
      // multi-declarator DeclStmt, `int a = x, b = y;`, reads each
      // initializer in source order).
      if (!Assigned) {
        for (const clang::Decl *D : DS->decls()) {
          const auto *DeclaredVar = clang::dyn_cast<clang::VarDecl>(D);
          if (!DeclaredVar || !DeclaredVar->hasInit())
            continue;
          if (const clang::DeclRefExpr *Read =
                  firstRefTo(DeclaredVar->getInit(), Var))
            return Read;
        }
      }
      continue;
    }

    const clang::Expr *RHS = nullptr;
    if (isPlainAssignmentToVar(S, Var, &RHS)) {
      if (!Assigned) {
        if (const clang::DeclRefExpr *Read = firstRefTo(RHS, Var))
          return Read;
      }
      Assigned = true;
      continue;
    }

    // A call passing Var by reference to a callee that writes the
    // corresponding parameter before reading it (isReferenceWriteBeforeReadCall)
    // is Var's own initializing write, the same discharge a plain
    // `Var = ...;` gives — the callee's own body, not this statement's
    // syntax, proves the reference is written before read.
    if (!Assigned && isReferenceWriteBeforeReadCall(S, Var)) {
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

      // A boolean flag proven to read true only on a path where Var was
      // already assigned (boolFlagGuardsVar) admits every read inside
      // this if's own THEN branch outright — Cond's own truth already
      // proves Var initialized, independent of Assigned's ordinary
      // straight-line tracking. Only the guarded THEN branch is
      // admitted this way; the ELSE branch (and anything past the if
      // when only one arm assigns Var) still needs Var proven assigned
      // some other way.
      if (!Assigned && boolFlagGuardsVar(Body, If->getCond(), If, Var)) {
        BranchOutcome ElseOnly = walkBranchForVar(If->getElse(), Var, Assigned);
        if (ElseOnly.Read)
          return ElseOnly.Read;
        // The THEN branch is admitted by the flag guard itself (Var is
        // proven assigned whenever this branch runs); Assigned only
        // advances past the if when the ELSE arm ALSO assigns Var — the
        // same both-arms-join rule the ordinary path takes below.
        Assigned = Assigned || ElseOnly.Assigns;
        continue;
      }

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
          // The DISPATCH seam for this reader's own answer about Read,
          // mirroring ChronoInstant.cpp's checkChronoInstants: opened at
          // the READ itself, not at Var's own declaration — without a
          // span open, declineSpan writes onto no span at all, and
          // DerivationTrace::open's own root-level line-scope gate
          // (touchesRequestedLine) refuses a span that does not touch
          // the traced line, which Var's declaration line never does
          // for a read reported further down the same function.
          SpanScope Span("uninitialized-read", Read);
          std::string Gate =
              std::string("uninitialized-read-") + Declined + "-not-derived";
          Report(Read->getLocation(),
                 "undetermined: " +
                     projectedSentence(declineSpan(
                         Function->getASTContext(), Gate, Read, Read,
                         "no window — " + Var->getNameAsString() +
                             " is a " + std::string(Declined) +
                             " read before any assignment")));
        }
        continue;
      }

      if (isAddressTakenAnywhere(*Body, *Var)) {
        if (const clang::DeclRefExpr *Read =
                firstPreAssignmentRead(*Body, *Var)) {
          SpanScope Span("uninitialized-read", Read);
          Report(Read->getLocation(),
                 "undetermined: " +
                     projectedSentence(declineSpan(
                         Function->getASTContext(),
                         "uninitialized-read-address-taken-not-derived",
                         Read, Read,
                         "no window — " + Var->getNameAsString() +
                             "'s address is taken, so no straight-line "
                             "read derives it")));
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
