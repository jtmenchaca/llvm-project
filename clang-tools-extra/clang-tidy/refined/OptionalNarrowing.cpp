#include "OptionalNarrowing.h"
#include "DeclNames.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Mirrors NullDereference.cpp's NullState exactly, for std::optional's
/// own has_value()/does-not gate instead of a pointer's null gate.
enum class OptionalState { Empty, NonEmpty, Unknown };

/// True for a class-typed local/parameter whose canonical record is
/// std::optional<T> — read by qualified name, the same way
/// NullDereference.cpp's isSmartPointerRecord reads the three
/// std::*_ptr templates.
bool isOptionalRecord(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return false;
  return Record->getQualifiedNameAsString() == "std::optional";
}

/// Peels E down through every wrapper node that carries no judgment of
/// its own: parens, implicit casts (IgnoreParenImpCasts' own set),
/// ExprWithCleanups (a full-expression's own destructor-cleanup
/// wrapper — near-universal around a class-typed temporary/
/// construction, per this unit's own corpus-measured fix: `std::
/// optional<int32_t> opt;`'s implicit default-constructor call and
/// `std::optional<int32_t> opt = std::nullopt;`'s converting-
/// constructor call both surface wrapped in one), MaterializeTemporaryExpr
/// (a prvalue materialized for reference binding), AND a
/// CXXConstructExpr whose own constructor is a COPY or MOVE constructor
/// with exactly one argument (a pure "materialize a copy" node —
/// `packages/cpp/scripts/cpp-ast-dump.ts`'s own dump of
/// empty_optional_value_call proved this exact shape: `std::optional<
/// int32_t> opt = std::nullopt;`'s own initializer nests TWO
/// CXXConstructExprs — optional's own `optional(nullopt_t)` constructor,
/// whose single argument is ITSELF a `nullopt_t`'s own copy constructor
/// call (`void (const nullopt_t&)`) wrapping the DeclRefExpr to the
/// global `nullopt` — so a single peel of the outer CXXConstructExpr
/// alone is not enough; this copy-constructor peel is what reaches the
/// DeclRefExpr underneath). Loops rather than a single pass, since these
/// wrappers can nest arbitrarily deep.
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
      // read two ways, since isCopyOrMoveConstructor()'s own
      // [class.copy]-shaped check (first parameter a reference to the
      // constructor's OWN class) is the general rule, but this unit
      // reads it defensively rather than trusting that path alone: (a)
      // the general rule (Ctor->isCopyOrMoveConstructor()), or (b) the
      // constructed TYPE's own canonical record matches the single
      // argument's own canonical record type exactly (a copy/move/
      // converting-from-same-type construction has no independent
      // judgment of its own regardless of which constructor overload
      // Sema picked) — `nullopt_t`'s own `void (const nullopt_t&)`
      // constructor (proved via `pnpm cpp:ast:dump` on
      // empty_optional_value_call, nested inside optional(nullopt_t)'s
      // own single argument) is exactly this shape either way.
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

/// Peels casts/parens down to a DeclRefExpr naming a local/parameter
/// ValueDecl of std::optional<T> type, or nullptr.
///
/// The type is read through any REFERENCE and cv-qualification: a
/// range-for loop variable bound as `const auto& o` has type
/// `const std::optional<int32_t>&`, and getAsCXXRecordDecl() on a
/// reference type answers nullptr — so every read of such a name
/// answered "not an optional at all" and fell to this unit's aliasing
/// decline. That is A5.xfer.filter's whole loop body.
const clang::ValueDecl *optionalVar(const clang::Expr *E) {
  E = fullyPeeled(E);
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::ValueDecl>(Ref->getDecl());
  if (!Var)
    return nullptr;
  const clang::CXXRecordDecl *Record = Var->getType()
                                           .getCanonicalType()
                                           .getNonReferenceType()
                                           ->getAsCXXRecordDecl();
  if (!isOptionalRecord(Record))
    return nullptr;
  return Var;
}

/// True when E is `std::nullopt` (a DeclRefExpr naming the
/// std::nullopt_t constant) — the provably-empty initializer shape
/// this unit reads beyond a bare default-constructed declaration
/// ([optional.ctor]'s own `optional(nullopt_t) noexcept` \ensures
/// clause, the same "*this does not contain a value" postcondition
/// the default constructor carries).
bool isNulloptExpr(const clang::Expr *E) {
  E = fullyPeeled(E);
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return false;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  // The one std::nullopt singleton, read by qualified name — the same
  // by-name recognition NullDereference.cpp's isSmartPointerRecord
  // takes for a record type, applied here to a variable rather than a
  // class.
  return Var && Var->getQualifiedNameAsString() == "std::nullopt";
}

/// The optional-state a declaration's own initializer contributes.
/// Corpus-measured fix: a class-typed local ALWAYS carries a
/// CXXConstructExpr as its own initializer (VarDecl::hasInit() is TRUE
/// even for `std::optional<int32_t> opt;` — the implicit default-
/// constructor call clang always synthesizes for default-
/// initialization of a class type — so the "no initializer at all"
/// case this function used to gate on never actually occurs for this
/// unit's own recognized type), and that CXXConstructExpr (default OR
/// explicit) is frequently wrapped in an ExprWithCleanups (this unit's
/// own fullyPeeled strips it, see that function's own comment).
///
/// Three CXXConstructExpr shapes, read directly off the constructor's
/// own ARGUMENT COUNT (which constructor overload was actually
/// selected, not the source spelling):
///   - ZERO arguments: optional()'s own default constructor —
///     [optional.ctor] line 3706-3719, "*this does not contain a
///     value" — Empty. This is `std::optional<int32_t> opt;`'s actual
///     shape.
///   - ONE argument that is itself std::nullopt (isNulloptExpr, peeled
///     through the SAME fullyPeeled wrappers): optional(nullopt_t)'s
///     own constructor — same clause, same postcondition — Empty. This
///     is `std::optional<int32_t> opt = std::nullopt;`'s actual shape
///     (the nullopt_t-taking constructor, NOT a bare DeclRefExpr
///     initializer).
///   - ONE argument that is an integer literal: the value-converting
///     constructor ([optional.ctor] line 3837-3874, "*this contains a
///     value") — NonEmpty, narrowed to a literal initializer per this
///     file's own "read the value a set rides on" discipline.
/// Every other shape (a different argument count, a non-literal
/// non-nullopt single argument) is Unknown.
OptionalState stateOfInitializer(const clang::VarDecl &Var) {
  if (!Var.hasInit())
    return OptionalState::Unknown; // No CXXConstructExpr at all is not
                                    // a shape this unit's own recognized
                                    // std::optional<T> local takes; left
                                    // as the honest open state rather
                                    // than assuming a meaning.
  const clang::Expr *Init = fullyPeeled(Var.getInit());

  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
  if (!Construct) {
    // A bare `std::optional<int32_t> opt = 40;` COULD in principle
    // elide down to something other than a CXXConstructExpr on some
    // AST shape this unit has not seen — read the same three cases
    // directly off Init as a defensive fallback.
    if (isNulloptExpr(Init))
      return OptionalState::Empty;
    if (clang::isa<clang::IntegerLiteral>(Init))
      return OptionalState::NonEmpty;
    return OptionalState::Unknown;
  }

  if (Construct->getNumArgs() == 0)
    return OptionalState::Empty;
  if (Construct->getNumArgs() != 1)
    return OptionalState::Unknown;

  const clang::Expr *Arg = fullyPeeled(Construct->getArg(0));
  if (isNulloptExpr(Arg))
    return OptionalState::Empty;
  if (clang::isa<clang::IntegerLiteral>(Arg))
    return OptionalState::NonEmpty;
  return OptionalState::Unknown;
}

/// True when Cond is `opt` (a bare optional read — operator bool()'s
/// own truthiness test, [optional.observe] line 4476-4489: "true if
/// and only if *this contains a value") or `opt.has_value()` (the
/// same gate spelled as a named call, line 4491-4504) — the two
/// non-empty-excluding guard shapes this unit reads.
bool isNonEmptyGuard(const clang::Expr *Cond, const clang::ValueDecl *Var) {
  Cond = Cond->IgnoreParenImpCasts();
  if (optionalVar(Cond) == Var)
    return true;
  if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Cond)) {
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    if (!Method)
      return false;
    // `if (opt)` is a user-defined conversion: the condition lowers to a
    // CXXMemberCallExpr of std::optional's explicit operator bool
    // ([optional.observe]), which IgnoreParenImpCasts does not pass —
    // measured on p-surface-c.cpp's guarded_optional_param_bool. Read
    // both spellings of the same gate: has_value() and operator bool().
    const bool IsHasValue = simpleName(Method) == "has_value";
    const bool IsOperatorBool =
        clang::isa<clang::CXXConversionDecl>(Method) &&
        Method->getReturnType()->isBooleanType();
    if (!IsHasValue && !IsOperatorBool)
      return false;
    return optionalVar(Call->getImplicitObjectArgument()) == Var;
  }
  return false;
}

/// True when Cond proves Var non-empty EITHER directly (isNonEmptyGuard)
/// OR as one conjunct of an `&&` chain — `opt && *opt >= 0 && *opt <=
/// 10` proves opt non-empty for every conjunct, the SAME reading
/// NullDereference.cpp's own isNonNullGuardOrConjunct takes for a raw
/// pointer's `&&` chain, needed here for a THEN-branch-scoped read
/// (isNonEmptyGuard's own whole-condition check misses a conjunct
/// buried inside an `&&` when the read sits in the branch body rather
/// than the condition itself — the condition-interior case is
/// shortCircuitNonEmptyGuarded's own separate reading).
bool isNonEmptyGuardOrConjunct(const clang::Expr *Cond,
                               const clang::ValueDecl *Var) {
  Cond = Cond->IgnoreParenImpCasts();
  if (isNonEmptyGuard(Cond, Var))
    return true;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return isNonEmptyGuardOrConjunct(Bin->getLHS(), Var) ||
           isNonEmptyGuardOrConjunct(Bin->getRHS(), Var);
  return false;
}

/// Derives Var's optional-state at UseLoc — declaration initializer
/// only, no reassignment tracking (this unit's own first cut mirrors
/// NullDereference.cpp's localVarNullStateAtUse's straight-line scope,
/// narrowed further since no fixture row here reassigns an optional
/// after its declaration).
OptionalState localVarOptionalStateAtUse(const clang::VarDecl &Var) {
  return stateOfInitializer(Var);
}

/// True when the type is a std::ranges::filter_view specialization —
/// the type `values | std::views::filter(pred)` resolves to. Measured
/// with `pnpm cpp:ast:dump` on e2e/membership/A5.xfer.filter: the local
/// `filtered`'s canonical type is
/// `std::ranges::filter_view<std::ranges::ref_view<...>, (lambda ...)>`.
/// Read off the TYPE rather than by matching the pipe expression's own
/// spelling, which arrives as a tower of __pipeable/__bind_back_t
/// operator| and operator() calls no name match reads reliably.
bool isFilterViewType(clang::QualType QT) {
  const clang::CXXRecordDecl *Record =
      QT.getCanonicalType().getNonReferenceType()->getAsCXXRecordDecl();
  return Record && Record->getQualifiedNameAsString() ==
                       "std::ranges::filter_view";
}

/// True when a filter_view's own predicate is a has_value() test on its
/// single parameter. The predicate is the view's SECOND template
/// argument — a closure type whose operator() body states the test.
///
/// The lambda in the corpus is GENERIC (`[](const auto& o) { return
/// o.has_value(); }`), so the primary template's body holds a
/// CXXDependentScopeMemberExpr rather than a resolved call — measured.
/// Both spellings are read: a resolved CXXMemberCallExpr naming
/// has_value/operator bool, and the dependent member access naming
/// has_value.
bool isHasValuePredicateBody(const clang::Stmt *Body) {
  const clang::Stmt *Only = Body;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body)) {
    if (Compound->size() != 1)
      return false;
    Only = *Compound->body_begin();
  }
  const auto *Return = clang::dyn_cast<clang::ReturnStmt>(Only);
  if (!Return || !Return->getRetValue())
    return false;
  const clang::Expr *Value = Return->getRetValue()->IgnoreParenImpCasts();
  if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Value)) {
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    if (!Method)
      return false;
    if (simpleName(Method) == "has_value")
      return true;
    return clang::isa<clang::CXXConversionDecl>(Method) &&
           Method->getReturnType()->isBooleanType();
  }
  // The generic-lambda pattern: `o.has_value()` before instantiation is
  // a CallExpr over a CXXDependentScopeMemberExpr.
  const clang::Expr *Callee = Value;
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Value))
    Callee = Call->getCallee()->IgnoreParenImpCasts();
  if (const auto *Dependent =
          clang::dyn_cast<clang::CXXDependentScopeMemberExpr>(Callee))
    return Dependent->getMember().getAsString() == "has_value";
  return false;
}

/// True when the closure type Predicate names has a has_value() body.
bool predicateIsHasValue(const clang::CXXRecordDecl *Predicate) {
  if (!Predicate || !Predicate->isLambda())
    return false;
  // A generic lambda's operator() is a TEMPLATE; its templated decl
  // holds the pattern body this reader matches. A plain lambda's
  // operator() is an ordinary method.
  if (const clang::CXXMethodDecl *Call = Predicate->getLambdaCallOperator())
    if (Call->getBody() && isHasValuePredicateBody(Call->getBody()))
      return true;
  if (const clang::FunctionTemplateDecl *Template =
          Predicate->getDependentLambdaCallOperator())
    if (const clang::FunctionDecl *Pattern = Template->getTemplatedDecl())
      if (Pattern->getBody() && isHasValuePredicateBody(Pattern->getBody()))
        return true;
  return false;
}

/// True when QT is a filter_view whose predicate is a has_value() test.
bool isHasValueFilterViewType(clang::QualType QT) {
  if (!isFilterViewType(QT))
    return false;
  const auto *Specialization =
      clang::dyn_cast_or_null<clang::ClassTemplateSpecializationDecl>(
          QT.getCanonicalType().getNonReferenceType()->getAsCXXRecordDecl());
  if (!Specialization || Specialization->getTemplateArgs().size() < 2)
    return false;
  const clang::TemplateArgument &Predicate =
      Specialization->getTemplateArgs()[1];
  if (Predicate.getKind() != clang::TemplateArgument::Type)
    return false;
  return predicateIsHasValue(
      Predicate.getAsType().getCanonicalType()->getAsCXXRecordDecl());
}

/// True when Var is a range-for loop variable whose range is a
/// `views::filter(..., has_value)` view — every element such a view
/// visits satisfies the predicate ([range.filter.view]: the filter
/// view's begin() answers the first element for which the predicate
/// holds, and its iterator's ++ advances to the next such element), so
/// the loop variable contains a value at every use inside the loop
/// body. The premise is the view's own, not a guard's.
bool isFilteredPresentLoopVar(const clang::Stmt *Body,
                              const clang::VarDecl *Var) {
  if (!Body || !Var)
    return false;
  class Finder : public clang::RecursiveASTVisitor<Finder> {
  public:
    explicit Finder(const clang::VarDecl *Var) : Var(Var) {}
    bool VisitCXXForRangeStmt(clang::CXXForRangeStmt *Loop) {
      if (Loop->getLoopVariable() != Var || !Loop->getRangeInit())
        return true;
      // The range expression's own type is the view's type, whether the
      // loop pipes inline or iterates a local the pipe initialized —
      // one reading serves both.
      if (isHasValueFilterViewType(Loop->getRangeInit()->getType()))
        Filtered = true;
      return true;
    }
    const clang::VarDecl *Var;
    bool Filtered = false;
  };
  Finder Walk(Var);
  Walk.TraverseStmt(const_cast<clang::Stmt *>(Body));
  return Walk.Filtered;
}

/// True when Use's own BEGIN location falls within E's own
/// [begin,end] location span — read by SOURCE LOCATION via SM rather
/// than by AST tree containment (SourceRange::fullyContains), which
/// sidesteps any wrapper node (an ImplicitCastExpr, e.g.) whose own
/// range might not align exactly with the raw subtree an AST-shape
/// assumption expects. The SAME technique NullDereference.cpp's own
/// flattenLAndChain-based shortCircuitNonNullGuarded uses for its
/// flat leaf list, applied here per Lhs/Rhs pair instead of a
/// flattened list (this reader's own `||`/De Morgan arm still needs
/// the Lhs/Rhs tree structure, so it is not flattened the same way).
bool locationWithin(const clang::Expr *Use, const clang::Expr *E,
                    clang::SourceManager &SM) {
  clang::SourceLocation UseLoc = Use->getBeginLoc();
  return !SM.isBeforeInTranslationUnit(UseLoc, E->getBeginLoc()) &&
         !SM.isBeforeInTranslationUnit(E->getEndLoc(), UseLoc);
}

/// Mirrors NullDereference.cpp's hasDominatingNonNullGuard exactly,
/// A deref sitting INSIDE a condition, guarded by the condition's own
/// short-circuit: `opt.has_value() && <B using *opt>` evaluates B only
/// under a held gate ([expr.log.and]), and `!opt.has_value() || <B>`
/// only under the same gate ([expr.log.or]: the second operand is
/// evaluated only if the first is false). Recurses into whichever side
/// holds the use (read by locationWithin's own SM-based test), so
/// nested conjunctions inside the disjunct read too.
bool shortCircuitNonEmptyGuarded(const clang::Expr *Cond,
                                  const clang::Expr *Use,
                                  const clang::ValueDecl *Var,
                                  clang::SourceManager &SM) {
  Cond = Cond->IgnoreParenImpCasts();
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (!Bin)
    return false;
  const clang::Expr *Lhs = Bin->getLHS();
  const clang::Expr *Rhs = Bin->getRHS();
  const bool UseInRhs = locationWithin(Use, Rhs, SM);
  if (Bin->getOpcode() == clang::BO_LAnd && UseInRhs) {
    // `&&` is LEFT-associative ([expr.log.and]), so a three-conjunct
    // guard `opt.has_value() && *opt >= 0 && *opt <= 150` parses as
    // `(opt.has_value() && *opt >= 0) && (*opt <= 150)`. For a use in
    // the LAST conjunct, Lhs is itself a `&&` node, never the bare
    // guard — isNonEmptyGuard alone reads false on it and the whole
    // chain then answers unguarded, which is what put a refusal on
    // every range-guarded read in A5.guard.eq/ne/truthy/band and the
    // A5 sink rows. The gate the language actually provides is that
    // EVERYTHING in Lhs held before Rhs was evaluated, so any conjunct
    // ANYWHERE inside Lhs proving Var non-empty proves it here —
    // exactly the reading isNonEmptyGuardOrConjunct already carries
    // for the branch-body case.
    if (isNonEmptyGuardOrConjunct(Lhs, Var))
      return true;
    return shortCircuitNonEmptyGuarded(Rhs, Use, Var, SM);
  }
  if (Bin->getOpcode() == clang::BO_LOr && UseInRhs) {
    const auto *Not =
        clang::dyn_cast<clang::UnaryOperator>(Lhs->IgnoreParenImpCasts());
    if (Not && Not->getOpcode() == clang::UO_LNot &&
        isNonEmptyGuard(Not->getSubExpr(), Var))
      return true;
    return shortCircuitNonEmptyGuarded(Rhs, Use, Var, SM);
  }
  if (locationWithin(Use, Lhs, SM))
    return shortCircuitNonEmptyGuarded(Lhs, Use, Var, SM);
  if (UseInRhs)
    return shortCircuitNonEmptyGuarded(Rhs, Use, Var, SM);
  return false;
}

/// substituting isNonEmptyGuard for isNonNullGuard.
bool hasDominatingNonEmptyGuard(const clang::Stmt *Node, const clang::Expr *Use,
                                 const clang::ValueDecl *Var,
                                 clang::SourceManager &SM) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getCond() &&
        If->getCond()->getSourceRange().fullyContains(Use->getSourceRange()))
      return shortCircuitNonEmptyGuarded(If->getCond(), Use, Var, SM);
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isNonEmptyGuardOrConjunct(If->getCond(), Var))
        return true;
      return hasDominatingNonEmptyGuard(If->getThen(), Use, Var, SM);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingNonEmptyGuard(If->getElse(), Use, Var, SM);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingNonEmptyGuard(Child, Use, Var, SM);
  }
  return false;
}

/// True when Cond is `!opt` (Var's own truthiness, negated) or
/// `!opt.has_value()` — the early-exit guard's own condition shape
/// `if (!opt) return ...;` takes, mirroring NullDereference.cpp's
/// isNullGuard complemented for either non-empty-guard spelling
/// isNonEmptyGuard itself reads.
bool isEmptyGuard(const clang::Expr *Cond, const clang::ValueDecl *Var) {
  const auto *Not =
      clang::dyn_cast<clang::UnaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Not || Not->getOpcode() != clang::UO_LNot)
    return false;
  return isNonEmptyGuard(Not->getSubExpr(), Var);
}

/// True when Then unconditionally leaves the function — a bare
/// `return`, or a compound `{ ...; return ...; }` whose LAST statement
/// is a return (any number of statements before it: a declaration, an
/// assignment, ... — the block still always leaves the function on
/// exit, since nothing after a return statement can run and control
/// falls off the compound's own end exactly when its last statement's
/// own control does). GuardedDivide.cpp's/NullDereference.cpp's own
/// original thenAlwaysReturns required the return to be the ONE AND
/// ONLY statement (Compound->size() == 1) — correct for their own
/// fixtures' single-statement guard bodies, but A5.guard.eq's own
/// `if (!opt.has_value()) { Widened w{...}; return w; }` is a
/// TWO-statement block (a declaration then a return), which that
/// narrower check misses entirely — this reader checks the block's
/// OWN LAST statement instead of its element count.
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then)) {
    return !Compound->body_empty() &&
           clang::isa<clang::ReturnStmt>(*Compound->body_rbegin());
  }
  return false;
}

/// True when an early-exit guard `if (!opt) return ...;` (or
/// `if (!opt.has_value()) return ...;`, no `else`) dominates Use inside
/// Body's own top-level statement list — mirrors
/// NullDereference.cpp's own hasDominatingNullExitGuard exactly,
/// substituting the empty-guard reading for the null one.
bool hasDominatingEmptyExitGuard(const clang::CompoundStmt &Body,
                                 const clang::Expr *Use,
                                 const clang::ValueDecl *Var,
                                 clang::SourceManager &SM) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse() || !If->getThen())
      continue;
    if (!isEmptyGuard(If->getCond(), Var) || !thenAlwaysReturns(If->getThen()))
      continue;
    if (SM.isBeforeInTranslationUnit(If->getEndLoc(), Use->getBeginLoc()))
      return true;
  }
  return false;
}

/// Walks Body's own top-level compound statement for an
/// `if (!opt.has_value())`/`if (!opt)` guard (isEmptyGuard) whose
/// THEN-branch contains Use — the decided-empty mirror of
/// hasDominatingNonEmptyGuard/NullDereference.cpp's own
/// hasDominatingEqualityNullGuard: inside that branch, opt IS empty by
/// the condition's own truth, a fully-known fact (A5.guard.eq's own
/// "opt is nullopt on this arm" wording).
bool hasDominatingEmptyBranchGuard(const clang::Stmt *Node,
                                   const clang::Expr *Use,
                                   const clang::ValueDecl *Var) {
  if (Node == Use)
    return false;
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Node)) {
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(Use->getSourceRange())) {
      if (isEmptyGuard(If->getCond(), Var))
        return true;
      return hasDominatingEmptyBranchGuard(If->getThen(), Use, Var);
    }
    if (If->getElse() &&
        If->getElse()->getSourceRange().fullyContains(Use->getSourceRange()))
      return hasDominatingEmptyBranchGuard(If->getElse(), Use, Var);
    return false;
  }
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Node)) {
    for (const clang::Stmt *Child : Compound->body())
      if (Child->getSourceRange().fullyContains(Use->getSourceRange()))
        return hasDominatingEmptyBranchGuard(Child, Use, Var);
  }
  return false;
}

/// True when E, peeled of casts/parens, is `this` itself or a
/// MemberExpr/subscript chain rooted at it — mirrors
/// NullDereference.cpp's isRootedAtThis exactly (the current object's
/// own storage is not this unit's aliasing construct at all).
bool isRootedAtThis(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (clang::isa<clang::CXXThisExpr>(E))
    return true;
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(E))
    return isRootedAtThis(Member->getBase());
  return false;
}

/// The three read-site SHAPES this unit's message composition
/// distinguishes, per the fixtures' own designated wording: `*opt`
/// (Star), `opt->member` (Arrow — the fixtures name the accessed
/// member in the message, A5.xfer.chain's own "opt->a without a
/// presence guard is refused"), `opt.value()` (Value — its own \throws
/// clause gets its own wording, A5.sink.assign/A5.xfer.unwrap's own
/// "opt.value() without a presence guard throws bad_optional_access").
enum class OptionalReadShape { Star, Arrow, Value };

/// Every operator*()/operator->() call on a recognized std::optional<T>
/// receiver — a CXXOperatorCallExpr, the same overloaded-operator shape
/// NullDereference.cpp's own DereferenceCollector reads for a smart
/// pointer. has_value()/operator bool() calls are never collected here
/// — they are read directly by isNonEmptyGuard as the GUARD shape, not
/// a value-read site. An arrow call feeding a MemberExpr (`opt->a`) is
/// collected via VisitMemberExpr instead (Member's own MemberDecl
/// carries the accessed name the fixtures' own wording needs) — this
/// visitor tracks which operator-> calls were already claimed that way
/// (ClaimedArrowCalls) and skips them here, since
/// RecursiveASTVisitor visits the outer MemberExpr before its inner
/// base call.
class OptionalReadCollector
    : public clang::RecursiveASTVisitor<OptionalReadCollector> {
public:
  bool VisitMemberExpr(clang::MemberExpr *Member) {
    if (!Member->isArrow())
      return true;
    const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(
        Member->getBase()->IgnoreParenImpCasts());
    if (!Call || Call->getOperator() != clang::OO_Arrow ||
        Call->getNumArgs() != 1)
      return true;
    const clang::Expr *Receiver = Call->getArg(0);
    if (!isOptionalRecord(
            Receiver->IgnoreParenImpCasts()->getType()->getAsCXXRecordDecl()))
      return true;
    if (isRootedAtThis(Receiver))
      return true;
    ClaimedArrowCalls.insert(Call);
    Sites.push_back({Member, Receiver, OptionalReadShape::Arrow,
                     simpleName(Member->getMemberDecl()).str()});
    return true;
  }

  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Call) {
    if (Call->getOperator() != clang::OO_Star &&
        Call->getOperator() != clang::OO_Arrow)
      return true;
    if (Call->getNumArgs() != 1)
      return true;
    if (Call->getOperator() == clang::OO_Arrow &&
        ClaimedArrowCalls.contains(Call))
      return true; // already collected via the enclosing MemberExpr.
    const clang::Expr *Receiver = Call->getArg(0);
    if (!isOptionalRecord(
            Receiver->IgnoreParenImpCasts()->getType()->getAsCXXRecordDecl()))
      return true;
    if (isRootedAtThis(Receiver))
      return true;
    OptionalReadShape Shape = Call->getOperator() == clang::OO_Star
                                  ? OptionalReadShape::Star
                                  : OptionalReadShape::Arrow;
    Sites.push_back({Call, Receiver, Shape, ""});
    return true;
  }

  /// `opt.value()` — the named-call twin of operator*(), same
  /// \hardexpects has_value() premise ([optional.observe] line
  /// 4506-...).
  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *Call) {
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    if (!Method || Method->getNameAsString() != "value")
      return true;
    const clang::Expr *Receiver = Call->getImplicitObjectArgument();
    if (!isOptionalRecord(
            Receiver->IgnoreParenImpCasts()->getType()->getAsCXXRecordDecl()))
      return true;
    if (isRootedAtThis(Receiver))
      return true;
    Sites.push_back({Call, Receiver, OptionalReadShape::Value, ""});
    return true;
  }

  struct Site {
    const clang::Expr *Read;
    const clang::Expr *Base;
    OptionalReadShape Shape;
    std::string MemberName; // only set for Shape == Arrow.
  };
  std::vector<Site> Sites;

private:
  llvm::DenseSet<const clang::CXXOperatorCallExpr *> ClaimedArrowCalls;
};

} // namespace

void checkOptionalNarrowing(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  clang::SourceManager &SM = Function->getASTContext().getSourceManager();

  OptionalReadCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const auto &Site : Collector.Sites) {
    const clang::Expr *Read = Site.Read;
    const clang::ValueDecl *Var = optionalVar(Site.Base);
    if (!Var) {
      // A field of the current object accessed through `this` is
      // excluded at collection time (isRootedAtThis); any other shape
      // reaching here (a data member accessed via another object, a
      // function's optional-typed return read directly, a reference
      // alias) is this unit's own aliasing decline.
      Report(Read->getBeginLoc(),
             "undetermined: optional-state-through-aliasing-not-derived");
      continue;
    }

    clang::SourceLocation Loc = Read->getBeginLoc();
    OptionalState State;
    if (const auto *LoopVar = clang::dyn_cast<clang::VarDecl>(Var);
        LoopVar && isFilteredPresentLoopVar(Body, LoopVar)) {
      // The view's own premise, not a guard's: every element a
      // `views::filter(..., has_value)` view visits satisfies the
      // predicate ([range.filter.view]), so this loop variable contains
      // a value at every use inside the body.
      State = OptionalState::NonEmpty;
    } else if (const auto *LocalVar = clang::dyn_cast<clang::VarDecl>(Var);
               LocalVar && LocalVar->isLocalVarDecl()) {
      State = localVarOptionalStateAtUse(*LocalVar);
    } else {
      // A ParmVarDecl has no declaration-site initializer this unit
      // reads: it starts Unknown, mirroring NullDereference.cpp's own
      // parameter posture.
      State = OptionalState::Unknown;
    }

    if (State == OptionalState::NonEmpty)
      continue; // determined defined: no diagnostic owed on this row.

    const std::string Name = Var->getNameAsString();

    // A dereference sitting inside the THEN-branch of a dominating
    // `if (!opt.has_value())`/`if (!opt)` guard is a decided fire
    // under its own branch-scoped wording (A5.guard.eq's own "opt is
    // nullopt on this arm") — independent of whatever straight-line
    // State otherwise derived.
    if (hasDominatingEmptyBranchGuard(Body, Read, Var)) {
      // An absence arm nested INSIDE a guard that already proved
      // presence is unreachable: `if (opt.has_value()) { if (!opt) {
      // ... } }` states two contradictory things about the same
      // optional, and [optional.observe] (utilities.tex line 4498-4499)
      // makes has_value() exact, so the inner arm runs for no value at
      // all. No value reaches this read, so no membership claim is owed
      // here — the one error the defect earns sits at the dead
      // condition, which DeadGuard.cpp already reports. Reporting here
      // too would put a second error on the same defect, at a position
      // the row does not designate.
      if (hasDominatingNonEmptyGuard(Body, Read, Var, SM))
        continue;
      Report(Loc, "uninitialized-read: " + Name +
                      " is nullopt on this arm; dereferencing it is "
                      "refused");
      continue;
    }

    if (State == OptionalState::Empty) {
      // A fully-known construction: the optional's straight-line-
      // derived state is provably empty at this exact read — the same
      // decided-fire posture as the branch-scoped case above, stated
      // with the general "may be nullopt" wording since there is no
      // guard branch to name.
      Report(Loc, "uninitialized-read: " + Name +
                      " may be nullopt; dereferencing it without a "
                      "presence guard is refused");
      continue;
    }

    if (hasDominatingNonEmptyGuard(Body, Read, Var, SM))
      continue; // determined defined: no diagnostic owed on this row.
    if (hasDominatingEmptyExitGuard(*Body, Read, Var, SM))
      continue; // determined defined: no diagnostic owed on this row.

    // No guard proves Var non-empty here: [optional.observe]'s own
    // \hardexpects clause makes reading an unproven-empty optional
    // refused outright, so this is itself the fully-known fact — a
    // decided fire, not a deferred "undetermined" answer, worded per
    // the read's own site shape (A5.xfer.chain's own arrow wording
    // names the accessed member; A5.sink.assign's/A5.xfer.unwrap's own
    // .value() wording names its own \throws clause).
    switch (Site.Shape) {
    case OptionalReadShape::Arrow:
      Report(Loc, "null-dereference: " + Name + " may be nullopt; " + Name +
                      "->" + Site.MemberName +
                      " without a presence guard is refused");
      break;
    case OptionalReadShape::Value:
      Report(Loc, "uninitialized-read: " + Name + " may be nullopt; " + Name +
                      ".value() without a presence guard throws "
                      "bad_optional_access");
      break;
    case OptionalReadShape::Star:
      Report(Loc, "uninitialized-read: " + Name +
                      " may be nullopt; dereferencing it without a "
                      "presence guard is refused");
      break;
    }
  }
}

} // namespace clang::tidy::refined
