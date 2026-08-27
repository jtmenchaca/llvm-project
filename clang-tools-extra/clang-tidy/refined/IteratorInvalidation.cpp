#include "IteratorInvalidation.h"
#include "DerivationTrace.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Peels casts/parens down to a DeclRefExpr naming Var, or nullptr —
/// the same shape HeapDiscipline.cpp's/UseAfterMove.cpp's refToVar
/// take, mirrored here.
const clang::DeclRefExpr *refToVar(const clang::Expr *E,
                                    const clang::VarDecl *Var) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref || Ref->getDecl() != Var)
    return nullptr;
  return Ref;
}

/// The container families this unit distinguishes, each with its own
/// invalidation rule per this file's header comment: Vector reads
/// [vector.modifiers]/[vector.capacity]/[sequence.reqmts]'s clear()
/// row unchanged; NodeBased reads [associative.reqmts]/
/// [list.modifiers] (insert preserves, erase invalidates only the
/// erased element — read here as reallocation-not-excluded, since this
/// unit's single-iterator tracking cannot tell "the erased element"
/// from "some other live iterator into the same container"); Unordered
/// is NodeBased's own rule PLUS a rehash-conditional insert
/// ([unord.req]); Deque and String are named refusals, each by its own
/// construct.
enum class ContainerFamily { Vector, NodeBased, Unordered, Deque, String };

/// One local container VarDecl's own family, or nullopt when Var is not
/// a container this unit tracks at all (a non-container local, or a
/// standard container shape outside this unit's recognized set).
std::optional<ContainerFamily> containerFamilyOf(const clang::VarDecl *Var) {
  if (!Var->isLocalVarDecl())
    return std::nullopt;
  const clang::CXXRecordDecl *Record =
      Var->getType().getCanonicalType()->getAsCXXRecordDecl();
  if (!Record)
    return std::nullopt;
  const std::string Name = Record->getQualifiedNameAsString();
  if (Name == "std::vector")
    return ContainerFamily::Vector;
  if (Name == "std::deque")
    return ContainerFamily::Deque;
  if (Name == "std::basic_string")
    return ContainerFamily::String;
  static const char *const NodeBased[] = {
      "std::list", "std::forward_list", "std::map",    "std::multimap",
      "std::set",  "std::multiset"};
  for (const char *Other : NodeBased)
    if (Name == Other)
      return ContainerFamily::NodeBased;
  static const char *const UnorderedNames[] = {
      "std::unordered_map", "std::unordered_multimap", "std::unordered_set",
      "std::unordered_multiset"};
  for (const char *Other : UnorderedNames)
    if (Name == Other)
      return ContainerFamily::Unordered;
  return std::nullopt;
}

/// The construct name a Deque/String family names its own refusal by —
/// only these two families are ever unreadable outright; every other
/// family has a rule this unit reads (Vector's existing rule, or the
/// new NodeBased/Unordered rule below).
llvm::StringRef refusedConstructName(ContainerFamily Family) {
  switch (Family) {
  case ContainerFamily::Deque:
    return "deque";
  case ContainerFamily::String:
    return "string";
  default:
    return "";
  }
}

bool familyIsRefused(ContainerFamily Family) {
  return Family == ContainerFamily::Deque || Family == ContainerFamily::String;
}

/// The mutating member-call shapes this unit reads, and which
/// invalidation rule ([sequence.reqmts]'s general a.clear() row,
/// [vector.modifiers]'s erase()/insert()/push_back()/emplace_back(),
/// [vector.capacity]'s resize()) each one names.
enum class Mutator {
  PushBack,
  EmplaceBack,
  Insert,
  Erase,
  ResizeGrow,
  ResizeShrink,
  Clear
};

llvm::StringRef mutatorName(Mutator M) {
  switch (M) {
  case Mutator::PushBack:
    return "push_back";
  case Mutator::EmplaceBack:
    return "emplace_back";
  case Mutator::Insert:
    return "insert";
  case Mutator::Erase:
    return "erase";
  case Mutator::ResizeGrow:
    return "resize";
  case Mutator::ResizeShrink:
    return "resize";
  case Mutator::Clear:
    return "clear";
  }
  return "";
}

/// One iterator local's own live/invalidated state, threaded across
/// Body's top-level statement list the same single-pass way
/// HeapDiscipline.cpp's walkPointer threads HeapState.
enum class IteratorState { Live, Invalidated, ReallocationNotExcluded };

/// One mutator's own effect on an iterator tracked into a container of
/// the given Family — the three-state IteratorState transition
/// walkIterator threads, stated once per family here rather than
/// re-derived at each call site:
///   - Vector: [vector.modifiers]'s erase() row ("Invalidates
///     iterators and references at or after the point of the erase"),
///     [sequence.reqmts]'s general clear() row, and resize()-shrink's
///     own composition with erase() are UNCONDITIONAL (Invalidated).
///     push_back/emplace_back/insert/resize-grow are all
///     reallocation-conditional per [vector.modifiers]'s remarks
///     paragraph ("Causes reallocation if the new size is greater than
///     the old capacity ... If no reallocation happens ... those at or
///     after the insertion point ... are invalidated") — read as
///     ReallocationNotExcluded, not Invalidated.
///   - NodeBased ([associative.reqmts]/[list.modifiers]): insert
///     preserves every existing iterator (Live — no state change);
///     erase invalidates only the ERASED element's own iterator, a
///     distinction this unit's single-iterator-per-declaration
///     tracking cannot separate from "some other live iterator into
///     the same container," so erase reads as
///     ReallocationNotExcluded, the same "cannot exclude" shape
///     vector's own conditional mutators take; clear invalidates
///     unconditionally (Invalidated), same as vector's.
///   - Unordered ([unord.req]): NodeBased's own erase/clear rule,
///     PLUS insert is ALSO ReallocationNotExcluded (a load-factor-
///     exceeding insert triggers a rehash, invalidating every
///     iterator — not statically excludable from the AST alone,
///     mirroring vector's own "cannot exclude reallocation" posture
///     for push_back/insert).
/// resize/push_back/emplace_back never occur for NodeBased/Unordered
/// (neither family declares those members, so mutatorOf never
/// produces them for a container of these families) — their arms
/// below are still total switches so this stays a fail-fast build
/// error, never a silent fallthrough, if that ever changes.
IteratorState mutatorEffect(Mutator M, ContainerFamily Family) {
  switch (Family) {
  case ContainerFamily::Vector:
    switch (M) {
    case Mutator::Erase:
    case Mutator::Clear:
    case Mutator::ResizeShrink:
      return IteratorState::Invalidated;
    case Mutator::PushBack:
    case Mutator::EmplaceBack:
    case Mutator::Insert:
    case Mutator::ResizeGrow:
      return IteratorState::ReallocationNotExcluded;
    }
    break;
  case ContainerFamily::NodeBased:
    switch (M) {
    case Mutator::Insert:
      return IteratorState::Live;
    case Mutator::Erase:
      return IteratorState::ReallocationNotExcluded;
    case Mutator::Clear:
      return IteratorState::Invalidated;
    case Mutator::PushBack:
    case Mutator::EmplaceBack:
    case Mutator::ResizeGrow:
    case Mutator::ResizeShrink:
      return IteratorState::Invalidated;
    }
    break;
  case ContainerFamily::Unordered:
    switch (M) {
    case Mutator::Insert:
    case Mutator::Erase:
      return IteratorState::ReallocationNotExcluded;
    case Mutator::Clear:
      return IteratorState::Invalidated;
    case Mutator::PushBack:
    case Mutator::EmplaceBack:
    case Mutator::ResizeGrow:
    case Mutator::ResizeShrink:
      return IteratorState::Invalidated;
    }
    break;
  case ContainerFamily::Deque:
  case ContainerFamily::String:
    // Never reached: Deque/String locals never enter walkIterator at
    // all (familyIsRefused's own container never has an iterator
    // tracked past isBeginOrEndCallOn — see checkIteratorInvalidation).
    return IteratorState::Invalidated;
  }
  return IteratorState::Invalidated;
}

/// True when Call is `v.<Method>(...)` — a CXXMemberCallExpr whose
/// implicit object argument (peeled) names Var and whose callee method
/// has the identifier Method.
bool isMemberCallOn(const clang::CXXMemberCallExpr *Call,
                     const clang::VarDecl *Var, llvm::StringRef Method) {
  const clang::CXXMethodDecl *MD = Call->getMethodDecl();
  if (!MD || !MD->getIdentifier() || MD->getIdentifier()->getName() != Method)
    return false;
  return refToVar(Call->getImplicitObjectArgument(), Var) != nullptr;
}

/// True when S is a mutating call on Var this unit recognizes, and (via
/// Out) which Mutator it is. resize()'s sole integer-literal argument
/// is compared against 0: [vector.capacity] states resize(sz) erases
/// the tail when `sz < size()`, so a literal-0 argument is the one
/// value this walk can confirm is <= any runtime size() without
/// knowing size() itself, and is read as the unconditional shrink case;
/// every other literal or non-literal argument is read as the
/// conservative (reallocation-conditional) grow case.
bool mutatorOf(const clang::Stmt *S, const clang::VarDecl *Var,
               Mutator &Out) {
  const auto *Expr = clang::dyn_cast<clang::Expr>(S);
  if (!Expr)
    return false;
  const auto *Call =
      clang::dyn_cast<clang::CXXMemberCallExpr>(Expr->IgnoreParenImpCasts());
  if (!Call)
    return false;

  if (isMemberCallOn(Call, Var, "push_back")) {
    Out = Mutator::PushBack;
    return true;
  }
  if (isMemberCallOn(Call, Var, "emplace_back")) {
    Out = Mutator::EmplaceBack;
    return true;
  }
  if (isMemberCallOn(Call, Var, "insert")) {
    Out = Mutator::Insert;
    return true;
  }
  if (isMemberCallOn(Call, Var, "erase")) {
    Out = Mutator::Erase;
    return true;
  }
  if (isMemberCallOn(Call, Var, "clear")) {
    Out = Mutator::Clear;
    return true;
  }
  if (isMemberCallOn(Call, Var, "resize")) {
    if (Call->getNumArgs() == 1) {
      clang::Expr::EvalResult Result;
      if (!Call->getArg(0)->isValueDependent() &&
          Call->getArg(0)->EvaluateAsInt(Result, Var->getASTContext()) &&
          Result.Val.getInt().getExtValue() == 0) {
        Out = Mutator::ResizeShrink;
        return true;
      }
    }
    Out = Mutator::ResizeGrow;
    return true;
  }
  return false;
}

/// True when Init is `v.begin()`/`v.end()` for the container Var — the
/// shape this unit seeds an iterator local from.
bool isBeginOrEndCallOn(const clang::Expr *Init, const clang::VarDecl *Var) {
  const auto *Call =
      clang::dyn_cast<clang::CXXMemberCallExpr>(Init->IgnoreParenImpCasts());
  if (!Call)
    return false;
  return isMemberCallOn(Call, Var, "begin") ||
         isMemberCallOn(Call, Var, "end");
}

/// One (iterator VarDecl, source container VarDecl, source's own
/// family) pair from a declaration `auto it = c.begin();` (or `.end()`)
/// directly in Body's top-level statement list.
struct IteratorDecl {
  const clang::VarDecl *Iterator;
  const clang::VarDecl *Source;
  ContainerFamily Family;
};

/// One tracked local container: its VarDecl and its own family — the
/// pair every collector below reads instead of a bare VarDecl list, so
/// a Vector/NodeBased/Unordered container's own mutator rule (read
/// through mutatorEffect) and a Deque/String container's own refusal
/// (familyIsRefused) both travel with the VarDecl from collection
/// through to walkIterator/checkRangeForSelfMutation.
struct TrackedContainer {
  const clang::VarDecl *Var;
  ContainerFamily Family;
};

std::vector<IteratorDecl>
iteratorCandidates(const clang::CompoundStmt &Body,
                    const std::vector<TrackedContainer> &Containers) {
  std::vector<IteratorDecl> Found;
  for (const clang::Stmt *S : Body.body()) {
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls()) {
      const auto *VD = clang::dyn_cast<clang::VarDecl>(D);
      if (!VD || !VD->hasInit())
        continue;
      for (const TrackedContainer &Container : Containers) {
        if (isBeginOrEndCallOn(VD->getInit(), Container.Var)) {
          Found.push_back({VD, Container.Var, Container.Family});
          break;
        }
      }
    }
  }
  return Found;
}

/// True for the OverloadedOperatorKind values this unit reads as a
/// USE of the iterator it operates on — deref (`*it`), increment
/// (`++it`/`it++`), and every relational/equality comparison
/// (`it != v.end()`, `it == v.end()`, `<`, `<=`, `>`, `>=`, and
/// C++20's `<=>`). A class-type iterator (the STL's own, e.g.
/// __gnu_cxx::__normal_iterator) spells every one of these as a
/// CXXOperatorCallExpr — a CallExpr subclass — rather than as a
/// plain UnaryOperator/BinaryOperator, so a call carrying the
/// iterator as an argument is a recognized USE, not an escape,
/// whenever its own operator is one of these (see
/// isRecognizedIteratorUseCall below, which VisitCallExpr checks
/// directly rather than relying on visitation order).
bool isIteratorUseOperator(clang::OverloadedOperatorKind Op) {
  switch (Op) {
  case clang::OO_Star:
  case clang::OO_PlusPlus:
  case clang::OO_EqualEqual:
  case clang::OO_ExclaimEqual:
  case clang::OO_Less:
  case clang::OO_LessEqual:
  case clang::OO_Greater:
  case clang::OO_GreaterEqual:
  case clang::OO_Spaceship:
    return true;
  default:
    return false;
  }
}

/// One RecursiveASTVisitor collecting every DeclRefExpr naming
/// Iterator inside S that is a DEREFERENCE (`*it`), an increment
/// (`++it`/`it++`), or one side of a comparison (`it != v.end()`) —
/// the use shapes this unit checks against the iterator's tracked
/// state — and, separately, every CallExpr that takes Iterator as an
/// argument WITHOUT being one of those recognized use operators (the
/// escape this unit refuses rather than tracks through).
///
/// A class-type iterator (the STL's own) spells `*it`, `++it`/`it++`,
/// and every comparison as a CXXOperatorCallExpr — a CallExpr
/// subclass, RecursiveASTVisitor dispatches BOTH VisitCXXOperatorCallExpr
/// and the more general VisitCallExpr for the same node, in that
/// order (WalkUpFromCXXOperatorCallExpr calls WalkUpFromCallExpr,
/// which reaches VisitCallExpr, BEFORE it calls
/// VisitCXXOperatorCallExpr — so VisitCallExpr runs FIRST). Rather
/// than depend on that ordering (a set VisitCXXOperatorCallExpr fills
/// in has nothing in it yet when VisitCallExpr's own node is the SAME
/// operator call), VisitCallExpr classifies the node directly:
/// isRecognizedIteratorUseCall dyn_casts the CallExpr it was handed
/// down to CXXOperatorCallExpr and checks isIteratorUseOperator
/// itself, so the classification does not depend on which Visit*
/// method runs first.
bool isRecognizedIteratorUseCall(const clang::CallExpr *Call) {
  const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
  return OpCall && isIteratorUseOperator(OpCall->getOperator());
}

class IteratorUseCollector
    : public clang::RecursiveASTVisitor<IteratorUseCollector> {
public:
  explicit IteratorUseCollector(const clang::VarDecl *Iterator)
      : Iterator(Iterator) {}

  bool VisitUnaryOperator(clang::UnaryOperator *Op) {
    if (Op->getOpcode() == clang::UO_Deref ||
        Op->getOpcode() == clang::UO_PreInc ||
        Op->getOpcode() == clang::UO_PostInc) {
      if (const clang::DeclRefExpr *Ref = refToVar(Op->getSubExpr(), Iterator))
        Uses.push_back(Ref);
    }
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *Op) {
    if (!Op->isComparisonOp())
      return true;
    if (const clang::DeclRefExpr *Ref = refToVar(Op->getLHS(), Iterator))
      Uses.push_back(Ref);
    else if (const clang::DeclRefExpr *Ref2 = refToVar(Op->getRHS(), Iterator))
      Uses.push_back(Ref2);
    return true;
  }

  /// A class-type iterator's own `*it`, `++it`/`it++`, and
  /// `it != .../it == ...` etc. all lower to a CXXOperatorCallExpr
  /// whose operator is one of isIteratorUseOperator's set and whose
  /// argument list carries Iterator (arg 0 is the receiver for a
  /// member operator, per Clang's own CXXOperatorCallExpr convention).
  /// Recognized here as a Use; VisitCallExpr below independently
  /// recognizes the SAME node via isRecognizedIteratorUseCall and skips
  /// its own escape check for it, so this is never also reported as an
  /// escape.
  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Op) {
    if (!isIteratorUseOperator(Op->getOperator()))
      return true;
    for (const clang::Expr *Arg : Op->arguments())
      if (const clang::DeclRefExpr *Ref = refToVar(Arg, Iterator))
        Uses.push_back(Ref);
    return true;
  }

  bool VisitCallExpr(clang::CallExpr *Call) {
    if (isRecognizedIteratorUseCall(Call))
      return true;
    for (const clang::Expr *Arg : Call->arguments())
      if (refToVar(Arg, Iterator))
        CallArguments.push_back(Call);
    return true;
  }

  std::vector<const clang::DeclRefExpr *> Uses;
  std::vector<const clang::CallExpr *> CallArguments;

private:
  const clang::VarDecl *Iterator;
};

/// Reports every use IteratorUseCollector finds in S against the
/// iterator's CURRENT State: a call-argument escape is always named
/// (regardless of State); a deref/increment/comparison use is named as
/// a decided fire when State is Invalidated, or as the
/// reallocation-not-excluded undetermined row when State is
/// ReallocationNotExcluded, or not reported at all while State is
/// Live.
void reportUsesAgainstState(
    const clang::Stmt *S, const clang::VarDecl *Iterator, IteratorState State,
    llvm::StringRef SourceName, llvm::StringRef MutatorLabel,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  IteratorUseCollector Collector(Iterator);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(S));

  for (const clang::CallExpr *Call : Collector.CallArguments)
    Report(Call->getBeginLoc(),
           "undetermined: iterator-invalidation-through-call-argument-not-"
           "derived");

  if (State == IteratorState::Invalidated) {
    for (const clang::DeclRefExpr *Ref : Collector.Uses)
      Report(Ref->getLocation(),
             ("iterator-invalidated: the iterator into " + SourceName +
              " was invalidated by the " + MutatorLabel + " above")
                 .str());
  } else if (State == IteratorState::ReallocationNotExcluded) {
    for (const clang::DeclRefExpr *Ref : Collector.Uses) {
      // The DISPATCH seam for this reader's own answer about Ref,
      // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
      // use rather than per function, since without a span open
      // declineSpan writes onto no span at all — the Report below then
      // reported an undetermined whose trace carried no declined span,
      // a reported undetermined always naming a blocking construct
      // that this span is where it gets written down.
      SpanScope Span("iterator-invalidation", Ref);
      Report(Ref->getLocation(),
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Ref->getDecl()->getASTContext(),
                     "reallocation-not-excluded", Ref, Ref,
                     "no window — " + SourceName.str() +
                         "'s own mutation above does not exclude a "
                         "reallocation that would invalidate this "
                         "iterator")));
    }
  }
}

/// Reports every use IteratorUseCollector finds in S as the Deque/
/// String refusal named by Family — the shape a container this unit
/// cannot read AT ALL still needs one Report call per use so the
/// refusal is visible at the iterator's own use site (never at the
/// container's bare declaration — see this file's header comment on
/// "no diagnostic on declaration alone").
void reportRefusedContainerUses(
    const clang::Stmt *S, const clang::VarDecl *Iterator,
    ContainerFamily Family,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  IteratorUseCollector Collector(Iterator);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(S));
  std::string Message = "undetermined: iterator-invalidation-through-" +
                         refusedConstructName(Family).str() + "-not-derived";
  for (const clang::CallExpr *Call : Collector.CallArguments)
    Report(Call->getBeginLoc(),
           "undetermined: iterator-invalidation-through-call-argument-not-"
           "derived");
  for (const clang::DeclRefExpr *Ref : Collector.Uses)
    Report(Ref->getLocation(), Message);
}

/// Walks Body's top-level statement list for one (Iterator, Source,
/// Family) triple, threading IteratorState forward the same single-pass
/// way HeapDiscipline.cpp's walkPointer threads HeapState: a mutating
/// call on Source moves the state per mutatorEffect(M, Family), and
/// every subsequent deref/increment/comparison use is reported against
/// whichever state is current at that point. Statements up to and
/// including the iterator's own declaration are skipped — there is
/// nothing to check before the iterator exists. A Deque/String source
/// (familyIsRefused) never reads a mutator effect at all — every use is
/// reported through reportRefusedContainerUses instead, since this
/// unit has no rule for either family's own invalidation shape.
void walkIterator(const clang::CompoundStmt &Body, const IteratorDecl &Decl,
                   const std::function<void(clang::SourceLocation,
                                             llvm::StringRef)> &Report) {
  if (familyIsRefused(Decl.Family)) {
    bool PastDeclaration = false;
    for (const clang::Stmt *S : Body.body()) {
      if (!PastDeclaration) {
        const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
        if (DS)
          for (const clang::Decl *D : DS->decls())
            if (D == Decl.Iterator)
              PastDeclaration = true;
        continue;
      }
      reportRefusedContainerUses(S, Decl.Iterator, Decl.Family, Report);
    }
    return;
  }

  IteratorState State = IteratorState::Live;
  llvm::StringRef MutatorLabel;
  std::string SourceName = Decl.Source->getNameAsString();
  bool PastDeclaration = false;

  for (const clang::Stmt *S : Body.body()) {
    if (!PastDeclaration) {
      const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
      if (DS)
        for (const clang::Decl *D : DS->decls())
          if (D == Decl.Iterator)
            PastDeclaration = true;
      continue;
    }

    Mutator M;
    if (mutatorOf(S, Decl.Source, M)) {
      State = mutatorEffect(M, Decl.Family);
      MutatorLabel = mutatorName(M);
      continue;
    }

    if (State != IteratorState::Live)
      reportUsesAgainstState(S, Decl.Iterator, State, SourceName,
                              MutatorLabel, Report);
  }
}

/// True when Range names a local tracked container in Containers (after
/// peeling casts/parens and, for a range-for's own range-init, an
/// implicit-cast-to-reference wrapper) — returns the matching
/// TrackedContainer (VarDecl plus its own family) or nullopt.
std::optional<TrackedContainer>
containerNamedBy(const clang::Expr *Range,
                  const std::vector<TrackedContainer> &Containers) {
  const clang::Expr *E = Range->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var)
    return std::nullopt;
  for (const TrackedContainer &Container : Containers)
    if (Container.Var == Var)
      return Container;
  return std::nullopt;
}

/// True when Body contains a range-for over a local container whose
/// LOOP BODY also mutates that same container in a way its own family
/// reads as an unconditional invalidation of the range-for's own
/// implicit iterator (mutatorEffect(M, Family) == Invalidated) — the
/// unconditional-adjacent case the header names: a range-for's implicit
/// begin()/end() iterators are live for the whole loop, so such a
/// mutation inside the body invalidates the loop's own implicit
/// iterator before its next use, the same unconditional shape a manual
/// `it` used immediately after erase/clear/resize-shrink reads as a
/// decided fire. A NodeBased container's own insert (mutatorEffect
/// Live) is NOT reported here — it preserves the range-for's own live
/// iterator, per [associative.reqmts]/[list.modifiers]. A Deque/String
/// source (familyIsRefused) is skipped entirely: this unit's own
/// range-for-self-mutation reading has no rule for either family, and
/// the range-for's own implicit iterator is never surfaced as a named
/// local this unit could otherwise report a refusal against. Reports
/// once per recognized mutating call found in the loop body whose
/// effect is Invalidated.
void checkRangeForSelfMutation(
    const clang::CompoundStmt &Body,
    const std::vector<TrackedContainer> &Containers,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *RangeFor = clang::dyn_cast<clang::CXXForRangeStmt>(S);
    if (!RangeFor)
      continue;
    std::optional<TrackedContainer> Source =
        containerNamedBy(RangeFor->getRangeInit(), Containers);
    if (!Source || familyIsRefused(Source->Family))
      continue;
    const auto *LoopBody =
        clang::dyn_cast_or_null<clang::CompoundStmt>(RangeFor->getBody());
    if (!LoopBody)
      continue;

    for (const clang::Stmt *Inner : LoopBody->body()) {
      Mutator M;
      if (mutatorOf(Inner, Source->Var, M) &&
          mutatorEffect(M, Source->Family) == IteratorState::Invalidated)
        Report(Inner->getBeginLoc(),
               ("iterator-invalidated: the iterator into " +
                Source->Var->getNameAsString() + " was invalidated by the " +
                mutatorName(M) + " above")
                   .str());
    }
  }
}

} // namespace

void checkIteratorInvalidation(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  // Every local container this unit tracks — Vector/NodeBased/
  // Unordered (a rule this unit reads) and Deque/String (a named
  // refusal) alike. No Report call happens here at the declaration:
  // per this file's header comment, a container with no iterator ever
  // obtained from it contributes no diagnostic on its own — every
  // Report site below fires only at an iterator's own USE.
  std::vector<TrackedContainer> Containers;
  for (const clang::Stmt *S : Body->body()) {
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls()) {
      const auto *VD = clang::dyn_cast<clang::VarDecl>(D);
      if (!VD)
        continue;
      if (std::optional<ContainerFamily> Family = containerFamilyOf(VD))
        Containers.push_back({VD, *Family});
    }
  }

  for (const IteratorDecl &Decl : iteratorCandidates(*Body, Containers))
    walkIterator(*Body, Decl, Report);

  checkRangeForSelfMutation(*Body, Containers, Report);
}

} // namespace clang::tidy::refined
