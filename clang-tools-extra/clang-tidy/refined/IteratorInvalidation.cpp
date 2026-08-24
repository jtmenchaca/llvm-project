//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "IteratorInvalidation.h"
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

/// True for a local `std::vector<...>` VarDecl — this unit's own
/// container cut, "std::vector ONLY," per the header comment. Read off
/// the record's qualified name rather than a hardcoded template
/// pattern, mirroring how EnumeratorSet.cpp reads a declared EnumDecl
/// rather than re-deriving enum shape.
bool isLocalVectorDecl(const clang::VarDecl *Var) {
  if (!Var->isLocalVarDecl())
    return false;
  const clang::CXXRecordDecl *Record =
      Var->getType().getCanonicalType()->getAsCXXRecordDecl();
  if (!Record)
    return false;
  return Record->getQualifiedNameAsString() == "std::vector";
}

/// True for a local VarDecl of some OTHER standard sequence/associative
/// container (not std::vector) — the refusal row this unit names by
/// construct rather than silently ignoring.
bool isLocalOtherContainerDecl(const clang::VarDecl *Var) {
  if (!Var->isLocalVarDecl())
    return false;
  const clang::CXXRecordDecl *Record =
      Var->getType().getCanonicalType()->getAsCXXRecordDecl();
  if (!Record)
    return false;
  const std::string Name = Record->getQualifiedNameAsString();
  static const char *const Others[] = {
      "std::list",         "std::deque",           "std::map",
      "std::set",          "std::unordered_map",   "std::unordered_set",
      "std::forward_list"};
  for (const char *Other : Others)
    if (Name == Other)
      return true;
  return false;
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

/// True when this mutator's invalidation is UNCONDITIONAL —
/// erase/clear/resize-shrink, per [vector.modifiers]'s erase() row
/// ("Invalidates iterators and references at or after the point of the
/// erase"), [sequence.reqmts]'s general clear() row ("Invalidates all
/// references, pointers, and iterators referring to the elements of
/// a"), and resize()-shrink's own composition with erase() ("erases
/// the last size() - sz elements"). push_back/emplace_back/insert/
/// resize-grow are all reallocation-conditional per [vector.modifiers]'s
/// remarks paragraph ("Causes reallocation if the new size is greater
/// than the old capacity ... If no reallocation happens ... those at or
/// after the insertion point ... are invalidated") and are therefore
/// NOT read as unconditional here.
bool invalidatesUnconditionally(Mutator M) {
  switch (M) {
  case Mutator::Erase:
  case Mutator::Clear:
  case Mutator::ResizeShrink:
    return true;
  case Mutator::PushBack:
  case Mutator::EmplaceBack:
  case Mutator::Insert:
  case Mutator::ResizeGrow:
    return false;
  }
  return false;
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

/// One iterator local's own live/invalidated state, threaded across
/// Body's top-level statement list the same single-pass way
/// HeapDiscipline.cpp's walkPointer threads HeapState.
enum class IteratorState { Live, Invalidated, ReallocationNotExcluded };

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

/// One (iterator VarDecl, source vector VarDecl) pair from a
/// declaration `auto it = v.begin();` (or `.end()`) directly in Body's
/// top-level statement list.
struct IteratorDecl {
  const clang::VarDecl *Iterator;
  const clang::VarDecl *Source;
};

std::vector<IteratorDecl>
iteratorCandidates(const clang::CompoundStmt &Body,
                    const std::vector<const clang::VarDecl *> &Vectors) {
  std::vector<IteratorDecl> Found;
  for (const clang::Stmt *S : Body.body()) {
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls()) {
      const auto *VD = clang::dyn_cast<clang::VarDecl>(D);
      if (!VD || !VD->hasInit())
        continue;
      for (const clang::VarDecl *Vec : Vectors) {
        if (isBeginOrEndCallOn(VD->getInit(), Vec)) {
          Found.push_back({VD, Vec});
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
    for (const clang::DeclRefExpr *Ref : Collector.Uses)
      Report(Ref->getLocation(), "undetermined: reallocation-not-excluded");
  }
}

/// Walks Body's top-level statement list for one (Iterator, Source)
/// pair, threading IteratorState forward the same single-pass way
/// HeapDiscipline.cpp's walkPointer threads HeapState: a mutating call
/// on Source moves the state to Invalidated (unconditional mutators) or
/// ReallocationNotExcluded (reallocation-conditional mutators), and
/// every subsequent deref/increment/comparison use is reported against
/// whichever state is current at that point. Statements up to and
/// including the iterator's own declaration are skipped — there is
/// nothing to check before the iterator exists.
void walkIterator(const clang::CompoundStmt &Body, const IteratorDecl &Decl,
                   const std::function<void(clang::SourceLocation,
                                             llvm::StringRef)> &Report) {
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
      State = invalidatesUnconditionally(M)
                  ? IteratorState::Invalidated
                  : IteratorState::ReallocationNotExcluded;
      MutatorLabel = mutatorName(M);
      continue;
    }

    if (State != IteratorState::Live)
      reportUsesAgainstState(S, Decl.Iterator, State, SourceName,
                              MutatorLabel, Report);
  }
}

/// True when Range names a local vector in Vectors (after peeling
/// casts/parens and, for a range-for's own range-init, an
/// implicit-cast-to-reference wrapper) — returns the matching VarDecl
/// or nullptr.
const clang::VarDecl *
vectorNamedBy(const clang::Expr *Range,
              const std::vector<const clang::VarDecl *> &Vectors) {
  const clang::Expr *E = Range->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var)
    return nullptr;
  for (const clang::VarDecl *Vec : Vectors)
    if (Vec == Var)
      return Vec;
  return nullptr;
}

/// True when Body contains a range-for over a local vector whose LOOP
/// BODY also mutates that same vector — the unconditional-adjacent
/// case the header names: a range-for's implicit begin()/end()
/// iterators are live for the whole loop, so a mutation of the same
/// vector inside the body invalidates the loop's own implicit iterator
/// before its next use, the same unconditional shape a manual `it`
/// used immediately after erase/clear/resize-shrink reads as a decided
/// fire. Reports once per recognized mutating call found in the loop
/// body.
void checkRangeForSelfMutation(
    const clang::CompoundStmt &Body,
    const std::vector<const clang::VarDecl *> &Vectors,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *RangeFor = clang::dyn_cast<clang::CXXForRangeStmt>(S);
    if (!RangeFor)
      continue;
    const clang::VarDecl *Source =
        vectorNamedBy(RangeFor->getRangeInit(), Vectors);
    if (!Source)
      continue;
    const auto *LoopBody =
        clang::dyn_cast_or_null<clang::CompoundStmt>(RangeFor->getBody());
    if (!LoopBody)
      continue;

    for (const clang::Stmt *Inner : LoopBody->body()) {
      Mutator M;
      if (mutatorOf(Inner, Source, M))
        Report(Inner->getBeginLoc(),
               ("iterator-invalidated: the iterator into " +
                Source->getNameAsString() + " was invalidated by the " +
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

  std::vector<const clang::VarDecl *> Vectors;
  for (const clang::Stmt *S : Body->body()) {
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls()) {
      const auto *VD = clang::dyn_cast<clang::VarDecl>(D);
      if (!VD)
        continue;
      if (isLocalVectorDecl(VD))
        Vectors.push_back(VD);
      else if (isLocalOtherContainerDecl(VD))
        Report(VD->getBeginLoc(),
               "undetermined: iterator-invalidation-through-non-vector-"
               "container-not-derived");
    }
  }

  for (const IteratorDecl &Decl : iteratorCandidates(*Body, Vectors))
    walkIterator(*Body, Decl, Report);

  checkRangeForSelfMutation(*Body, Vectors, Report);
}

} // namespace clang::tidy::refined
