#include "GuardedIndex.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DerivationTrace.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Peels an ArraySubscriptExpr's base down to a DeclRefExpr naming a
/// local VarDecl of ConstantArrayType, or nullptr — the array-side
/// analogue of signedParam (WindowNarrowing.h), restricted to the
/// fixed-size-local-array shape d-ub-axis.cpp's unguarded_index row
/// states.
const clang::ConstantArrayType *localConstantArray(const clang::Expr *Base) {
  Base = Base->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Base);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl())
    return nullptr;
  return Var->getASTContext().getAsConstantArrayType(Var->getType());
}

/// The array's own valid indexable window, [0, size-1] — a
/// ConstantArrayType's size fits in int64 for every fixed-size local
/// array the fixture states, so this needs no width guard beyond the
/// zero-extend getZExtValue already does.
SignedWindow arrayIndexWindow(const clang::ConstantArrayType &ArrayType) {
  int64_t Size = static_cast<int64_t>(ArrayType.getZExtSize());
  return SignedWindow{0, Size - 1};
}

/// True when Narrowed fits entirely inside Valid — the out-of-bounds
/// axis's definedness premise, read as the same "is this window inside
/// that one" subset question GuardedDivide.cpp asks (there, as
/// disjointness against {0}; here, as containment inside [0, size-1]).
bool fitsInsideArrayWindow(const SignedWindow &Narrowed,
                           const SignedWindow &Valid) {
  return Narrowed.Lo >= Valid.Lo && Narrowed.Hi <= Valid.Hi;
}

/// One RecursiveASTVisitor collecting every ArraySubscriptExpr whose
/// base is a local fixed-size array and whose index names a
/// fixed-width signed integer ParmVarDecl, alongside the conditions of
/// every enclosing `if` whose THEN-branch contains the subscript —
/// the same ActiveConditions tracking DivisionCollector
/// (GuardedDivide.cpp) uses, so a guard like `if (index >= 0 && index
/// <= 3)` narrows the index's window before the containment check.
class IndexCollector : public clang::RecursiveASTVisitor<IndexCollector> {
public:
  struct Found {
    const clang::ArraySubscriptExpr *Subscript;
    const clang::ParmVarDecl *Index;
    SignedWindow IndexWindow;
    SignedWindow ArrayWindow;
    std::vector<const clang::Expr *> EnclosingConditions;
  };

  explicit IndexCollector(clang::ASTContext &Context) : Context(Context) {}

  /// Tracks the then-branch conditions on the way down, mirroring
  /// DivisionCollector::TraverseIfStmt exactly: the else-branch is
  /// walked without the condition, since the condition is FALSE there.
  bool TraverseIfStmt(clang::IfStmt *If) {
    if (If->getCond() && If->getThen()) {
      ActiveConditions.push_back(If->getCond());
      bool Continue = TraverseStmt(If->getThen());
      ActiveConditions.pop_back();
      if (!Continue)
        return false;
    }
    if (If->getElse())
      return TraverseStmt(If->getElse());
    return true;
  }

  bool VisitArraySubscriptExpr(clang::ArraySubscriptExpr *Sub) {
    const clang::ConstantArrayType *ArrayType =
        localConstantArray(Sub->getBase());
    if (!ArrayType)
      return true;

    const clang::ParmVarDecl *Index = signedParam(Sub->getIdx());
    if (!Index)
      return true;
    std::optional<SignedWindow> IndexWindow =
        signedIntegerWindow(Context, Index->getType());
    if (!IndexWindow)
      return true;

    Indices.push_back({Sub, Index, *IndexWindow, arrayIndexWindow(*ArrayType),
                        ActiveConditions});
    return true;
  }

  /// A FIXED-EXTENT aggregate built element-wise out of a container's
  /// subscripts — `std::array<int32_t, 2> p{xs[0], xs[1]}`. The
  /// declared binding states a length; the source states one too, and
  /// the two have to agree.
  ///
  /// [array.overview] (containers.tex line 6149) makes `size() == N` an
  /// invariant of `array<T, N>`, so the target's length is exactly N and
  /// each of the N initializers must name a position the SOURCE
  /// provably has. A source length window whose low end does not clear
  /// the highest index read admits a container too short — and
  /// [sequence.reqmts] gives `operator[](n)` no bounds check, so nothing
  /// but the length fact would establish it.
  ///
  /// Scoped to this shape deliberately. A bare `v[0]` read standing on
  /// its own states no length claim to check it against; only a
  /// fixed-extent target does, and that target is the claim
  /// A7.sink.assign and A7.sink.ret each state.
  bool VisitInitListExpr(clang::InitListExpr *List) {
    if (!List->isSemanticForm())
      return true;
    const clang::ConstantArrayType *Fixed =
        Context.getAsConstantArrayType(List->getType());
    const clang::CXXRecordDecl *Record =
        List->getType().getCanonicalType()->getAsCXXRecordDecl();
    const bool IsStdArray =
        Record && Record->getQualifiedNameAsString() == "std::array";
    if (!Fixed && !IsStdArray)
      return true;

    // std::array is an AGGREGATE holding one raw array member, so its
    // braced form nests: the outer list's single initializer is the inner
    // list that actually holds the elements ([dcl.init.aggr] initializes
    // the members in order, and the one member is the array). Descend it,
    // or every element read as the inner list rather than as a subscript
    // and the whole length claim went unchecked.
    const clang::InitListExpr *Elements = List;
    while (Elements->getNumInits() == 1 &&
           clang::isa<clang::InitListExpr>(
               Elements->getInit(0)->IgnoreParenImpCasts()))
      Elements = clang::cast<clang::InitListExpr>(
          Elements->getInit(0)->IgnoreParenImpCasts());

    // Every initializer that is a subscript of the SAME container, and
    // the highest position among them.
    const clang::ValueDecl *Source = nullptr;
    int64_t Highest = -1;
    const clang::Expr *Site = nullptr;
    for (unsigned I = 0; I < Elements->getNumInits(); ++I) {
      const clang::Expr *Element = Elements->getInit(I);
      declared_judgment::SequenceElementRead Read =
          declared_judgment::sequenceElementTarget(Element);
      if (!Read.Container)
        return true;
      if (Source && Read.Container != Source)
        return true;
      Source = Read.Container;
      if (Read.Index > Highest) {
        Highest = Read.Index;
        Site = Element;
      }
    }
    if (!Source || Highest < 0 || !Site)
      return true;

    std::vector<declared_judgment::GuardFact> Facts;
    for (const clang::Expr *Cond : ActiveConditions)
      Facts.push_back({Cond, /*Truth=*/true});
    std::optional<SignedWindow> Length =
        declared_judgment::sequenceLengthWindow(Context, Source, Facts);
    if (!Length)
      return true;

    ContainerIndices.push_back({Site, Source, Highest, *Length});
    return true;
  }

  /// One element-wise fixed-extent construction whose source length is
  /// asked to cover the highest position it reads.
  struct FoundContainer {
    const clang::Expr *Subscript;
    const clang::ValueDecl *Container;
    int64_t Index;
    SignedWindow Length;
  };

  std::vector<Found> Indices;
  std::vector<FoundContainer> ContainerIndices;

private:
  clang::ASTContext &Context;
  std::vector<const clang::Expr *> ActiveConditions;
};

} // namespace

void checkGuardedIndices(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  IndexCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const IndexCollector::Found &Found : Collector.Indices) {
    // The DISPATCH seam for this reader's own answer about Found,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // index rather than per function, since without a span open
    // declineSpan writes onto no span at all — the Report below then
    // reported an undetermined whose trace carried no declined span, a
    // reported undetermined always naming a blocking construct that
    // this span is where it gets written down.
    SpanScope Span("guarded-index", Found.Subscript);

    SignedWindow Narrowed = Found.IndexWindow;
    for (const clang::Expr *Cond : Found.EnclosingConditions)
      narrowWindowByCondition(Cond, Found.Index, Narrowed);

    if (fitsInsideArrayWindow(Narrowed, Found.ArrayWindow)) {
      // The narrowed index window is the determined fact: the subscript
      // is confirmed in-bounds, and Narrowed IS the index's own bounded
      // range at this site — the same interval fitsInsideArrayWindow
      // just confirmed sits inside [0, size-1].
      Span.answered(declared_judgment::windowSpelling(Narrowed));
      recordRefinedWindow(Found.Index->getSourceRange(), Narrowed,
                          Found.Index->getType().getAsString());
      continue;
    }

    clang::SourceLocation Loc = Found.Subscript->getBeginLoc();
    Report(Loc,
           "undetermined: " +
               projectedSentence(declineSpan(
                   Function->getASTContext(), "out-of-bounds-array-index",
                   Found.Subscript, Found.Subscript->getIdx(),
                   "the index's window is not a subset of the array's "
                   "valid range")));
  }

  for (const IndexCollector::FoundContainer &Found :
       Collector.ContainerIndices) {
    // Position K is READABLE exactly when every length the source can
    // have exceeds K — Length.Lo > K. A length window whose low end
    // does not clear K admits a container too short for this read.
    if (Found.Length.Lo > Found.Index)
      continue;
    const bool Unbounded =
        Found.Length.Hi == std::numeric_limits<int64_t>::max();
    Report(Found.Subscript->getBeginLoc(),
           "declared-refinement-containment-refuted: " +
               Found.Container->getNameAsString() +
               (Unbounded
                    ? std::string(" has unbounded length")
                    : " has length " +
                          declared_judgment::windowSpelling(Found.Length)) +
               "; the declared binding is a fixed array of length " +
               std::to_string(Found.Index + 1) +
               " — the flowing set admits values outside the declared set");
  }
}

} // namespace clang::tidy::refined
