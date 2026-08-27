#include "DeclaredJudgment/ArrayLength.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DeclaredRefinement.h"
#include "DerivationTrace.h"
#include "WindowNarrowing.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// The declared std::array length a TARGET type states, or std::nullopt
/// when the target is not a fixed-length array position.
///
/// [array.overview] (containers.tex line 6149) makes `size() == N` an
/// invariant of `array<T, N>`, so the length is stated by the type
/// itself. A raw C array's own extent states the same thing, which is
/// why fixedLengthOf reads both.
std::optional<int64_t> declaredArrayLength(clang::QualType Target) {
  clang::QualType Declared = Target.getNonReferenceType();
  if (const auto *Constant = clang::dyn_cast_or_null<clang::ConstantArrayType>(
          Declared.getCanonicalType()->getAsArrayTypeUnsafe()))
    return Constant->getSize().getSExtValue();
  const auto *Record = Declared->getAsCXXRecordDecl();
  if (!Record || Record->getQualifiedNameAsString() != "std::array")
    return std::nullopt;
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization || Specialization->getTemplateArgs().size() < 2)
    return std::nullopt;
  const clang::TemplateArgument &Extent = Specialization->getTemplateArgs()[1];
  if (Extent.getKind() != clang::TemplateArgument::Integral)
    return std::nullopt;
  return Extent.getAsIntegral().getSExtValue();
}

/// The ELEMENT type a std::array target holds — its first template
/// argument, read from the SUGARED spelling first so a declared
/// refinement alias (`std::array<Age, 2>`) survives to the validator
/// reader rather than being canonicalized down to the bare
/// `rfl::Validator<...>` spelling. The same two-step every other element
/// reader in this tree takes.
std::optional<clang::QualType> arrayElementType(clang::QualType Target) {
  clang::QualType Declared = Target.getNonReferenceType();
  if (const auto *Constant = clang::dyn_cast_or_null<clang::ConstantArrayType>(
          Declared.getCanonicalType()->getAsArrayTypeUnsafe()))
    return Constant->getElementType();
  if (const auto *Specialized =
          Declared->getAs<clang::TemplateSpecializationType>())
    if (!Specialized->template_arguments().empty() &&
        Specialized->template_arguments()[0].getKind() ==
            clang::TemplateArgument::Type)
      return Specialized->template_arguments()[0].getAsType();
  const auto *Specialization =
      clang::dyn_cast_or_null<clang::ClassTemplateSpecializationDecl>(
          Declared->getAsCXXRecordDecl());
  if (!Specialization || Specialization->getTemplateArgs().size() == 0)
    return std::nullopt;
  const clang::TemplateArgument &Element = Specialization->getTemplateArgs()[0];
  if (Element.getKind() != clang::TemplateArgument::Type)
    return std::nullopt;
  return Element.getAsType();
}

/// The braced list a construction flows, peeled through the wrappers an
/// aggregate initialization arrives under.
///
/// [array.overview] line 6154 makes an array an aggregate
/// list-initialized with up to N elements, so the braces ARE the
/// construction and their count is the arity. A `std::array<T, N> p{...}`
/// reaches here as an InitListExpr directly, or as the
/// CXXConstructExpr/ExprWithCleanups pair a copy-initialization spelling
/// wraps it in.
const clang::InitListExpr *bracedListOf(const clang::Expr *E) {
  const clang::Expr *Peeled = peelReadWrappers(E);
  if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Peeled)) {
    // An aggregate's SYNTACTIC form is the one the program wrote; the
    // semantic form clang builds may have filled trailing elements with
    // value-initializations the source never spelled, and counting those
    // as supplied arity would read a length the program did not state.
    // Absent a syntactic form the list IS what was written.
    if (const clang::InitListExpr *Written = List->getSyntacticForm())
      List = Written;
    // A std::array's braces nest once: the aggregate wraps its single
    // member, the raw array, so `std::array<int, 3> a{1, 2, 3}` arrives
    // as a one-element list whose sole element is the three-element one.
    // Counting the outer list would read every such construction as
    // arity 1. Unwrapped only when the outer list's own type is the
    // class and the inner's is the raw array — which is exactly the
    // wrapper, and never a genuine one-element list of arrays, whose
    // inner element type is the class again.
    if (List->getNumInits() == 1 && List->getType()->getAsCXXRecordDecl())
      if (const auto *Inner = clang::dyn_cast<clang::InitListExpr>(
              peelReadWrappers(List->getInit(0))))
        if (Inner->getType()->isConstantArrayType())
          return Inner;
    return List;
  }
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Peeled))
    if (Construct->getNumArgs() == 1)
      return bracedListOf(Construct->getArg(0));
  return nullptr;
}

/// The array a construction COPIES, or nullptr.
///
/// [array.cons] leaves copy construction to the implicitly-declared copy
/// constructor, which carries the source's own N — so a copied array's
/// length is exactly the source type's, readable without looking at any
/// element.
const clang::ValueDecl *copiedArrayOf(const clang::Expr *E) {
  const clang::Expr *Peeled = peelReadWrappers(E);
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Peeled))
    if (Construct->getNumArgs() == 1)
      Peeled = peelReadWrappers(Construct->getArg(0));
  const clang::ValueDecl *Named = namedValue(Peeled);
  if (!Named || !fixedLengthOf(Named))
    return nullptr;
  return Named;
}

/// The [Lo, Hi] window a declared refinement element type states, or
/// std::nullopt when the element type carries no numeric refinement.
std::optional<SignedWindow> elementRefinementWindow(clang::ASTContext &Context,
                                                    clang::QualType Element,
                                                    clang::SourceRange Range) {
  std::optional<DeclaredRefinement> Declared =
      readDeclaredValidator(Context, Element, Range);
  if (!Declared || Declared->UnderlyingType.isNull())
    return std::nullopt;
  return declaredNumericWindow(Context, Declared->UnderlyingType,
                               Declared->Constraints);
}

/// The declared refinement ALIAS an element type names, for the
/// per-slot sentence. Empty when the element type carries no refinement.
std::string elementAliasName(clang::ASTContext &Context,
                             clang::QualType Element,
                             clang::SourceRange Range) {
  std::optional<DeclaredRefinement> Declared =
      readDeclaredValidator(Context, Element, Range);
  return Declared ? Declared->AliasName : std::string();
}

class ArrayLengthVisitor
    : public clang::RecursiveASTVisitor<ArrayLengthVisitor> {
public:
  ArrayLengthVisitor(clang::ASTContext &Context, const ReportFn &Report)
      : Context(Context), Report(Report) {}

  bool TraverseFunctionDecl(clang::FunctionDecl *Function) {
    clang::QualType PreviousReturn = CurrentReturnType;
    const clang::CompoundStmt *PreviousBody = CurrentBody;
    CurrentReturnType = Function->getReturnType();
    CurrentBody =
        clang::dyn_cast_or_null<clang::CompoundStmt>(Function->getBody());
    bool Continue =
        clang::RecursiveASTVisitor<ArrayLengthVisitor>::TraverseFunctionDecl(
            Function);
    CurrentReturnType = PreviousReturn;
    CurrentBody = PreviousBody;
    return Continue;
  }

  bool TraverseCXXMethodDecl(clang::CXXMethodDecl *Method) {
    clang::QualType PreviousReturn = CurrentReturnType;
    const clang::CompoundStmt *PreviousBody = CurrentBody;
    CurrentReturnType = Method->getReturnType();
    CurrentBody =
        clang::dyn_cast_or_null<clang::CompoundStmt>(Method->getBody());
    bool Continue =
        clang::RecursiveASTVisitor<ArrayLengthVisitor>::TraverseCXXMethodDecl(
            Method);
    CurrentReturnType = PreviousReturn;
    CurrentBody = PreviousBody;
    return Continue;
  }

  /// An enclosing `if` states facts the length reader folds — `if
  /// (xs.size() >= 2)` puts the source's length at 2 or more, which
  /// covers the reads a two-element braced list makes. Tracked the same
  /// way the site collector tracks them, so a guarded construction is
  /// not refused against a length the guard already proved.
  bool TraverseIfStmt(clang::IfStmt *If) {
    // The condition itself is outside both arms, so it carries neither
    // fact — traversed on its own so a construction spelled inside it is
    // still judged.
    if (If->getCond() && !TraverseStmt(If->getCond()))
      return false;
    if (If->getCond() && If->getThen()) {
      EnclosingConditions.push_back({If->getCond(), /*Truth=*/true});
      bool Continue = TraverseStmt(If->getThen());
      EnclosingConditions.pop_back();
      if (!Continue)
        return false;
    }
    if (If->getElse()) {
      if (If->getCond()) {
        EnclosingConditions.push_back({If->getCond(), /*Truth=*/false});
        bool Continue = TraverseStmt(If->getElse());
        EnclosingConditions.pop_back();
        return Continue;
      }
      return TraverseStmt(If->getElse());
    }
    return true;
  }

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->hasInit())
      return true;
    judge(Var->getType(), Var->getNameAsString(),
          Var->getInit()->IgnoreParenImpCasts(), /*IsReturn=*/false);
    return true;
  }

  /// [stmt.return]/2 copy-initializes the returned object from the
  /// operand, so a function DECLARING a fixed-length array return states
  /// exactly the same length claim a declared binding does.
  bool VisitReturnStmt(clang::ReturnStmt *Return) {
    if (!Return->getRetValue() || CurrentReturnType.isNull())
      return true;
    judge(CurrentReturnType, CurrentReturnType.getAsString(),
          Return->getRetValue()->IgnoreParenImpCasts(), /*IsReturn=*/true);
    return true;
  }

private:
  /// The target position states N; this decides what the flowing
  /// construction states, and reports the comparison.
  void judge(clang::QualType Target, const std::string &TargetName,
             const clang::Expr *Value, bool IsReturn) {
    std::optional<int64_t> DeclaredN = declaredArrayLength(Target);
    if (!DeclaredN)
      return;
    if (!JudgedLocations.insert(Value->getBeginLoc().getRawEncoding()).second)
      return;

    SpanScope Span("declared-array-length-judgment", Value);
    clang::SourceLocation Loc = Value->getBeginLoc();

    // A COPIED array carries the source type's own N ([array.cons]), so
    // the two lengths compare exactly without reading a single element.
    if (const clang::ValueDecl *Copied = copiedArrayOf(Value)) {
      int64_t SourceN = *fixedLengthOf(Copied);
      if (SourceN != *DeclaredN) {
        Report(Loc, "declared-refinement-value-out-of-range: " +
                        flowingExprSpelling(Context, Value) + " has length " +
                        std::to_string(SourceN) + "; " + TargetName +
                        " admits length " + std::to_string(*DeclaredN) +
                        " (a decided defect, not an open question — both "
                        "lengths are part of their types)");
        return;
      }
      Span.answered("length {" + std::to_string(SourceN) + "}");
      return;
    }

    const clang::InitListExpr *List = bracedListOf(Value);
    if (!List) {
      Report(Loc, "undetermined: " +
                      declineSpan(Context, "array-construction-shape-not-read",
                                  Value, Value,
                                  TargetName +
                                      "'s flowing value is neither a braced "
                                      "element list nor a copied fixed-length "
                                      "array — the two shapes whose length "
                                      "[array.overview] and [array.cons] "
                                      "state"));
      return;
    }

    // [array.overview] line 6154: an array is an aggregate
    // list-initialized "with up to N elements". More than N is not a
    // construction of this type at all; fewer leaves the tail
    // value-initialized, which is a length the program did not supply.
    int64_t Arity = static_cast<int64_t>(List->getNumInits());
    if (Arity != *DeclaredN) {
      Report(Loc, "declared-refinement-value-out-of-range: " +
                      flowingExprSpelling(Context, Value) + " supplies " +
                      std::to_string(Arity) + " element" +
                      (Arity == 1 ? "" : "s") + "; " + TargetName +
                      " admits length " + std::to_string(*DeclaredN) +
                      " (a decided defect, not an open question — both the "
                      "arity and the declared length are compile-time "
                      "constants)");
      return;
    }

    // The arity matches N, so the LENGTH question moves to where the
    // elements come from. `std::array<int32_t, 2> p{xs[0], xs[1]}` reads
    // position 1 of xs, which is well-defined only when xs holds at
    // least 2 elements — and a container whose own length the program
    // never bounded states no such thing. The construction therefore
    // does not establish the declared length; it assumes it.
    if (const clang::ValueDecl *Source = unboundedElementSource(List)) {
      Report(Loc, "declared-refinement-containment-refuted: " +
                      Source->getNameAsString() +
                      " has unbounded length; the declared " +
                      (IsReturn ? std::string("return is a fixed array of "
                                              "length ") +
                                      std::to_string(*DeclaredN)
                                : std::string("binding ") + TargetName +
                                      " is a " +
                                      Target.getNonReferenceType()
                                          .getAsString()));
      return;
    }

    judgeElements(List, Target, TargetName);
    Span.answered("length {" + std::to_string(Arity) + "}");
  }

  /// The container every braced element reads, when EVERY element is a
  /// read off one container whose length no reader bounds. nullptr when
  /// the elements are not that shape, or when the source's own length is
  /// known to cover every index the list reads.
  const clang::ValueDecl *
  unboundedElementSource(const clang::InitListExpr *List) {
    const clang::ValueDecl *Source = nullptr;
    int64_t HighestIndex = -1;
    for (unsigned Index = 0; Index != List->getNumInits(); ++Index) {
      SequenceElementRead Read = sequenceElementTarget(List->getInit(Index));
      if (!Read.Container)
        return nullptr;
      if (Source && Read.Container != Source)
        return nullptr;
      Source = Read.Container;
      HighestIndex = std::max(HighestIndex, Read.Index);
    }
    if (!Source)
      return nullptr;
    // A FIXED-length source states its own N outright, so a read at any
    // index below it is covered and no length claim is owed.
    if (std::optional<int64_t> Fixed = fixedLengthOf(Source))
      return HighestIndex < *Fixed ? nullptr : Source;
    // Otherwise the source's length is whatever a reader can derive. An
    // unguarded vector answers size_type's own non-negative range, which
    // does not put HighestIndex inside it; a guard pinning the length
    // does.
    std::optional<SignedWindow> Length = sequenceLengthWindow(
        Context, Source, EnclosingConditions, CurrentBody,
        List->getBeginLoc());
    if (Length && Length->Lo > HighestIndex)
      return nullptr;
    return Source;
  }

  /// Each braced element against the element type's own refinement.
  /// [array.overview] line 6156 requires every supplied element be
  /// convertible to T, and where T is a declared refinement that
  /// conversion is exactly the membership question — so a literal
  /// outside T's window is refused at its own slot.
  void judgeElements(const clang::InitListExpr *List, clang::QualType Target,
                     const std::string &TargetName) {
    std::optional<clang::QualType> Element = arrayElementType(Target);
    if (!Element)
      return;
    std::optional<SignedWindow> Window =
        elementRefinementWindow(Context, *Element, List->getSourceRange());
    if (!Window)
      return;
    std::string Alias =
        elementAliasName(Context, *Element, List->getSourceRange());
    for (unsigned Index = 0; Index != List->getNumInits(); ++Index) {
      const clang::Expr *Slot = List->getInit(Index)->IgnoreParenImpCasts();
      std::optional<int64_t> Literal = integerLiteralValue(Slot);
      if (!Literal)
        continue;
      if (*Literal >= Window->Lo && *Literal <= Window->Hi)
        continue;
      Report(Slot->getBeginLoc(),
             "declared-refinement-value-out-of-range: " +
                 flowingExprSpelling(Context, Slot) + " is " +
                 std::to_string(*Literal) + "; " + Alias + " admits " +
                 windowSpelling(*Window) +
                 " (a decided defect, not an open question — both the value "
                 "and the declared window are compile-time constants)");
    }
  }

  clang::ASTContext &Context;
  const ReportFn &Report;
  clang::QualType CurrentReturnType;
  const clang::CompoundStmt *CurrentBody = nullptr;
  std::vector<GuardFact> EnclosingConditions;
  std::set<unsigned> JudgedLocations;
};

} // namespace

void checkArrayLengths(clang::ASTContext &Context,
                       const clang::TranslationUnitDecl *TU,
                       const ReportFn &Report) {
  ArrayLengthVisitor Visitor(Context, Report);
  Visitor.TraverseDecl(const_cast<clang::TranslationUnitDecl *>(TU));
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
