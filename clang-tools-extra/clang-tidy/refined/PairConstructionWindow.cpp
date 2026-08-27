#include "PairConstructionWindow.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True for a CXXRecordDecl whose qualified canonical name is
/// std::pair — read by name, mirroring NullDereference.cpp's
/// isSmartPointerRecord/OptionalNarrowing.cpp's isOptionalRecord
/// exactly.
bool isPairRecord(const clang::CXXRecordDecl *Record) {
  return Record && Record->getQualifiedNameAsString() == "std::pair";
}

/// The K, V template arguments of a std::map/std::multimap/
/// std::unordered_map/std::unordered_multimap specialization, or
/// nullopt for any other type — the source of a range-for's own
/// implicit element type ([associative.reqmts]'s/[unord.req]'s own
/// `value_type` = `std::pair<const K, V>`, the shape [dcl.struct.bind]
/// decomposes a `for (const auto& [k, v] : m)` loop variable into via
/// std::pair's own std::get overload, [dcl.struct.bind]'s tuple-like
/// path). T is stripped to its own non-reference, canonical CXXRecordDecl
/// first (getNonReferenceType — the same reference-peel PairMemberCollector's
/// own DecompositionDecl reading already takes for `auto& [a,b] = p;` —
/// then getAsCXXRecordDecl, mirroring isPairRecord's own by-canonical-
/// record recognition rather than the sugar-only TemplateSpecializationType
/// route, since a range-for's own range-init type reaches this function
/// through a parameter's declared (possibly reference, possibly
/// already-canonical) type, not a field's freshly-written sugar). Read
/// by template name off the ClassTemplateSpecializationDecl's own
/// template argument list — the two arguments ARE K and V directly, no
/// further const-qualification stripping needed (the caller reads K/V's
/// own window through signedIntegerWindow, which already declines a
/// const-qualified integer's window question by canonicalizing first,
/// the same way it does for any other const-qualified operand).
std::optional<std::pair<clang::QualType, clang::QualType>>
mapKeyValueTypes(clang::QualType T) {
  const clang::CXXRecordDecl *Record =
      T.getNonReferenceType().getCanonicalType()->getAsCXXRecordDecl();
  const auto *Specialization =
      clang::dyn_cast_or_null<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization)
    return std::nullopt;
  std::string QualifiedName = Specialization->getQualifiedNameAsString();
  static const char *const MapNames[] = {
      "std::map", "std::multimap", "std::unordered_map",
      "std::unordered_multimap"};
  bool IsMap = false;
  for (const char *Name : MapNames)
    if (QualifiedName == Name)
      IsMap = true;
  if (!IsMap)
    return std::nullopt;
  const clang::TemplateArgumentList &Args = Specialization->getTemplateArgs();
  if (Args.size() < 2)
    return std::nullopt;
  clang::QualType Key = Args[0].getAsType();
  clang::QualType Value = Args[1].getAsType();
  if (Key.isNull() || Value.isNull())
    return std::nullopt;
  return std::make_pair(Key, Value);
}

/// Peels E down through every wrapper node that carries no judgment of
/// its own — parens, implicit casts, ExprWithCleanups (a full-
/// expression's own destructor-cleanup wrapper, near-universal around
/// a class-typed construction), MaterializeTemporaryExpr (a prvalue
/// materialized for reference/structured-binding use), AND a
/// CXXConstructExpr whose own constructor is a COPY or MOVE
/// constructor with exactly one argument (a pure "materialize a copy"
/// node — OptionalNarrowing.cpp's own fullyPeeled carries the identical
/// rule, restated here since this file has no dependency on that one).
/// `pnpm cpp:ast:dump` on structured_binding_first_name (p-surface-g.cpp)
/// proved this exact shape is load-bearing, not merely defensive: a
/// structured binding's own DecompositionDecl initializer is NOT a bare
/// DeclRefExpr to `p` — it is `std::pair`'s own COPY CONSTRUCTOR
/// (`CXXConstructExpr 'void (const pair<int, int> &) noexcept'`)
/// wrapping an ImplicitCastExpr(NoOp) around the DeclRefExpr to `p`;
/// without peeling through that copy-constructor node, the 2-argument-
/// constructor check below never even reaches the DeclRefExpr-
/// indirection branch. `std::pair<int32_t,int32_t> p(40, 41);`'s own
/// two element arguments are each further wrapped in a
/// MaterializeTemporaryExpr (already handled above) around the
/// IntegerLiteral. Loops since these wrappers can nest arbitrarily
/// deep.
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
      // read two ways (OptionalNarrowing.cpp's own fullyPeeled carries
      // the identical dual check, restated here since this file has no
      // dependency on that one): (a) the general [class.copy] rule
      // (Ctor->isCopyOrMoveConstructor()), or (b) the constructed
      // TYPE's own canonical record matches the single argument's own
      // canonical record type exactly — a copy/move/converting-from-
      // same-type construction has no independent judgment of its own
      // regardless of which constructor overload Sema picked.
      // std::pair's own `void (const pair<int,int>&) noexcept` copy
      // constructor (proved via `pnpm cpp:ast:dump` on
      // structured_binding_first_name, p-surface-g.cpp) is exactly
      // this shape either way.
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

/// The two literal arguments a recognized `std::pair<T1, T2> p(x, y);`
/// (or `p{x, y};`) declaration's own CXXConstructExpr carries, or
/// std::nullopt when Var's initializer is not that shape (a call
/// result, std::make_pair, a non-literal argument, more or fewer than
/// two arguments). Indirection through a bare DeclRefExpr is followed
/// (recursively, guarded against direct self-reference): when Var's
/// own initializer is a DeclRefExpr naming ANOTHER local VarDecl (the
/// shape a structured binding's own exposition-only variable `e`
/// takes, [dcl.struct.bind]: "auto [a, b] = p;" — `e`'s own initializer
/// is `p` itself, not a fresh CXXConstructExpr), this function reads
/// THAT variable's own construction instead — the same "read the value
/// a set rides on" indirection WindowNarrowing.h's own
/// assignedValueWindow takes for a `Var = OtherParam;` assignment.
std::optional<std::pair<int64_t, int64_t>>
pairLiteralArgsOf(const clang::VarDecl &Var) {
  const clang::Expr *Init = Var.getAnyInitializer();
  if (!Init)
    return std::nullopt;
  Init = fullyPeeled(Init);

  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Init)) {
    if (const auto *Other = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Other != &Var && Other->isLocalVarDecl())
        return pairLiteralArgsOf(*Other);
    }
    return std::nullopt;
  }

  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
  if (!Construct || Construct->getNumArgs() != 2)
    return std::nullopt;
  std::optional<int64_t> First =
      integerLiteralValue(fullyPeeled(Construct->getArg(0)));
  std::optional<int64_t> Second =
      integerLiteralValue(fullyPeeled(Construct->getArg(1)));
  if (!First || !Second)
    return std::nullopt;
  return std::make_pair(*First, *Second);
}

struct MemberRead {
  const clang::MemberExpr *Member;
  const clang::VarDecl *PairVar;
  bool IsFirst;
};

class PairMemberCollector : public clang::RecursiveASTVisitor<PairMemberCollector> {
public:
  bool VisitMemberExpr(clang::MemberExpr *Member) {
    const auto *Field = clang::dyn_cast<clang::FieldDecl>(Member->getMemberDecl());
    if (!Field)
      return true;
    llvm::StringRef Name = Field->getName();
    bool IsFirst = Name == "first";
    bool IsSecond = Name == "second";
    if (!IsFirst && !IsSecond)
      return true;
    if (!isPairRecord(clang::dyn_cast<clang::CXXRecordDecl>(Field->getParent())))
      return true;

    const clang::Expr *Base = fullyPeeled(Member->getBase());
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Base);
    const auto *Var = Ref ? clang::dyn_cast<clang::VarDecl>(Ref->getDecl()) : nullptr;
    if (!Var || !Var->isLocalVarDecl())
      return true;

    Reads.push_back({Member, Var, IsFirst});
    return true;
  }

  std::vector<MemberRead> Reads;
};

/// True for a local (non-static, block-scope) DecompositionDecl —
/// mirrors PairMemberCollector's own Var->isLocalVarDecl() check,
/// restricting this unit to the same single-function, no-aliasing
/// scope every other unit in this directory takes.
bool isLocalDecomposition(const clang::DecompositionDecl &Decl) {
  return Decl.isLocalVarDecl();
}

struct BindingRead {
  const clang::BindingDecl *Binding;
  const clang::VarDecl *PairVar;
  unsigned Index;
};

class DecompositionCollector
    : public clang::RecursiveASTVisitor<DecompositionCollector> {
public:
  bool VisitDecompositionDecl(clang::DecompositionDecl *Decl) {
    if (!isLocalDecomposition(*Decl))
      return true;
    // getNonReferenceType() strips a `auto& [a, b] = p;` reference down
    // to the pair's own record type — a plain `auto [a, b] = p;`
    // (already non-reference per [dcl.struct.bind]'s own note, "E is
    // never a reference type") passes through unchanged either way.
    if (!isPairRecord(
            Decl->getType().getNonReferenceType()->getAsCXXRecordDecl()))
      return true;
    llvm::ArrayRef<clang::BindingDecl *> Bindings = Decl->bindings();
    if (Bindings.size() != 2)
      return true; // A std::pair always decomposes to exactly two — a
                    // mismatched count here means this VarDecl is not
                    // truly std::pair-shaped despite the name check
                    // (should not occur; skipped defensively).
    for (unsigned I = 0; I < Bindings.size(); ++I)
      Reads.push_back({Bindings[I], Decl, I});
    return true;
  }

  std::vector<BindingRead> Reads;
};

/// One binding from a range-for's own structured-binding loop variable
/// over a recognized std::map/std::multimap/std::unordered_map/
/// std::unordered_multimap — `for (const auto& [k, v] : m)`. Index 0 is
/// the key position, index 1 the value position. ElementType is the
/// binding's own declared type (K or V, whichever Index names) — read
/// directly off the map's own template arguments (mapKeyValueTypes),
/// never a literal VALUE (a range-for's element comes from iteration,
/// not a construction this unit could read a value through) — the same
/// "plain type seeds as its own declared window" doctrine an unguarded
/// parameter's full window already states, restated here for a map's
/// own element sort per position. A binding whose ElementType is not a
/// fixed-width signed integer (a std::string key, most commonly) is
/// left UNCOLLECTED here — recorded neither as a window nor as a
/// report — the same silent skip every non-integer-typed operand takes
/// throughout this checker (a bare std::string parameter is never
/// "undetermined" for lacking an integer window; it simply carries no
/// such claim). See checkStructuredBindings' own map-range-for loop for
/// the skip.
struct MapRangeForBindingRead {
  const clang::BindingDecl *Binding;
  clang::QualType ElementType;
};

/// Collects every binding of a range-for's own `for (const auto& [k, v]
/// : m)` loop variable, when `m`'s own type ([stmt.ranged]'s
/// range-init, peeled of casts/parens/references down to its
/// canonical record) is a recognized map specialization
/// (mapKeyValueTypes). getLoopVarStmt()'s single decl is the loop
/// variable's own DecompositionDecl for a structured-binding range-for
/// ([dcl.struct.bind]'s own tuple-like path through std::pair's
/// std::get, restated in this header's file comment) — read directly
/// here rather than through VisitDecompositionDecl's own generic walk,
/// since a range-for's own loop variable has no CXXConstructExpr
/// initializer DecompositionCollector's sibling path could ever match
/// (its "initializer" is the loop's own synthesized *__begin
/// dereference, not a construction this unit reads a value through).
class MapRangeForBindingCollector
    : public clang::RecursiveASTVisitor<MapRangeForBindingCollector> {
public:
  bool VisitCXXForRangeStmt(clang::CXXForRangeStmt *RangeFor) {
    const clang::Expr *RangeInit = RangeFor->getRangeInit();
    if (!RangeInit)
      return true;
    std::optional<std::pair<clang::QualType, clang::QualType>> KeyValue =
        mapKeyValueTypes(RangeInit->getType());
    if (!KeyValue)
      return true;

    const clang::DeclStmt *LoopVarStmt = RangeFor->getLoopVarStmt();
    if (!LoopVarStmt || !LoopVarStmt->isSingleDecl())
      return true;
    const auto *Decomp =
        clang::dyn_cast<clang::DecompositionDecl>(LoopVarStmt->getSingleDecl());
    if (!Decomp)
      return true;
    llvm::ArrayRef<clang::BindingDecl *> Bindings = Decomp->bindings();
    if (Bindings.size() != 2)
      return true; // A std::map's own value_type is always std::pair<const
                    // K, V> — a mismatched binding count here means this
                    // loop variable is not truly the two-name shape this
                    // unit reads (should not occur; skipped defensively).

    Reads.push_back({Bindings[0], KeyValue->first});
    Reads.push_back({Bindings[1], KeyValue->second});
    return true;
  }

  std::vector<MapRangeForBindingRead> Reads;
};

} // namespace

void checkPairConstructionWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  clang::ASTContext &Context = Function->getASTContext();

  PairMemberCollector Collector;
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));

  for (const MemberRead &Read : Collector.Reads) {
    // The DISPATCH seam for this reader's own answer about Read,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // member read rather than per function, since without a span open
    // declineSpan writes onto no span at all — the Reports below then
    // reported an undetermined whose trace carried no declined span, a
    // reported undetermined always naming a blocking construct that
    // this span is where it gets written down.
    SpanScope Span("pair-construction", Read.Member);
    clang::SourceLocation Loc = Read.Member->getBeginLoc();

    std::optional<std::pair<int64_t, int64_t>> Args =
        pairLiteralArgsOf(*Read.PairVar);
    if (!Args) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "pair-construction-not-derived", Read.Member,
                     Read.Member,
                     "the pair's own declaration is not a "
                     "two-literal-argument construction")));
      continue;
    }

    clang::QualType MemberType = Read.Member->getType();
    if (!signedIntegerWindow(Context, MemberType)) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "pair-element-not-integer-window", Read.Member,
                     Read.Member,
                     "this element's type is not a fixed-width signed "
                     "integer")));
      continue;
    }

    int64_t Value = Read.IsFirst ? Args->first : Args->second;
    Span.answered(declared_judgment::windowSpelling(
        SignedWindow{Value, Value}));
    recordRefinedWindow(Read.Member->getSourceRange(),
                        SignedWindow{Value, Value},
                        MemberType.getAsString());
  }
}

void checkStructuredBindings(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  clang::ASTContext &Context = Function->getASTContext();

  // The map-range-for path runs FIRST: `for (const auto& [k, v] : m)`'s
  // own loop-variable DecompositionDecl is ALSO a local DecompositionDecl
  // DecompositionCollector's own generic walk below would otherwise visit
  // and try pairLiteralArgsOf against (always failing — a range-for's
  // "initializer" is the loop's own synthesized *__begin dereference, not
  // a construction) — every BindingDecl this collector reads is recorded
  // here (its own declared-type window, per this file's own
  // MapRangeForBindingRead doc comment) and tracked in MapBindings so the
  // generic walk below skips it rather than double-reporting.
  MapRangeForBindingCollector MapCollector;
  MapCollector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));

  llvm::DenseMap<const clang::BindingDecl *, bool> MapBindings;
  for (const MapRangeForBindingRead &Read : MapCollector.Reads) {
    MapBindings[Read.Binding] = true;
    std::optional<SignedWindow> Window =
        signedIntegerWindow(Context, Read.ElementType);
    if (!Window) {
      // Not a fixed-width signed integer (a std::string key, a
      // user-defined value type, ...) is not a refusal — this
      // binding carries no integer-window claim to answer in the
      // first place, the same silent skip every non-integer-typed
      // operand takes elsewhere in this checker (signedParam/
      // signedIntegerWindow's own callers return std::nullopt and
      // move on with no Report, e.g. WindowNarrowing.cpp's operand
      // readers). Reporting here would flag every std::map<std::string,
      // V> range-for's own key binding as undetermined even when no
      // downstream site ever reads that key as an integer window
      // (A8.xfer.keys/entries/iterate: the claim is sequence length
      // and ordering, never the key's own value window).
      continue;
    }
    recordRefinedWindow(Read.Binding->getSourceRange(), *Window,
                        Read.ElementType.getAsString());
  }

  DecompositionCollector Collector;
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));

  for (const BindingRead &Read : Collector.Reads) {
    if (MapBindings.contains(Read.Binding))
      continue;

    // The anchor for this Read's own span/decline calls — the pair
    // variable's own initializer, the same expression pairLiteralArgsOf
    // reads. A DecompositionDecl always carries one ([dcl.struct.bind]);
    // this reads it once rather than re-deriving it at every call below.
    const clang::Expr *Anchor = Read.PairVar->getAnyInitializer();

    // The DISPATCH seam for this reader's own answer about Read,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // binding rather than per function, since without a span open
    // declineSpan writes onto no span at all — the Reports below then
    // reported an undetermined whose trace carried no declined span, a
    // reported undetermined always naming a blocking construct that
    // this span is where it gets written down.
    SpanScope Span("pair-construction", Anchor);
    clang::SourceLocation Loc = Read.Binding->getLocation();

    std::optional<std::pair<int64_t, int64_t>> Args =
        pairLiteralArgsOf(*Read.PairVar);
    if (!Args) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "pair-construction-not-derived", Anchor,
                     Anchor,
                     "the pair's own declaration is not a "
                     "two-literal-argument construction")));
      continue;
    }

    clang::QualType BindingType = Read.Binding->getType();
    if (!signedIntegerWindow(Context, BindingType)) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "pair-element-not-integer-window", Anchor,
                     Anchor,
                     "this element's type is not a fixed-width signed "
                     "integer")));
      continue;
    }

    int64_t Value = Read.Index == 0 ? Args->first : Args->second;
    Span.answered(declared_judgment::windowSpelling(
        SignedWindow{Value, Value}));
    recordRefinedWindow(Read.Binding->getSourceRange(),
                        SignedWindow{Value, Value},
                        BindingType.getAsString());
  }
}

} // namespace clang::tidy::refined
