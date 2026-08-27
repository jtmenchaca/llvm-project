#include "BinaryDataWindow.h"
#include "DeclNames.h"
#include "DerivationTrace.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "clang/AST/TypeBase.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// std::byte/std::uint8_t's own fixed element window, [0, 255] —
/// std::byte per [cstddef.syn] ("enum class byte : unsigned char {}",
/// support.tex line 63) and uint8_t per its own definition as an
/// 8-bit-wide unsigned integer type. This is read directly (not
/// through WindowNarrowing.h's signedIntegerWindow, which declines
/// every unsigned type by design) since both element types here are
/// unsigned by construction — there is no signed/unsigned choice to
/// make for a byte alphabet.
const SignedWindow ByteWindow{0, 255};

/// True when T names std::byte or (u)int8_t/uint8_t — the two element
/// types this unit's first pass recognizes. Read off the canonical
/// type's own spelling via getAsString() rather than a qualified-name
/// lookup, mirroring the pragmatic string-based recognition
/// StringIndexBounds.cpp already uses for std::string's own type
/// identity.
bool isByteAlphabetElement(clang::QualType T) {
  std::string Name = T.getCanonicalType().getUnqualifiedType().getAsString();
  return Name == "std::byte" || Name == "unsigned char" ||
         Name == "uint8_t" || Name.find("byte") != std::string::npos;
}

/// Reads a local `std::array<Element, N>` VarDecl's own N (the second
/// template argument, an integral non-type argument) when Element is a
/// byte-alphabet type recognized above. Declines (nullopt) for
/// std::span (a type alias template over an extent that may be
/// std::dynamic_extent, not always a compile-time constant the way
/// std::array's N is) and for every other container shape.
std::optional<int64_t> byteArrayExtent(const clang::VarDecl &Var) {
  const auto *Specialization =
      Var.getType()->getAs<clang::TemplateSpecializationType>();
  if (!Specialization)
    return std::nullopt;
  clang::TemplateDecl *Template =
      Specialization->getTemplateName().getAsTemplateDecl();
  if (!Template || Template->getName() != "array")
    return std::nullopt;
  if (Specialization->template_arguments().size() != 2)
    return std::nullopt;

  clang::QualType Element =
      Specialization->template_arguments()[0].getAsType();
  if (!isByteAlphabetElement(Element))
    return std::nullopt;

  const clang::TemplateArgument &ExtentArg =
      Specialization->template_arguments()[1];
  if (ExtentArg.getKind() != clang::TemplateArgument::Expression &&
      ExtentArg.getKind() != clang::TemplateArgument::Integral)
    return std::nullopt;
  if (ExtentArg.getKind() == clang::TemplateArgument::Integral)
    return ExtentArg.getAsIntegral().getSExtValue();
  return integerLiteralValue(ExtentArg.getAsExpr());
}

/// One RecursiveASTVisitor over a byte-array local's own construction,
/// `.size()` calls, and index subscripts — the same ActiveConditions
/// guard-tracking IndexCollector (GuardedIndex.cpp) already uses,
/// restricted to a byte-alphabet std::array.
class BinaryDataCollector
    : public clang::RecursiveASTVisitor<BinaryDataCollector> {
public:
  BinaryDataCollector(
      clang::ASTContext &Context,
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Context(Context), Report(Report) {}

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

  bool VisitVarDecl(clang::VarDecl *Var) {
    if (!Var->isLocalVarDecl())
      return true;
    std::optional<int64_t> Extent = byteArrayExtent(*Var);
    if (!Extent)
      return true;
    Extents[Var] = *Extent;

    if (!Var->hasInit())
      return true; // default-constructed: every element zero, no rows to check
    const auto *List =
        clang::dyn_cast<clang::InitListExpr>(Var->getInit()->IgnoreImplicit());
    if (!List)
      return true;

    // AST-VERIFIED (pnpm cpp:ast:dump, binary_data_construction_from_
    // literals): `std::array<std::byte, 3> bytes{...}`'s own InitListExpr
    // is TWO levels deep — the outer list ('std::array<std::byte, 3>',
    // ONE child) wraps std::array's own raw-array member (its exposition-
    // only `__elems_` field, typed 'std::byte[3]'), and THAT inner list
    // holds the three actual per-element InitListExprs this unit needs
    // to read. Reading the OUTER list's own getNumInits()/getInit()
    // therefore walked ONE "element" (the whole inner array-list, not a
    // single byte) and reported it as a non-literal — descending one
    // more InitListExpr layer when the outer list wraps exactly one
    // inner InitListExpr (the array-member shape) fixes this at its
    // root rather than only in the per-element peel below.
    if (List->getNumInits() == 1) {
      if (const auto *InnerArrayList = clang::dyn_cast<clang::InitListExpr>(
              List->getInit(0)->IgnoreParenImpCasts()))
        List = InnerArrayList;
    }

    for (unsigned Index = 0; Index < List->getNumInits(); ++Index) {
      const clang::Expr *Init = List->getInit(Index)->IgnoreParenImpCasts();
      // `std::byte{0x01}` is a functional-style cast-with-braces over
      // the scoped enum: CXXFunctionalCastExpr wrapping an InitListExpr
      // (the braces) wrapping the IntegerLiteral — TWO wrapper layers,
      // not one. A single if/else-if peel (the earlier revision of
      // this loop) landed on the INNER InitListExpr after stripping
      // only the outer cast, then called integerLiteralValue on that
      // InitListExpr itself rather than the literal beneath it, which
      // always failed. This loop peels every layer — CastExpr,
      // single-argument CXXConstructExpr, single-element InitListExpr —
      // to a FIXED POINT (the same "keep going until nothing more
      // strips" discipline Expr::IgnoreImplicit() itself uses), the
      // same "read through the wrapper to the literal underneath" step
      // AggregateMemberShape.cpp's own member reader does not need
      // (aggregate members are rarely wrapper-typed) but a byte-
      // alphabet element construction routinely is, doubly so.
      bool Peeled = true;
      while (Peeled) {
        Peeled = false;
        if (const auto *Cast = clang::dyn_cast<clang::CastExpr>(Init)) {
          Init = Cast->getSubExpr()->IgnoreParenImpCasts();
          Peeled = true;
        } else if (const auto *Construct =
                       clang::dyn_cast<clang::CXXConstructExpr>(Init)) {
          if (Construct->getNumArgs() == 1) {
            Init = Construct->getArg(0)->IgnoreParenImpCasts();
            Peeled = true;
          }
        } else if (const auto *InnerList =
                       clang::dyn_cast<clang::InitListExpr>(Init)) {
          if (InnerList->getNumInits() == 1) {
            Init = InnerList->getInit(0)->IgnoreParenImpCasts();
            Peeled = true;
          }
        }
      }
      std::optional<int64_t> Value = integerLiteralValue(Init);
      if (!Value) {
        Report(Init->getBeginLoc(),
               "undetermined: binary-data-element-value-not-derived (the "
               "brace-list element is not an integer literal)");
        continue;
      }
      recordRefinedWindow(Init->getSourceRange(), SignedWindow{*Value, *Value},
                          "std::byte");
    }
    return true;
  }

  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *Call) {
    const auto *Method = Call->getMethodDecl();
    if (!Method || simpleName(Method) != "size")
      return true;
    const auto *Ref = memberBaseRef(Call);
    if (!Ref)
      return true;
    auto It = Extents.find(clang::dyn_cast<clang::VarDecl>(Ref->getDecl()));
    if (It == Extents.end())
      return true;
    recordRefinedWindow(Call->getSourceRange(), SignedWindow{It->second, It->second},
                        "size_t");
    return true;
  }

  /// `bytes[i]` on a RAW C-array — clang::ArraySubscriptExpr, the
  /// built-in `[]` shape. std::array is a CLASS type, so this node kind
  /// never fires for a std::array subscript at all (see
  /// VisitCXXOperatorCallExpr below, the shape AST-verified to be the
  /// real one for this unit's own std::array<std::byte,N> construct) —
  /// kept for a hypothetical raw-array element this unit might meet on
  /// a different construction shape in the future.
  bool VisitArraySubscriptExpr(clang::ArraySubscriptExpr *Sub) {
    checkSubscript(Sub->getBase(), Sub->getIdx(), Sub->getSourceRange(),
                   Sub->getBeginLoc());
    return true;
  }

  /// `bytes[i]` on std::array — an OVERLOADED operator[](), a
  /// CXXOperatorCallExpr, never a plain clang::ArraySubscriptExpr
  /// (that node represents only a BUILT-IN subscript on a raw
  /// pointer/array; a class-typed receiver's `[]` always routes
  /// through operator overload resolution instead — the same
  /// "class-typed receiver never uses the built-in node" shape
  /// WeakPointerLock.cpp's own operator*/operator-> fix already
  /// states). AST-VERIFIED (pnpm cpp:ast:dump,
  /// binary_data_unguarded_index): `bytes[i]`'s own node is
  /// `CXXOperatorCallExpr ... '[]' ... DeclRefExpr 'bytes' ...
  /// DeclRefExpr 'i'` — this unit's collector had NO override for this
  /// node kind at all before this fix, so `bytes[i]` was never visited
  /// as a subscript site, regardless of whether `bytes` was correctly
  /// tracked in Extents. getArg(0) is the container receiver, getArg(1)
  /// the index — operator[]'s own two-argument call shape
  /// (OVERLOADED_OPERATOR_MULTI(Subscript, "[]", ...), OperatorKinds.def).
  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *Call) {
    if (Call->getOperator() != clang::OO_Subscript)
      return true;
    if (Call->getNumArgs() != 2)
      return true;
    checkSubscript(Call->getArg(0), Call->getArg(1), Call->getSourceRange(),
                   Call->getBeginLoc());
    return true;
  }

private:
  static const clang::DeclRefExpr *
  memberBaseRef(const clang::CXXMemberCallExpr *Call) {
    const clang::Expr *Base = Call->getImplicitObjectArgument();
    if (!Base)
      return nullptr;
    return clang::dyn_cast<clang::DeclRefExpr>(Base->IgnoreParenImpCasts());
  }

  /// The shared subscript-bounds read both VisitArraySubscriptExpr and
  /// VisitCXXOperatorCallExpr(OO_Subscript) call, over their own
  /// differently-shaped base/index expressions — Base names the
  /// container, Idx the index, Range/Loc the site to record/report at.
  void checkSubscript(const clang::Expr *Base, const clang::Expr *Idx,
                      clang::SourceRange Range, clang::SourceLocation Loc) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        Base->IgnoreParenImpCasts());
    if (!Ref)
      return;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    auto It = Var ? Extents.find(Var) : Extents.end();
    if (It == Extents.end())
      return;

    // Opened per subscript site, mirroring SignedOverflow.cpp's
    // checkSignedOverflows: without a span open, declineSpan writes onto
    // no span at all, so the Report calls below recorded an undetermined
    // whose trace carried no declined span — a reported undetermined
    // always has a blocking construct, and this span is where it is
    // written down.
    SpanScope Span("binary-data-window", Idx);

    const clang::ParmVarDecl *Index = signedParam(Idx);
    if (!Index) {
      // A literal index into a fixed extent is fully decidable, the
      // same "a compile-time-constant index against a compile-time-
      // constant length" shape StringIndexBounds.cpp's
      // literal_index_out_of_range row reads — reused here rather than
      // re-derived, since the reasoning is identical.
      if (std::optional<int64_t> LiteralIndex =
              integerLiteralValue(Idx->IgnoreParenImpCasts())) {
        if (*LiteralIndex >= 0 && *LiteralIndex < It->second) {
          recordRefinedWindow(Range, ByteWindow, "std::byte");
        } else {
          Report(Loc,
                 "undetermined: " +
                     projectedSentence(declineSpan(
                         Context, "out-of-bounds-array-index", Idx, Idx,
                         "a constant index that is outside the array's "
                         "constant extent")));
        }
      }
      return;
    }

    std::optional<SignedWindow> IndexWindow =
        signedIntegerWindow(Context, Index->getType());
    if (!IndexWindow)
      return;
    SignedWindow Narrowed = *IndexWindow;
    for (const clang::Expr *Cond : ActiveConditions)
      narrowWindowByCondition(Cond, Index, Narrowed);

    SignedWindow Valid{0, It->second - 1};
    if (Narrowed.Lo >= Valid.Lo && Narrowed.Hi <= Valid.Hi) {
      recordRefinedWindow(Range, ByteWindow, "std::byte");
    } else {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "out-of-bounds-array-index", Idx, Idx,
                     "the index's window is not a subset of the array's "
                     "valid range")));
    }
  }

  clang::ASTContext &Context;
  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
  std::vector<const clang::Expr *> ActiveConditions;
  llvm::DenseMap<const clang::VarDecl *, int64_t> Extents;
};

} // namespace

void checkBinaryDataWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  BinaryDataCollector Collector(Function->getASTContext(), Report);
  Collector.TraverseStmt(Function->getBody());
}

} // namespace clang::tidy::refined
