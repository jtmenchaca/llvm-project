#include "DeclaredJudgment/FlowFacts/MapRead.h"
#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclaredJudgment/FlowFacts/SingleAssignment.h"
#include "DeclaredRefinement.h"
#include "DeclNames.h"
#include "DerivationTrace.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Lex/Lexer.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <functional>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

const clang::CXXRecordDecl *recordOf(clang::QualType QT) {
  return QT.getCanonicalType().getNonReferenceType()->getAsCXXRecordDecl();
}

/// True when Name is one of the associative containers whose lookup this
/// reader serves. [map.access] states `at` for map; unordered_map
/// (containers.tex lines 13966-13995) and flat_map (lines 17816-17843)
/// state the same thing, so the same read serves all three. The
/// multi-key containers are named too: their `at` is not declared, but
/// their `size()` and `count()` are the same counts, and their
/// value_type is the same pair.
bool isMapContainerName(llvm::StringRef Name) {
  return Name == "std::map" || Name == "std::unordered_map" ||
         Name == "std::flat_map" || Name == "std::multimap" ||
         Name == "std::unordered_multimap";
}

/// True when Name is a UNIQUE-key container — one where
/// [associative.reqmts] admits at most one element per key, so
/// `count(k)` is 0 or 1.
bool isUniqueKeyMapName(llvm::StringRef Name) {
  return Name == "std::map" || Name == "std::unordered_map" ||
         Name == "std::flat_map" || Name == "std::set" ||
         Name == "std::unordered_set" || Name == "std::flat_set";
}

/// True when Name is one of the associative SET containers — the
/// containers whose `value_type` IS their key type
/// ([associative.reqmts]), so an element read carries the FIRST
/// template argument rather than the second.
bool isSetContainerName(llvm::StringRef Name) {
  return Name == "std::set" || Name == "std::unordered_set" ||
         Name == "std::flat_set" || Name == "std::multiset" ||
         Name == "std::unordered_multiset";
}

bool isSetContainerType(clang::QualType QT) {
  const clang::CXXRecordDecl *Record = recordOf(QT);
  return Record && isSetContainerName(Record->getQualifiedNameAsString());
}

bool isMapContainerType(clang::QualType QT) {
  const clang::CXXRecordDecl *Record = recordOf(QT);
  return Record && isMapContainerName(Record->getQualifiedNameAsString());
}

bool isUniqueKeyMapType(clang::QualType QT) {
  const clang::CXXRecordDecl *Record = recordOf(QT);
  return Record && isUniqueKeyMapName(Record->getQualifiedNameAsString());
}

/// The MAPPED type an associative container name holds — the
/// container's SECOND template argument (`std::map<Key, Mapped, ...>`).
/// Read from the SUGARED spelling first, so a `std::map<std::string,
/// Age>`'s own written argument keeps the `Age` alias
/// readDeclaredValidator recognizes; canonicalization strips that alias
/// down to the bare `rfl::Validator<...>` spelling. The same two-step
/// elementTypeOf (SequenceRead.cpp) takes for a sequence's first
/// argument.
std::optional<clang::QualType> mappedTypeOf(const clang::ValueDecl *Container) {
  if (!Container)
    return std::nullopt;
  clang::QualType Declared = Container->getType().getNonReferenceType();
  if (const auto *Specialized =
          Declared->getAs<clang::TemplateSpecializationType>())
    if (Specialized->template_arguments().size() > 1 &&
        Specialized->template_arguments()[1].getKind() ==
            clang::TemplateArgument::Type)
      return Specialized->template_arguments()[1].getAsType();
  const auto *Specialization =
      clang::dyn_cast_or_null<clang::ClassTemplateSpecializationDecl>(
          recordOf(Declared));
  if (!Specialization || Specialization->getTemplateArgs().size() < 2)
    return std::nullopt;
  const clang::TemplateArgument &Mapped = Specialization->getTemplateArgs()[1];
  if (Mapped.getKind() != clang::TemplateArgument::Type)
    return std::nullopt;
  return Mapped.getAsType();
}

/// The ELEMENT type an associative SET name holds — its FIRST template
/// argument, since [associative.reqmts] makes a set's value_type its own
/// key type. Read from the sugared spelling first for the same reason
/// mappedTypeOf is.
std::optional<clang::QualType> setElementTypeOf(const clang::ValueDecl *Container) {
  if (!Container)
    return std::nullopt;
  clang::QualType Declared = Container->getType().getNonReferenceType();
  if (const auto *Specialized =
          Declared->getAs<clang::TemplateSpecializationType>())
    if (Specialized->template_arguments().size() > 0 &&
        Specialized->template_arguments()[0].getKind() ==
            clang::TemplateArgument::Type)
      return Specialized->template_arguments()[0].getAsType();
  const auto *Specialization =
      clang::dyn_cast_or_null<clang::ClassTemplateSpecializationDecl>(
          recordOf(Declared));
  if (!Specialization || Specialization->getTemplateArgs().size() == 0)
    return std::nullopt;
  const clang::TemplateArgument &Element = Specialization->getTemplateArgs()[0];
  if (Element.getKind() != clang::TemplateArgument::Type)
    return std::nullopt;
  return Element.getAsType();
}

/// The window a type carries as a flowing value: its own integer range,
/// or — when it is a declared refinement (`Age`) — that refinement's
/// declared window. The same two-step SequenceRead.cpp's own
/// windowOfType takes, restated here rather than exported, since that
/// one is file-local to its own reader.
std::optional<SignedWindow> windowOfType(clang::ASTContext &Context,
                                         clang::QualType T,
                                         clang::SourceRange Range) {
  clang::QualType Bare = T.getNonReferenceType().getUnqualifiedType();
  if (std::optional<SignedWindow> Plain = signedIntegerWindow(Context, Bare))
    return Plain;
  if (std::optional<DeclaredRefinement> Declared =
          readDeclaredValidator(Context, Bare, Range))
    if (!Declared->UnderlyingType.isNull() &&
        Declared->UnderlyingType->isIntegerType())
      return declaredNumericWindow(Context, Declared->UnderlyingType,
                                   Declared->Constraints);
  clang::QualType Canonical =
      Bare.getCanonicalType().getNonReferenceType().getUnqualifiedType();
  if (Canonical == Bare)
    return std::nullopt;
  if (std::optional<SignedWindow> Plain =
          signedIntegerWindow(Context, Canonical))
    return Plain;
  if (std::optional<DeclaredRefinement> Declared =
          readDeclaredValidator(Context, Canonical, Range))
    if (!Declared->UnderlyingType.isNull() &&
        Declared->UnderlyingType->isIntegerType())
      return declaredNumericWindow(Context, Declared->UnderlyingType,
                                   Declared->Constraints);
  return std::nullopt;
}

/// The window a type carries as a DECLARED REFINEMENT only — `Age`'s
/// [0, 150], never a bare `int32_t`'s own numeric range. This is the
/// half that survives a write to the map: a `std::map<K, Age>`'s mapped
/// value is in Age's set whatever statement put it there, because the
/// mapped TYPE says so, while a `std::map<K, int32_t>`'s value written
/// by `m["a"] = 200` carries only what that assignment wrote.
std::optional<SignedWindow> refinementWindowOfType(clang::ASTContext &Context,
                                                   clang::QualType T,
                                                   clang::SourceRange Range) {
  clang::QualType Bare = T.getNonReferenceType().getUnqualifiedType();
  if (signedIntegerWindow(Context, Bare))
    return std::nullopt;
  if (std::optional<DeclaredRefinement> Declared =
          readDeclaredValidator(Context, Bare, Range))
    if (!Declared->UnderlyingType.isNull() &&
        Declared->UnderlyingType->isIntegerType())
      return declaredNumericWindow(Context, Declared->UnderlyingType,
                                   Declared->Constraints);
  return std::nullopt;
}

/// The literal spelling of a key expression, for deciding whether two
/// reads name the same mapped value. A string literal's own bytes, an
/// integer literal's value, or a FLOATING literal's numeric value. Empty
/// when the key is not a literal — two reads at a variable key cannot be
/// shown to name the same element, so no guard on one is folded into the
/// other.
///
/// The spelling is an EQUIVALENCE-CLASS name, not a transcription of the
/// token. [associative.reqmts.general] (containers.tex 2685-2698) makes
/// two keys one key exactly when "comp(k1, k2) == false && comp(k2, k1)
/// == false" — the container's own comparison object, `less<Key>` by
/// [map.overview]'s default. For a double that puts `-0.0` and `0.0` in
/// one class, since neither is less than the other, and A8.xfer.identity
/// exists to state it: `m[0.0] = 200; return Age{m[-0.0]};` reads the
/// value the earlier line stored. Reading the value as a double and
/// spelling it through the SAME comparison the container uses gives the
/// two tokens one name, because `-0.0 == 0.0` holds.
///
/// A non-finite key is left unspelled: [associative.reqmts.general]
/// requires Compare to induce a strict weak ordering on Key, and a NaN
/// makes every `less<double>` comparison false, so no clause states what
/// element such a key names.
std::string keyLiteralOf(const clang::Expr *Key) {
  if (!Key)
    return {};
  const clang::Expr *Peeled = peelReadWrappersAndCasts(Key);
  if (const auto *Str = clang::dyn_cast<clang::StringLiteral>(Peeled))
    return "s:" + Str->getString().str();
  if (std::optional<int64_t> Value = integerLiteralValue(Peeled))
    return "i:" + std::to_string(*Value);
  if (Peeled->getType()->isFloatingType()) {
    // The literal itself, and the unary sign a negative one is spelled
    // with — `-0.0` is a UnaryOperator over the `0.0` FloatingLiteral,
    // never a signed literal token of its own.
    const clang::Expr *Magnitude = Peeled;
    bool Negated = false;
    while (const auto *Sign = clang::dyn_cast<clang::UnaryOperator>(
               peelReadWrappersAndCasts(Magnitude))) {
      if (Sign->getOpcode() == clang::UO_Minus)
        Negated = !Negated;
      else if (Sign->getOpcode() != clang::UO_Plus)
        break;
      Magnitude = Sign->getSubExpr();
    }
    if (const auto *Float = clang::dyn_cast<clang::FloatingLiteral>(
            peelReadWrappersAndCasts(Magnitude))) {
      const llvm::APFloat &Value = Float->getValue();
      if (Value.isFinite()) {
        bool LosesInfo = false;
        llvm::APFloat AsDouble = Value;
        AsDouble.convert(llvm::APFloat::IEEEdouble(),
                         llvm::APFloat::rmNearestTiesToEven, &LosesInfo);
        double Number = AsDouble.convertToDouble();
        if (Negated)
          Number = -Number;
        // `+ 0.0` collapses a negative zero onto the positive one, which
        // is the class the comparison object already puts them both in,
        // and leaves every other finite value untouched.
        return "f:" + std::to_string(Number + 0.0);
      }
    }
  }
  // A `std::string` key spelled as a literal arrives wrapped in the
  // string's own converting constructor, so the literal sits one
  // construction down. Read through it: `m.at("a")` on a
  // std::map<std::string, T> is exactly that shape, and without this
  // step every string-keyed read looked like a variable key.
  if (const auto *Construct =
          clang::dyn_cast<clang::CXXConstructExpr>(Peeled))
    if (Construct->getNumArgs() >= 1)
      return keyLiteralOf(Construct->getArg(0));
  if (const auto *Temporary =
          clang::dyn_cast<clang::MaterializeTemporaryExpr>(Peeled))
    return keyLiteralOf(Temporary->getSubExpr());
  return {};
}

/// keyLiteralOf, extended one step through a LOCAL that names a literal
/// and never changes. `std::string k = "b"; m.at(k)` reads the same
/// element `m.at("b")` does: [dcl.init] makes the initializer the
/// object's value, and isSingleAssignmentLocal proves nothing in Body
/// writes to it afterwards, so the bytes at the read are the literal's
/// own. Two reads through such a name are the same element for the same
/// reason two spellings of the literal are.
///
/// A key this cannot pin stays empty, exactly as a genuine VARIABLE key
/// does — a parameter, or a local a statement reassigns. Those name an
/// element no clause identifies, and nothing here claims otherwise.
///
/// Reading only the written literal is what left A8.xfer.computed's
/// `m["b"] = 200; std::string k = "b"; return Age{m.at(k)};` deriving
/// nothing: the write stored a fully known value at a key the read
/// spells through a name pinned to that very literal.
std::string keyLiteralThroughLocal(const clang::Expr *Key,
                                   const clang::CompoundStmt *Body) {
  std::string Direct = keyLiteralOf(Key);
  if (!Direct.empty() || !Body)
    return Direct;
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(peelReadWrappersAndCasts(Key));
  if (!Ref)
    return {};
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || clang::isa<clang::ParmVarDecl>(Var) ||
      !Var->hasInit() || !isSingleAssignmentLocal(*Var, *Body))
    return {};
  return keyLiteralOf(Var->getInit());
}

/// The map an ITERATOR local was bound from — `auto it = m.find("a");`
/// or `auto it = m.try_emplace(k, def).first;`. The iterator stands for
/// one element of that map, so `it->second` is a mapped-value read of
/// it.
///
/// [associative.reqmts] gives `find(k)` an iterator to the element with
/// that key (or `end()`), and [map.access]'s own `try_emplace` returns a
/// pair whose `first` is an iterator to the element with that key. Both
/// name an element OF THE MAP, so both carry the mapped type.
///
/// nullptr when Var is not a local bound from one of those two shapes.
/// The KEY, when it is a literal, is written through KeyOut so the read
/// keeps its identity.
const clang::ValueDecl *mapOfIteratorLocal(const clang::VarDecl *Var,
                                           std::string *KeyOut) {
  if (!Var || !Var->hasInit())
    return nullptr;
  const clang::Expr *Init = peelReadWrappersAndCasts(Var->getInit());
  // `m.try_emplace(...).first` — a MemberExpr for `first` over the
  // returned pair. Peel it and carry on to the call underneath.
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Init)) {
    if (!Member->isArrow() && Member->getMemberDecl() &&
        simpleName(Member->getMemberDecl()) == "first")
      Init = peelReadWrappersAndCasts(Member->getBase());
  }
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Init);
  if (!Call)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method)
    return nullptr;
  llvm::StringRef Name = simpleName(Method);
  if (Name != "find" && Name != "try_emplace" && Name != "emplace" &&
      Name != "insert")
    return nullptr;
  const clang::Expr *Receiver = Call->getImplicitObjectArgument();
  if (!isMapContainerType(Receiver->getType()))
    return nullptr;
  if (KeyOut && Call->getNumArgs() >= 1)
    *KeyOut = keyLiteralOf(Call->getArg(0));
  return namedValue(Receiver);
}

/// The source text of E, for comparing two key expressions by the
/// spelling the program wrote.
std::string keyText(const clang::Expr *E, const clang::SourceManager &SM,
                    const clang::LangOptions &LangOpts) {
  if (!E)
    return {};
  bool Invalid = false;
  llvm::StringRef Text = clang::Lexer::getSourceText(
      clang::CharSourceRange::getTokenRange(E->getSourceRange()), SM, LangOpts,
      &Invalid);
  if (Invalid)
    return {};
  return Text.trim().str();
}

/// True when E is a PURE read — an expression whose value depends only
/// on the objects it names, with no call that can change anything.
///
/// A bare name, a member read off a pure base, a subscript at a pure
/// index, and the const accessor chain a key is commonly spelled through
/// (`pairs[0].first`, `entry.key()`) all qualify. A call to anything
/// else does not: it can write the very map the caller is about to read,
/// so two evaluations of it are not two evaluations of one key.
bool isPureKeyRead(const clang::Expr *E) {
  const clang::Expr *Peeled = peelReadWrappersAndCasts(E);
  if (!Peeled)
    return false;
  if (clang::isa<clang::DeclRefExpr>(Peeled) ||
      clang::isa<clang::IntegerLiteral>(Peeled) ||
      clang::isa<clang::StringLiteral>(Peeled) ||
      clang::isa<clang::CharacterLiteral>(Peeled) ||
      clang::isa<clang::CXXBoolLiteralExpr>(Peeled))
    return true;
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Peeled))
    return isPureKeyRead(Member->getBase());
  if (const auto *Subscript =
          clang::dyn_cast<clang::ArraySubscriptExpr>(Peeled))
    return isPureKeyRead(Subscript->getBase()) &&
           isPureKeyRead(Subscript->getIdx());
  // A container's own `[]` and the const readers a key chain runs
  // through — `pairs[0]`, `v.at(0)`, `s.front()`. Each is a member call
  // whose clause states a reference to a stored element and writes
  // nothing, which isConstSequenceReader is the existing table for.
  if (const auto *Operator =
          clang::dyn_cast<clang::CXXOperatorCallExpr>(Peeled)) {
    if (Operator->getOperator() != clang::OO_Subscript ||
        Operator->getNumArgs() != 2)
      return false;
    return isPureKeyRead(Operator->getArg(0)) &&
           isPureKeyRead(Operator->getArg(1));
  }
  if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    if (!Method || !isConstSequenceReader(simpleName(Method)))
      return false;
    for (unsigned Index = 0; Index != Call->getNumArgs(); ++Index)
      if (!isPureKeyRead(Call->getArg(Index)))
        return false;
    return isPureKeyRead(Call->getImplicitObjectArgument());
  }
  return false;
}

/// Every ValueDecl a pure key expression READS, so a caller can ask
/// whether anything wrote one of them between two lookups.
void collectKeyOperands(const clang::Expr *E,
                        std::vector<const clang::ValueDecl *> &Operands) {
  if (!E)
    return;
  const clang::Expr *Peeled = peelReadWrappersAndCasts(E);
  if (!Peeled)
    return;
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled)) {
    Operands.push_back(Ref->getDecl());
    return;
  }
  for (const clang::Stmt *Child : Peeled->children())
    if (const auto *Sub = clang::dyn_cast_or_null<clang::Expr>(Child))
      collectKeyOperands(Sub, Operands);
}

/// True when the two key expressions denote ONE key.
///
/// [associative.reqmts] (containers.tex lines 2686-2695) fixes key
/// equivalence by the comparison object — k1 and k2 are equivalent when
/// `comp(k1, k2) == false && comp(k2, k1) == false` — and line 2703 adds
/// that comp on two keys in the same container always returns the same
/// value. So the question is whether the two expressions evaluate to the
/// same key value, and three conditions settle it for a VARIABLE key:
///
///   - the same SPELLING, so the two name the same objects in the same
///     arrangement;
///   - PURITY, so evaluating either reads those objects and does nothing
///     else — no call that could store a different value first;
///   - and nothing WRITTEN between, neither the key's own operands nor
///     the map, so the objects hold the same bytes at both evaluations.
///
/// With all three, `m.count(k) > 0` guarding `m.at(k)` is a statement
/// about the very element `at` reads, which is what the presence guard is
/// written to say. Without any one of them this answers false and the
/// reads stay separate, which is the honest answer for two lookups that
/// may land on different elements.
bool isSameMapKeyExpr(const clang::Expr *A, const clang::Expr *B,
                      const clang::CompoundStmt *Body,
                      const clang::ASTContext &Context) {
  if (!A || !B)
    return false;
  const clang::SourceManager &SM = Context.getSourceManager();
  const clang::LangOptions &LangOpts = Context.getLangOpts();
  std::string TextA = keyText(A, SM, LangOpts);
  if (TextA.empty() || TextA != keyText(B, SM, LangOpts))
    return false;
  if (!isPureKeyRead(A) || !isPureKeyRead(B))
    return false;
  if (!Body)
    return true;

  // Nothing may write the key's own operands between the two
  // evaluations. The write walk is the one every other reader uses; a
  // non-VarDecl operand (a field, an enumerator) is left to the
  // conservative answer, since that walk asks about a named variable.
  std::vector<const clang::ValueDecl *> Operands;
  collectKeyOperands(A, Operands);
  clang::SourceLocation Earlier = A->getBeginLoc();
  clang::SourceLocation Later = B->getBeginLoc();
  if (SM.isBeforeInTranslationUnit(Later, Earlier))
    std::swap(Earlier, Later);
  for (const clang::ValueDecl *Operand : Operands) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Operand);
    if (!Var)
      return false;
    // A parameter or local the body never reassigns holds one value
    // throughout, which is exactly what two equal evaluations need.
    if (isSingleAssignmentLocal(*Var, *Body))
      continue;
    if (sequenceWrittenBefore(*Body, *Var, Later, SM))
      return false;
  }
  return true;
}

/// True when the two mapped reads name the SAME value — same container,
/// same key, same field. A guard about `m.at("a")` says nothing about
/// `m.at("b")`.
///
/// The key comparison has two tiers. A LITERAL key (or a name pinned to
/// one) compares by the literal itself, which is exact. A VARIABLE key
/// compares through isSameMapKeyExpr, whose three conditions —
/// identical spelling, purity, nothing written between — are what
/// [associative.reqmts]'s equivalence clause needs to hold of two
/// evaluations. Before that second tier existed a variable key matched
/// nothing, so `if (m.count(k) > 0) return Age{m.at(k)};` had its guard
/// dropped although the two lookups are written to be the same one.
bool isSameMapValueRead(const clang::Expr *E, const MapValueRead &Read,
                        const clang::CompoundStmt *Body,
                        const clang::ASTContext *Context) {
  MapValueRead Other = mapValueTarget(E, Body);
  if (!Other.Container || Other.Container != Read.Container ||
      Other.Field != Read.Field)
    return false;
  if (Read.KeyIsLiteral || Other.KeyIsLiteral)
    return Other.KeyIsLiteral && Read.KeyIsLiteral &&
           Other.KeyLiteral == Read.KeyLiteral;
  if (!Context)
    return false;
  return isSameMapKeyExpr(Read.KeyExpr, Other.KeyExpr, Body, *Context);
}

/// True when E is `Container.size()` or `Container.count(k)` for the
/// SAME named container — the read a size guard narrows.
bool isSameCountRead(const clang::Expr *E, const clang::ValueDecl *Container) {
  return Container && mapCountTarget(E) == Container;
}

/// The container a `c.empty()` call names, or nullptr.
/// [container.reqmts] (containers.tex lines 585-597) gives `c.empty()`
/// the value `c.begin() == c.end()`, so it is true exactly at length 0
/// and `!c.empty()` is the portable "length >= 1" guard.
const clang::ValueDecl *emptyCallTarget(const clang::Expr *E) {
  const auto *Call =
      clang::dyn_cast<clang::CXXMemberCallExpr>(peelReadWrappers(E));
  if (!Call || Call->getNumArgs() != 0)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "empty")
    return nullptr;
  const clang::Expr *Receiver = Call->getImplicitObjectArgument();
  if (!isMapContainerType(Receiver->getType()) &&
      !isSetContainerType(Receiver->getType()))
    return nullptr;
  return namedValue(Receiver);
}

/// The integer VALUE a braced map literal's entry at Key names, or
/// std::nullopt when the literal has no such entry with a literal value.
///
/// A braced map literal is a CXXConstructExpr taking one InitListExpr of
/// pair initializers, and each ENTRY arrives in one of two node shapes
/// depending on how the library's `value_type` is spelled: a braced
/// `{key, value}` that stays an InitListExpr, or the
/// `std::pair<const K, V>` CXXConstructExpr the pair's own two-argument
/// constructor produces from the same braces. Both name the identical
/// entry — a key expression and a value expression, in that order — so
/// both are read, and the walk reaches the `std::map<K,V>{{"a", 1}}`
/// spelling and the `{{"a", 1}, {"b", 2}}` one alike.
///
/// Reading only the InitListExpr shape is what left A8.guard.eq's
/// `if (m == std::map<std::string, int>{{"a", 1}}) return Age{m.at("a")};`
/// firing full int: the guard was recognized as a container equality,
/// this walk found no entry at "a", and the singleton the guard proves
/// was never returned.
///
/// One reader for one question: the entries of a map literal are the
/// same entries whether the literal stands in an equality GUARD or in
/// the container's own DECLARATION.
std::optional<int64_t> mapLiteralEntryValue(const clang::Expr *Literal,
                                            llvm::StringRef Key) {
  if (!Literal || Key.empty())
    return std::nullopt;
  std::optional<int64_t> Found;
  auto entryValueAt = [&](const clang::Expr *KeyExpr,
                          const clang::Expr *ValueExpr) {
    std::string EntryKey = keyLiteralOf(KeyExpr);
    if (EntryKey.empty() || EntryKey != Key)
      return;
    if (std::optional<int64_t> Value =
            integerLiteralValue(peelReadWrappersAndCasts(ValueExpr)))
      Found = Value;
  };
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Found)
      return;
    if (const auto *List = clang::dyn_cast<clang::InitListExpr>(S))
      if (List->getNumInits() == 2)
        entryValueAt(List->getInit(0), List->getInit(1));
    if (const auto *Pair = clang::dyn_cast<clang::CXXConstructExpr>(S))
      if (Pair->getNumArgs() == 2)
        entryValueAt(Pair->getArg(0), Pair->getArg(1));
    if (Found)
      return;
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(Literal);
  return Found;
}

/// A `m == std::map<K, V>{{"a", 1}}` whole-container equality guard, and
/// the mapped value it pins at Key.
///
/// [container.requirements.general] gives `a == b` the value
/// `equal(a.begin(), a.end(), b.begin(), b.end())` — the two containers
/// hold the same elements — so a held equality names every mapped value
/// EXACTLY. The value at Key is then the literal's own entry for that
/// key, a singleton.
///
/// Truth says which arm the read sits in: the equality is established by
/// `m == literal` held TRUE or by `m != literal` held FALSE, since
/// [expr.eq] makes the two exact complements over the same operands.
///
/// std::nullopt when the guard is not that shape over this container, or
/// when the literal has no entry at Key with an integer-literal value.
std::optional<int64_t> equalityGuardMappedValue(const clang::Expr *Cond,
                                                bool Truth,
                                                const clang::ValueDecl *Container,
                                                llvm::StringRef Key) {
  if (!Cond || Key.empty())
    return std::nullopt;
  const clang::Expr *Stripped = peelReadWrappers(Cond);
  const clang::Expr *Lhs = nullptr;
  const clang::Expr *Rhs = nullptr;
  bool IsEquality = false;
  if (const auto *Call =
          clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped)) {
    if (Call->getNumArgs() != 2)
      return std::nullopt;
    if (Call->getOperator() == clang::OO_EqualEqual)
      IsEquality = true;
    else if (Call->getOperator() == clang::OO_ExclaimEqual)
      IsEquality = false;
    else
      return std::nullopt;
    Lhs = Call->getArg(0);
    Rhs = Call->getArg(1);
  } else if (const auto *Rewritten =
                 clang::dyn_cast<clang::CXXRewrittenBinaryOperator>(Stripped)) {
    if (Rewritten->getOperator() == clang::BO_EQ)
      IsEquality = true;
    else if (Rewritten->getOperator() == clang::BO_NE)
      IsEquality = false;
    else
      return std::nullopt;
    Lhs = Rewritten->getLHS();
    Rhs = Rewritten->getRHS();
  } else {
    return std::nullopt;
  }
  if (IsEquality != Truth)
    return std::nullopt;

  const clang::Expr *Literal = nullptr;
  if (namedValue(Lhs) == Container)
    Literal = Rhs;
  else if (namedValue(Rhs) == Container)
    Literal = Lhs;
  if (!Literal)
    return std::nullopt;
  return mapLiteralEntryValue(Literal, Key);
}

/// The map a local's declaration COPY-CONSTRUCTED it from, or nullptr.
///
/// `std::map<K, V> cloned{m}` and `std::map<K, V> cloned(m)` are the
/// copy constructor ([map.cons] inherits it from
/// [container.requirements.general], whose table leaves `u == v` after
/// the copy), and that equality means the two hold the same elements. So
/// every question about the copy's contents has the source's own answer.
///
/// nullptr unless the initializer is exactly one argument naming one
/// container of the SAME type — a range construction, an entry list, or
/// a conversion is not this shape and is read by its own reader.
const clang::ValueDecl *copyConstructionSourceMap(const clang::VarDecl &Local) {
  if (!Local.hasInit())
    return nullptr;
  const clang::Expr *Init = Local.getInit()->IgnoreParenImpCasts();
  for (int Steps = 0; Steps < 4; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Init)) {
      Init = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
  if (!Construct || Construct->getNumArgs() != 1)
    return nullptr;
  const clang::Expr *Argument = Construct->getArg(0)->IgnoreParenImpCasts();
  if (const auto *Materialize =
          clang::dyn_cast<clang::MaterializeTemporaryExpr>(Argument))
    Argument = Materialize->getSubExpr()->IgnoreParenImpCasts();
  // A braced `{m}` arrives with the argument wrapped in a one-element
  // list, the same source named one node down.
  if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Argument);
      List && List->getNumInits() == 1)
    Argument = List->getInit(0)->IgnoreParenImpCasts();
  const clang::ValueDecl *Source = namedValue(Argument);
  if (!Source)
    return nullptr;
  if (!isMapContainerType(Source->getType()))
    return nullptr;
  // The same container type on both sides. A construction from a
  // DIFFERENT map type is a conversion whose element mapping this reader
  // does not state.
  if (Source->getType().getCanonicalType().getNonReferenceType() !=
      Local.getType().getCanonicalType().getNonReferenceType())
    return nullptr;
  return Source;
}

/// True when a local associative container's own declaration leaves it
/// holding NOTHING — the default construction [map.cons] gives an empty
/// container, whether written bare (`std::map<K, V> m;`), with empty
/// braces, or with an empty initializer list. A construction taking a
/// range, a count, or a non-empty list starts with elements this reader
/// does not read, and answers false.
bool startsEmpty(const clang::VarDecl &Local) {
  if (!Local.hasInit())
    return true;
  const clang::Expr *Init = Local.getInit()->IgnoreParenImpCasts();
  for (int Steps = 0; Steps < 4; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Init)) {
      Init = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Init))
    return List->getNumInits() == 0;
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
  if (!Construct)
    return false;
  if (Construct->getNumArgs() == 0)
    return true;
  // A one-argument construction over an EMPTY braced list is the same
  // empty container the bare declaration is.
  if (Construct->getNumArgs() == 1) {
    const clang::Expr *Arg = Construct->getArg(0)->IgnoreParenImpCasts();
    if (const auto *StdList =
            clang::dyn_cast<clang::CXXStdInitializerListExpr>(Arg))
      Arg = StdList->getSubExpr()->IgnoreParenImpCasts();
    if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Arg))
      return List->getNumInits() == 0;
  }
  return false;
}

} // namespace

const clang::ValueDecl *mapCopySource(const clang::ValueDecl *Container) {
  const auto *Local = clang::dyn_cast_or_null<clang::VarDecl>(Container);
  if (!Local || !Local->isLocalVarDecl())
    return nullptr;
  return copyConstructionSourceMap(*Local);
}

const clang::Expr *lastWriteToKey(const clang::Stmt &Body,
                                  const clang::ValueDecl &Container,
                                  llvm::StringRef Key,
                                  clang::SourceLocation UseLoc,
                                  const clang::SourceManager &SM) {
  if (Key.empty())
    return nullptr;
  const clang::Expr *Value = nullptr;
  clang::SourceLocation ValueLoc;
  bool Disturbed = false;
  // The statement that set Disturbed, and its LAST-TOUCH kind — recorded
  // at the same instant Disturbed itself is set, so the trace names the
  // exact statement this walk refused on rather than reconstructing a
  // guess from Disturbed alone afterwards.
  const clang::Stmt *DisturbedAt = nullptr;
  llvm::StringRef DisturbedKind;

  auto names = [&](const clang::Expr *E) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(peelReadWrappers(E));
    return Ref && Ref->getDecl() == &Container;
  };

  // The `m[k]` subscript an assignment's left side names, with its key.
  // Answers a null Base when the expression is not that shape.
  auto subscriptTarget = [&](const clang::Expr *E,
                             std::string &KeyOut) -> const clang::Expr * {
    const auto *Sub =
        clang::dyn_cast<clang::CXXOperatorCallExpr>(peelReadWrappers(E));
    if (!Sub || Sub->getOperator() != clang::OO_Subscript ||
        Sub->getNumArgs() != 2)
      return nullptr;
    KeyOut = keyLiteralOf(Sub->getArg(1));
    return Sub->getArg(0);
  };

  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Disturbed)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;

    // `m[k] = expr` for a plain mapped type, and the `operator=` call a
    // CLASS-typed mapped value's assignment is spelled as — both store
    // the right operand at that key.
    const clang::Expr *Lhs = nullptr;
    const clang::Expr *Rhs = nullptr;
    if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
        Assign && Assign->getOpcode() == clang::BO_Assign) {
      Lhs = Assign->getLHS();
      Rhs = Assign->getRHS();
    } else if (const auto *AsOperator =
                   clang::dyn_cast<clang::CXXOperatorCallExpr>(S);
               AsOperator && AsOperator->getOperator() == clang::OO_Equal &&
               AsOperator->getNumArgs() == 2) {
      Lhs = AsOperator->getArg(0);
      Rhs = AsOperator->getArg(1);
    }
    if (Lhs && Rhs) {
      std::string WrittenKey;
      if (const clang::Expr *Base = subscriptTarget(Lhs, WrittenKey);
          Base && names(Base)) {
        if (WrittenKey.empty()) {
          // A variable key may BE this key, so the write is not readable
          // and the container is no longer stated here. A WRITE, spelled
          // — the walk read it, it simply cannot compare it to Key.
          Disturbed = true;
          DisturbedAt = S;
          DisturbedKind = "written";
        } else if (WrittenKey == Key) {
          if (!ValueLoc.isValid() ||
              SM.isBeforeInTranslationUnit(ValueLoc, S->getBeginLoc())) {
            Value = Rhs;
            ValueLoc = S->getBeginLoc();
          }
        }
        // A write at a DIFFERENT literal key says nothing about this one
        // and leaves it alone.
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
    }

    // Anything else that can reach the container's contents disqualifies
    // the read: it may have replaced or removed what the write stored. A
    // bare `m[k]` or `m.at(k)` READ is not one of those — [map.access]
    // gives each a reference to the mapped value, and obtaining a
    // reference stores nothing. Without that exemption the very read
    // being derived disturbed its own write.
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      const auto *AsOperator = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
      const bool SubscriptRead =
          AsOperator && AsOperator->getOperator() == clang::OO_Subscript;
      if (!SubscriptRead) {
        for (const clang::Expr *Arg : Call->arguments()) {
          const clang::Expr *Bare = peelReadWrappers(Arg);
          if (names(Bare)) {
            // The container handed to an OPAQUE call — this walk cannot
            // read what that call does to it, so the disturbance is
            // HAVOCKED, not a write it merely declined to compare.
            Disturbed = true;
            DisturbedAt = S;
            DisturbedKind = "havocked";
          }
          if (const auto *Iter =
                  clang::dyn_cast<clang::CXXMemberCallExpr>(Bare))
            if (names(Iter->getImplicitObjectArgument())) {
              Disturbed = true;
              DisturbedAt = S;
              DisturbedKind = "havocked";
            }
        }
      }
    }
    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      if (Method && names(MemberCall->getImplicitObjectArgument())) {
        // The associative members that only READ. Everything else —
        // insert, erase, clear, try_emplace, emplace, merge, extract —
        // can change what a key maps to.
        llvm::StringRef Name =
            Method->getIdentifier() ? simpleName(Method) : llvm::StringRef();
        // An `m.erase(k)` at a LITERAL key OTHER than this one removes
        // nothing here. [associative.reqmts.general] (containers.tex
        // 3656-3667) gives `a.erase(k)` the effect "Erases all elements
        // in the container with key equivalent to k", and two DIFFERENT
        // literal keys are never equivalent under the container's own
        // ordering — so the entry this walk is tracking is untouched and
        // the write that stored it still states its value.
        //
        // Without this, A8.xfer.delete's `m["a"] = 200; m.erase("z");
        // return Age{m.at("a")};` discarded a fully-known write over an
        // erase the clause proves cannot reach it, and the read fell
        // through to a mapped type that states nothing.
        bool ErasesAnotherLiteralKey = false;
        if (Name == "erase" && MemberCall->getNumArgs() == 1) {
          std::string ErasedKey = keyLiteralOf(MemberCall->getArg(0));
          ErasesAnotherLiteralKey = !ErasedKey.empty() && ErasedKey != Key;
        }
        // An `a.merge(n)` cannot change a value THIS container already
        // holds at this key. [associative.reqmts.general] (containers.tex
        // 3624-3631) gives merge the effect "Attempts to extract each
        // element in a2 and insert it into a … In containers with unique
        // keys, if there is an element in a with key equivalent to the
        // key of an element from a2, then that element is not extracted
        // from a2." A write to this key already seen (Value is set, and
        // this walk runs in source order) puts such an element in a, so
        // the merge leaves it exactly as the write stored it — the
        // OPPOSITE of the JS/Python rule, which is what A8.xfer.merge
        // exists to state.
        //
        // Only for a UNIQUE-key container: a multimap holds several
        // elements per key and the clause's exemption does not apply.
        bool MergeCannotReachThisKey = false;
        if (Name == "merge" && Value &&
            isUniqueKeyMapType(
                MemberCall->getImplicitObjectArgument()->getType()))
          MergeCannotReachThisKey = true;
        if (!ErasesAnotherLiteralKey && !MergeCannotReachThisKey &&
            Name != "at" && Name != "size" &&
            Name != "empty" && Name != "count" && Name != "contains" &&
            Name != "find" && Name != "begin" && Name != "end" &&
            Name != "cbegin" && Name != "cend" && Name != "rbegin" &&
            Name != "rend") {
          // A named mutator this walk chose not to model precisely
          // (insert, erase at an unread key, clear, try_emplace,
          // emplace, merge outside the exemption above, extract) —
          // FORGOTTEN: the call is read, its effect on this key is what
          // the walk declines to state.
          Disturbed = true;
          DisturbedAt = S;
          DisturbedKind = "forgotten";
        }
      }
    }
    if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(S);
        Unary && Unary->getOpcode() == clang::UO_AddrOf &&
        names(Unary->getSubExpr())) {
      // The container's address taken — an alias through which anything
      // could change it, and this walk cannot see through the alias.
      Disturbed = true;
      DisturbedAt = S;
      DisturbedKind = "havocked";
    }

    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (Disturbed) {
    noteLastTouch(DisturbedKind, DisturbedAt);
    return nullptr;
  }
  return Value;
}

std::optional<std::vector<std::string>>
literalKeysOfLocalMap(const clang::Stmt &Body, const clang::ValueDecl &Container,
                      clang::SourceLocation UseLoc,
                      const clang::SourceManager &SM) {
  std::vector<std::string> Keys;
  bool Disturbed = false;
  // The same last-touch pair lastWriteToKey records, for this walk's own
  // decline.
  const clang::Stmt *DisturbedAt = nullptr;
  llvm::StringRef DisturbedKind;

  auto names = [&](const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(peelReadWrappers(E));
    return Ref && Ref->getDecl() == &Container;
  };

  // The `m[k]` subscript an assignment's left side names, with its key —
  // the same shape lastWriteToKey reads, asked for the KEY rather than
  // for the stored value.
  //
  // The key's OWN BYTES, not keyLiteralOf's spelling. keyLiteralOf names
  // an equivalence CLASS, so it prefixes the kind ("s:AA") to keep a
  // string key apart from an integer one that would otherwise collide;
  // that name is for comparing two reads inside this unit and is never a
  // value. This function's keys ARE values — they flow into the string
  // judgment as the elements of the key sequence — so a prefixed
  // spelling reaches a declared string sink as the key's content and is
  // refused against a grammar the real key satisfies. A8.xfer.keys'
  // `keys[0]` at a Code-declared sink read "s:AA" and was refused
  // against /^[A-Z]{2}$/, which "AA" itself matches.
  auto keyBytesOf = [](const clang::Expr *Key) -> std::string {
    if (!Key)
      return {};
    const clang::Expr *Peeled = peelReadWrappersAndCasts(Key);
    if (const auto *Str = clang::dyn_cast<clang::StringLiteral>(Peeled))
      return Str->getString().str();
    // A `std::string` key spelled as a literal sits one construction
    // down, the same wrapping keyLiteralOf reads through.
    if (const auto *Construct =
            clang::dyn_cast<clang::CXXConstructExpr>(Peeled))
      if (Construct->getNumArgs() >= 1)
        if (const auto *Inner = clang::dyn_cast<clang::StringLiteral>(
                peelReadWrappersAndCasts(Construct->getArg(0))))
          return Inner->getString().str();
    return {};
  };
  auto subscriptTarget = [&](const clang::Expr *E,
                             std::string &KeyOut) -> const clang::Expr * {
    const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(
        peelReadWrappers(E));
    if (!Sub || Sub->getOperator() != clang::OO_Subscript ||
        Sub->getNumArgs() != 2)
      return nullptr;
    KeyOut = keyBytesOf(Sub->getArg(1));
    return Sub->getArg(0);
  };

  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Disturbed)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;

    const clang::Expr *Lhs = nullptr;
    if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
        Assign && Assign->getOpcode() == clang::BO_Assign) {
      Lhs = Assign->getLHS();
    } else if (const auto *AsOperator =
                   clang::dyn_cast<clang::CXXOperatorCallExpr>(S);
               AsOperator && AsOperator->getOperator() == clang::OO_Equal &&
               AsOperator->getNumArgs() == 2) {
      Lhs = AsOperator->getArg(0);
    }
    if (Lhs) {
      std::string WrittenKey;
      if (const clang::Expr *Base = subscriptTarget(Lhs, WrittenKey);
          Base && names(Base)) {
        if (WrittenKey.empty()) {
          // A variable key adds an element this reader cannot name, so
          // the key SET is no longer stated by these writes — a WRITE,
          // spelled, that this walk simply cannot name the key of.
          Disturbed = true;
          DisturbedAt = S;
          DisturbedKind = "written";
        } else if (std::find(Keys.begin(), Keys.end(), WrittenKey) ==
                   Keys.end()) {
          // [associative.reqmts] admits at most one element per key, so a
          // second write at the same key replaces a value and adds no
          // member to the key set.
          Keys.push_back(WrittenKey);
        }
        for (const clang::Stmt *Child : S->children())
          walk(Child);
        return;
      }
    }

    // The same disturbance rule lastWriteToKey holds, for the same
    // reason: anything that can reach the contents can add or remove a
    // KEY, and then the writes above are not the key set.
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      const auto *AsOperator = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
      const bool SubscriptRead =
          AsOperator && AsOperator->getOperator() == clang::OO_Subscript;
      if (!SubscriptRead) {
        for (const clang::Expr *Arg : Call->arguments()) {
          const clang::Expr *Bare = peelReadWrappers(Arg);
          if (names(Bare)) {
            Disturbed = true;
            DisturbedAt = S;
            DisturbedKind = "havocked";
          }
          if (const auto *Iter =
                  clang::dyn_cast<clang::CXXMemberCallExpr>(Bare))
            if (names(Iter->getImplicitObjectArgument())) {
              Disturbed = true;
              DisturbedAt = S;
              DisturbedKind = "havocked";
            }
        }
      }
    }
    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      if (Method && names(MemberCall->getImplicitObjectArgument())) {
        llvm::StringRef Name =
            Method->getIdentifier() ? simpleName(Method) : llvm::StringRef();
        if (Name != "at" && Name != "size" && Name != "empty" &&
            Name != "count" && Name != "contains" && Name != "find" &&
            Name != "begin" && Name != "end" && Name != "cbegin" &&
            Name != "cend" && Name != "rbegin" && Name != "rend") {
          Disturbed = true;
          DisturbedAt = S;
          DisturbedKind = "forgotten";
        }
      }
    }
    if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(S);
        Unary && Unary->getOpcode() == clang::UO_AddrOf &&
        names(Unary->getSubExpr())) {
      Disturbed = true;
      DisturbedAt = S;
      DisturbedKind = "havocked";
    }

    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (Disturbed) {
    noteLastTouch(DisturbedKind, DisturbedAt);
    return std::nullopt;
  }
  if (Keys.empty())
    return std::nullopt;
  // [map.overview] fixes the default comparison object as `less<Key>`, so
  // the container's iteration order is the keys' own ascending order —
  // NOT the order these writes appear in. A loop pushing keys visits them
  // that way, so the sequence this reader hands back is sorted.
  std::sort(Keys.begin(), Keys.end());
  return Keys;
}

MapValueRead mapValueTarget(const clang::Expr *E,
                            const clang::CompoundStmt *Body) {
  if (!E)
    return {};
  const clang::Expr *Peeled = peelReadWrappers(E);

  // `m.at(k).value_` — a MemberExpr whose base is the mapped read. Read
  // first, so the field is carried alongside the value it belongs to.
  // An ARROW member is not peeled here: `it->second` is itself the
  // mapped read, handled below.
  // simpleName rather than getName(): a member decl with no identifier
  // (a conversion, an overloaded operator) has no name to read, and
  // getName() asserts on one.
  const clang::ValueDecl *Field = nullptr;
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Peeled)) {
    if (!Member->isArrow() && Member->getMemberDecl() &&
        simpleName(Member->getMemberDecl()) != "second") {
      Field = clang::dyn_cast<clang::ValueDecl>(Member->getMemberDecl());
      Peeled = peelReadWrappers(Member->getBase());
    }
  }

  // `it->second` / `pair.second` — the mapped half of a value_type pair.
  // [associative.reqmts] makes value_type `pair<const key_type,
  // mapped_type>`, so `second` IS the mapped value.
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Peeled)) {
    if (Member->getMemberDecl() &&
        simpleName(Member->getMemberDecl()) == "second") {
      MapValueRead Read;
      Read.MappedType = Member->getType();
      Read.Field = Field;
      const clang::Expr *Base = peelReadWrappersAndCasts(Member->getBase());
      // Through an ITERATOR local bound from `m.find(k)` or
      // `m.try_emplace(...).first` — the map it names is the container,
      // and the key that bound it is this read's key.
      if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Base)) {
        if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
          std::string Key;
          if (const clang::ValueDecl *Container =
                  mapOfIteratorLocal(Var, &Key)) {
            Read.Container = Container;
            Read.KeyLiteral = Key;
            Read.KeyIsLiteral = !Key.empty();
            return Read;
          }
        }
      }
      // Directly off a call — `m.try_emplace(k, def).first->second`,
      // `m.find(k)->second`. The `first` MemberExpr and the arrow's own
      // operator-> call are peeled by walking to the CXXMemberCallExpr
      // underneath.
      const clang::Expr *Walk = Base;
      if (const auto *First = clang::dyn_cast<clang::MemberExpr>(Walk))
        if (First->getMemberDecl() &&
            simpleName(First->getMemberDecl()) == "first")
          Walk = peelReadWrappersAndCasts(First->getBase());
      if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Walk)) {
        const clang::CXXMethodDecl *Method = Call->getMethodDecl();
        if (Method) {
          llvm::StringRef Name = simpleName(Method);
          if ((Name == "find" || Name == "try_emplace" || Name == "emplace" ||
               Name == "insert") &&
              isMapContainerType(
                  Call->getImplicitObjectArgument()->getType())) {
            Read.Container = namedValue(Call->getImplicitObjectArgument());
            if (Call->getNumArgs() >= 1) {
              Read.KeyLiteral = keyLiteralOf(Call->getArg(0));
              Read.KeyExpr = Call->getArg(0);
            }
            Read.KeyIsLiteral = !Read.KeyLiteral.empty();
            if (Read.Container)
              return Read;
          }
        }
      }
      // `entries[i].second` over a vector of the map's own value_type —
      // the pair's mapped half, whose type states the set even though no
      // map is named. The container is left null (no map to guard
      // against), so this returns nothing and the sequence reader owns
      // that shape.
      return {};
    }
  }

  // `m.at(k)` and `m[k]`.
  const clang::Expr *Base = nullptr;
  const clang::Expr *Key = nullptr;
  if (const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(Peeled)) {
    if (Call->getOperator() == clang::OO_Subscript &&
        Call->getNumArgs() == 2) {
      Base = Call->getArg(0);
      Key = Call->getArg(1);
    }
  } else if (const auto *At =
                 clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    const clang::CXXMethodDecl *Method = At->getMethodDecl();
    if (Method && simpleName(Method) == "at" && At->getNumArgs() == 1) {
      Base = At->getImplicitObjectArgument();
      Key = At->getArg(0);
    }
  }
  if (!Base || !Key)
    return {};
  if (!isMapContainerType(Base->getType()))
    return {};
  const clang::ValueDecl *Container = namedValue(Base);
  if (!Container)
    return {};

  MapValueRead Read;
  Read.Container = Container;
  Read.MappedType = Peeled->getType();
  Read.KeyLiteral = keyLiteralThroughLocal(Key, Body);
  Read.KeyIsLiteral = !Read.KeyLiteral.empty();
  Read.KeyExpr = Key;
  Read.Field = Field;
  return Read;
}

/// The mapped VALUE a local map's own braced-literal DECLARATION states
/// at Key, or std::nullopt.
///
/// `std::map<std::string, int32_t> m{{"a", 200}}` initializes from an
/// `initializer_list<value_type>` ([map.cons]), and
/// [associative.reqmts] admits at most one element per key — so the
/// entry whose first component is Key states that key's mapped value
/// outright, exactly the way an `m["a"] = 200` assignment does.
///
/// The entry scan is mapLiteralEntryValue's, which already reads both
/// node shapes a braced entry arrives in (the InitListExpr the braces
/// keep, and the CXXConstructExpr the pair's own two-argument
/// constructor produces from the same braces) — one reader for one
/// question, whether the literal stands in a guard or in the
/// declaration.
static std::optional<int64_t>
declaredMapLiteralValue(const clang::VarDecl &Container, llvm::StringRef Key) {
  if (Key.empty() || !Container.hasInit())
    return std::nullopt;
  return mapLiteralEntryValue(Container.getInit(), Key);
}

std::optional<SignedWindow>
mapValueWindow(clang::ASTContext &Context, const MapValueRead &Read,
               const std::vector<GuardFact> &EnclosingConditions,
               const clang::CompoundStmt *Body, clang::SourceLocation UseLoc) {
  if (!Read.Container)
    return std::nullopt;

  // The mapped type. Taken from the CONTAINER's own second template
  // argument rather than from the read's result type, since the sugared
  // argument keeps the `Age` alias the validator reader recognizes,
  // while the call's result is already the canonical
  // `rfl::Validator<...>`. The read's own type is the fallback for a
  // shape whose container argument cannot be read (an `it->second`
  // whose iterator names no map template argument list).
  std::optional<clang::QualType> Mapped = mappedTypeOf(Read.Container);
  if (!Mapped && !Read.MappedType.isNull())
    Mapped = Read.MappedType;
  if (!Mapped)
    return std::nullopt;

  // A LOCAL map a statement before this read has written holds whatever
  // that statement put there — `m["a"] = 200`, an insert, an erase. The
  // mapped type's own range is then not a set the program proved, and
  // refusing a value against it is a wrong answer. Two things still
  // state the set over a written map, because neither reads the
  // contents: an enclosing guard naming this very read, and the mapped
  // type's own DECLARED refinement. With neither, this declines. A
  // PARAMETER is left alone: no statement in this body established its
  // contents, so its declared mapped type is the honest bound.
  //
  // A local BUILT FROM A RANGE (`std::map<K, V> m(pairs.begin(),
  // pairs.end())`) stands exactly where a written one does: the range's
  // elements are what it holds, this reader does not read them, and the
  // mapped type's own range is again a set the program never proved.
  // Treating such a map as a bare declaration served int32_t's whole
  // range at A8.seed.conversion's own `Age{m.at("a")}`, refusing a value
  // the construction pins at 1.
  bool Written = false;
  if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Read.Container);
      Local && Local->isLocalVarDecl()) {
    // The map's own BRACED LITERAL declaration states this key's mapped
    // value outright — [map.cons] initializes from the entry list and
    // [associative.reqmts] admits at most one element per key, so the
    // entry naming this key IS what the map holds there. Read before the
    // "did not start empty, so its contents are unstated" rule below,
    // which is otherwise correct and which declined every such literal:
    // A8.seed.literal's `std::map<std::string, int32_t> m{{"a", 200}};
    // m.at("a")` derived nothing although the literal pins it at 200.
    //
    // Only when nothing WRITES the map afterwards: a later `m["a"] = x`
    // replaces what the literal put there, and the write readers own
    // that question.
    if (Read.KeyIsLiteral && Local->hasInit() &&
        (!Body || !sequenceWrittenBefore(*Body, *Local, UseLoc,
                                         Context.getSourceManager()))) {
      if (std::optional<int64_t> Declared =
              declaredMapLiteralValue(*Local, Read.KeyLiteral))
        return SignedWindow{*Declared, *Declared,
                            std::vector<int64_t>{*Declared}};
    }
    if (Body)
      Written = sequenceWrittenBefore(*Body, *Local, UseLoc,
                                      Context.getSourceManager());
    if (!Written && Local->hasInit() && !startsEmpty(*Local))
      Written = true;
  }

  std::optional<SignedWindow> MappedRefinement = refinementWindowOfType(
      Context, *Mapped, Read.Container->getSourceRange());

  // With a field named, the flowing value is that FIELD's own type — a
  // refined mapped value's stored value (`Age::value_` is int32_t),
  // intersected with the mapped type's own declared set, which is the
  // tighter true claim.
  std::optional<SignedWindow> Window;
  if (Read.Field) {
    Window = windowOfType(Context, Read.Field->getType(),
                          Read.Field->getSourceRange());
    if (std::optional<SignedWindow> Refined =
            windowOfType(Context, *Mapped, Read.Container->getSourceRange())) {
      if (!Window) {
        Window = Refined;
      } else {
        Window->Lo = std::max(Window->Lo, Refined->Lo);
        Window->Hi = std::min(Window->Hi, Refined->Hi);
      }
    }
  } else {
    Window = windowOfType(Context, *Mapped, Read.Container->getSourceRange());
  }
  if (!Window)
    return std::nullopt;

  bool SeededFromRefinement = false;
  if (Written) {
    if (MappedRefinement && !Read.Field) {
      Window = MappedRefinement;
      SeededFromRefinement = true;
    } else {
      Window = SignedWindow{std::numeric_limits<int64_t>::min(),
                            std::numeric_limits<int64_t>::max()};
    }
  }
  const SignedWindow Seed = *Window;

  // A whole-container equality guard names this key's mapped value
  // EXACTLY, so it answers before any bound is folded — nothing a
  // comparison could add narrows a singleton further.
  if (!Read.Field && Read.KeyIsLiteral) {
    for (const GuardFact &Fact : EnclosingConditions) {
      if (std::optional<int64_t> Value = equalityGuardMappedValue(
              Fact.Cond, Fact.Truth, Read.Container, Read.KeyLiteral))
        return SignedWindow{*Value, *Value, std::vector<int64_t>{*Value}};
    }
  }

  foldGuards(EnclosingConditions,
             [&](const clang::Expr *E) {
               return isSameMapValueRead(E, Read, Body, &Context);
             },
             *Window);

  // A written map whose window no guard touched, and whose mapped type
  // carries no refinement of its own, has no derived set here — the
  // statement that wrote it is what states the contents, and this reader
  // does not read statements.
  if (Written && !SeededFromRefinement && Window->Lo == Seed.Lo &&
      Window->Hi == Seed.Hi)
    return std::nullopt;

  if (Window->Lo > Window->Hi)
    return std::nullopt;
  return Window;
}

SetElementRead setElementTarget(const clang::Expr *E) {
  if (!E)
    return {};
  const clang::Expr *Peeled = peelReadWrappers(E);

  // `(*s.begin()).value_` — a MemberExpr whose base is the element read.
  const clang::ValueDecl *Field = nullptr;
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Peeled)) {
    if (!Member->isArrow() && Member->getMemberDecl()) {
      Field = clang::dyn_cast<clang::ValueDecl>(Member->getMemberDecl());
      Peeled = peelReadWrappers(Member->getBase());
    }
  }

  // The dereference. A set iterator's `*` is an OVERLOADED operator, so
  // a CXXOperatorCallExpr — never the built-in UnaryOperator node, which
  // represents only a raw pointer dereference.
  const clang::Expr *Iterator = nullptr;
  if (const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(Peeled)) {
    if (Call->getOperator() == clang::OO_Star && Call->getNumArgs() == 1)
      Iterator = Call->getArg(0);
  } else if (const auto *Star =
                 clang::dyn_cast<clang::UnaryOperator>(Peeled)) {
    if (Star->getOpcode() == clang::UO_Deref)
      Iterator = Star->getSubExpr();
  }
  if (!Iterator)
    return {};

  // The iterator itself: `s.begin()` written in place, or a local bound
  // from it. Both name the same element.
  const clang::Expr *Source = peelReadWrappersAndCasts(Iterator);
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Source))
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
      if (Var->hasInit())
        Source = peelReadWrappersAndCasts(Var->getInit());

  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Source);
  if (!Call || Call->getNumArgs() != 0)
    return {};
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method)
    return {};
  llvm::StringRef Name = simpleName(Method);
  if (Name != "begin" && Name != "cbegin" && Name != "rbegin" &&
      Name != "crbegin")
    return {};
  const clang::Expr *Receiver = Call->getImplicitObjectArgument();
  if (!isSetContainerType(Receiver->getType()))
    return {};

  SetElementRead Read;
  Read.Container = namedValue(Receiver);
  Read.Field = Field;
  if (!Read.Container)
    return {};
  return Read;
}

std::optional<SignedWindow>
setElementWindow(clang::ASTContext &Context, const SetElementRead &Read,
                 const std::vector<GuardFact> &EnclosingConditions,
                 const clang::CompoundStmt *Body,
                 clang::SourceLocation UseLoc) {
  if (!Read.Container)
    return std::nullopt;
  std::optional<clang::QualType> Element = setElementTypeOf(Read.Container);
  if (!Element)
    return std::nullopt;

  bool Written = false;
  if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Read.Container);
      Local && Body && Local->isLocalVarDecl())
    Written = sequenceWrittenBefore(*Body, *Local, UseLoc,
                                    Context.getSourceManager());

  std::optional<SignedWindow> ElementRefinement = refinementWindowOfType(
      Context, *Element, Read.Container->getSourceRange());

  std::optional<SignedWindow> Window;
  if (Read.Field) {
    Window = windowOfType(Context, Read.Field->getType(),
                          Read.Field->getSourceRange());
    if (std::optional<SignedWindow> Refined =
            windowOfType(Context, *Element, Read.Container->getSourceRange())) {
      if (!Window) {
        Window = Refined;
      } else {
        Window->Lo = std::max(Window->Lo, Refined->Lo);
        Window->Hi = std::min(Window->Hi, Refined->Hi);
      }
    }
  } else {
    Window = windowOfType(Context, *Element, Read.Container->getSourceRange());
  }
  if (!Window)
    return std::nullopt;

  bool SeededFromRefinement = false;
  if (Written) {
    if (ElementRefinement && !Read.Field) {
      Window = ElementRefinement;
      SeededFromRefinement = true;
    } else {
      Window = SignedWindow{std::numeric_limits<int64_t>::min(),
                            std::numeric_limits<int64_t>::max()};
    }
  }
  const SignedWindow Seed = *Window;

  foldGuards(EnclosingConditions,
             [&](const clang::Expr *E) {
               SetElementRead Other = setElementTarget(E);
               return Other.Container && Other.Container == Read.Container &&
                      Other.Field == Read.Field;
             },
             *Window);

  if (Written && !SeededFromRefinement && Window->Lo == Seed.Lo &&
      Window->Hi == Seed.Hi)
    return std::nullopt;
  if (Window->Lo > Window->Hi)
    return std::nullopt;
  return Window;
}


std::optional<int64_t> localMapElementCount(const clang::Stmt &Body,
                                            const clang::ValueDecl &Container,
                                            clang::SourceLocation UseLoc,
                                            const clang::SourceManager &SM) {
  const auto *Local = clang::dyn_cast<clang::VarDecl>(&Container);
  if (!Local || !Local->isLocalVarDecl() || !startsEmpty(*Local))
    return std::nullopt;
  std::optional<std::vector<std::string>> Keys =
      literalKeysOfLocalMap(Body, Container, UseLoc, SM);
  if (!Keys)
    return std::nullopt;
  std::vector<std::string> Distinct = *Keys;
  std::sort(Distinct.begin(), Distinct.end());
  Distinct.erase(std::unique(Distinct.begin(), Distinct.end()), Distinct.end());
  return static_cast<int64_t>(Distinct.size());
}

/// The MAP a container's declaration copied its elements from, following
/// whole-range constructions as far as they go.
///
/// `std::map<K, V> rebuilt(entries.begin(), entries.end())` holds what
/// `entries` held; `std::vector<std::pair<K, V>> entries(m.begin(),
/// m.end())` holds what `m` held. Each construction over a whole
/// `begin()`/`end()` pair copies every element and adds none
/// ([associative.reqmts]' range constructor, [sequence.reqmts]' own), so
/// following the chain back reaches the map whose keys these elements
/// ARE — and a map's keys are distinct ([associative.reqmts]), which is
/// what makes the rebuilt map's element count that map's own rather than
/// merely at most it.
///
/// nullptr when a link is not a whole-range construction over one named
/// container, or when the chain does not end at a map.
const clang::ValueDecl *rangeCopySourceMap(const clang::ValueDecl *Container) {
  const clang::ValueDecl *Cursor = Container;
  for (int Links = 0; Links < 4; ++Links) {
    const auto *Local = clang::dyn_cast_or_null<clang::VarDecl>(Cursor);
    if (!Local || !Local->hasInit())
      return nullptr;
    const clang::Expr *Init = Local->getInit()->IgnoreParenImpCasts();
    for (int Steps = 0; Steps < 4; ++Steps) {
      if (const auto *Cleanups =
              clang::dyn_cast<clang::ExprWithCleanups>(Init)) {
        Init = Cleanups->getSubExpr()->IgnoreParenImpCasts();
        continue;
      }
      break;
    }
    const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
    if (!Construct || Construct->getNumArgs() != 2)
      return nullptr;
    auto endpoint = [](const clang::Expr *Arg,
                       llvm::StringRef Wanted) -> const clang::ValueDecl * {
      const auto *Member =
          clang::dyn_cast<clang::CXXMemberCallExpr>(Arg->IgnoreParenImpCasts());
      if (!Member || Member->getNumArgs() != 0)
        return nullptr;
      const clang::CXXMethodDecl *Method = Member->getMethodDecl();
      if (!Method || !Method->getIdentifier() || Method->getName() != Wanted)
        return nullptr;
      return namedValue(Member->getImplicitObjectArgument());
    };
    const clang::ValueDecl *First = endpoint(Construct->getArg(0), "begin");
    if (!First || First != endpoint(Construct->getArg(1), "end"))
      return nullptr;
    if (isMapContainerType(First->getType()))
      return First;
    Cursor = First;
  }
  return nullptr;
}

const clang::ValueDecl *mapCountTarget(const clang::Expr *E) {
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      peelReadWrappersAndCasts(E));
  if (!Call)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method)
    return nullptr;
  llvm::StringRef Name = simpleName(Method);
  const bool IsSize = Name == "size" && Call->getNumArgs() == 0;
  const bool IsCount = Name == "count" && Call->getNumArgs() == 1;
  if (!IsSize && !IsCount)
    return nullptr;
  // A SET's own size/count is the same count a map's is — its clause is
  // the same [container.reqmts] one, and its key uniqueness the same
  // [associative.reqmts] one. Both are served here.
  const clang::Expr *Receiver = Call->getImplicitObjectArgument();
  if (!isMapContainerType(Receiver->getType()) &&
      !isSetContainerType(Receiver->getType()))
    return nullptr;
  return namedValue(Receiver);
}

bool lastMutationIsClear(const clang::Stmt &Body,
                         const clang::ValueDecl &Container,
                         clang::SourceLocation UseLoc,
                         const clang::SourceManager &SM) {
  bool SawClear = false;

  auto names = [&](const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(peelReadWrappers(E));
    return Ref && Ref->getDecl() == &Container;
  };

  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;

    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      if (Method && names(MemberCall->getImplicitObjectArgument())) {
        llvm::StringRef Name =
            Method->getIdentifier() ? simpleName(Method) : llvm::StringRef();
        if (Name == "clear") {
          // A later clear simply restates the same postcondition; the
          // walk keeps going in source order so a clear followed by any
          // OTHER mutation still clears SawClear below.
          SawClear = true;
        } else if (Name != "size" && Name != "empty" && Name != "count" &&
                   Name != "contains" && Name != "find" && Name != "at" &&
                   Name != "begin" && Name != "end" && Name != "cbegin" &&
                   Name != "cend" && Name != "rbegin" && Name != "rend") {
          // Any other member call that can add, remove, or replace an
          // element (insert, erase, emplace, `operator[]`, merge, …)
          // makes clear's postcondition stale.
          SawClear = false;
        }
      }
    }
    // A subscript write, or the container handed out by non-const
    // reference/pointer, disturbs the same way lastWriteToKey's own walk
    // treats it — the postcondition survives only while nothing else
    // reaches the contents.
    if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
        Assign && Assign->getOpcode() == clang::BO_Assign) {
      const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(
          peelReadWrappers(Assign->getLHS()));
      if (Sub && Sub->getOperator() == clang::OO_Subscript &&
          Sub->getNumArgs() == 2 && names(Sub->getArg(0)))
        SawClear = false;
    }
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      const auto *AsOperator = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
      const bool SubscriptRead =
          AsOperator && AsOperator->getOperator() == clang::OO_Subscript;
      if (!SubscriptRead) {
        // The container handed to ANOTHER function as an argument — by
        // value or by reference alike, since a by-value copy still means
        // this call is not the member-call shape checked above and the
        // conservative answer is to disturb.
        for (const clang::Expr *Arg : Call->arguments())
          if (names(peelReadWrappers(Arg)))
            SawClear = false;
      }
    }
    if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(S);
        Unary && Unary->getOpcode() == clang::UO_AddrOf &&
        names(Unary->getSubExpr()))
      SawClear = false;

    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  return SawClear;
}

bool lastMutationIsInsertOfKey(const clang::CompoundStmt &Body,
                               const clang::ValueDecl &Container,
                               const clang::Expr &KeyRead,
                               clang::SourceLocation UseLoc,
                               const clang::ASTContext &Context) {
  const clang::SourceManager &SM = Context.getSourceManager();
  const clang::Expr *InsertedKey = nullptr;

  auto names = [&](const clang::Expr *E) {
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(peelReadWrappers(E));
    return Ref && Ref->getDecl() == &Container;
  };

  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;

    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      if (Method && names(MemberCall->getImplicitObjectArgument())) {
        llvm::StringRef Name =
            Method->getIdentifier() ? simpleName(Method) : llvm::StringRef();
        if (Name == "insert" && MemberCall->getNumArgs() == 1) {
          // A single-argument `insert(x)` on a set: [set.modifiers]
          // leaves an element equivalent to x present either way. Track
          // the LATEST such call; any mutation after it, tested below,
          // clears the fact again.
          InsertedKey = MemberCall->getArg(0);
        } else if (Name != "size" && Name != "empty" && Name != "count" &&
                   Name != "contains" && Name != "find" && Name != "at" &&
                   Name != "begin" && Name != "end" && Name != "cbegin" &&
                   Name != "cend" && Name != "rbegin" && Name != "rend") {
          InsertedKey = nullptr;
        }
      }
    }
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      const auto *AsOperator = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
      const bool SubscriptRead =
          AsOperator && AsOperator->getOperator() == clang::OO_Subscript;
      // The container passed to another call by value or reference — the
      // member-call branch above already reads `Container.insert(x)`
      // itself, whose only argument is the key, not the container, so
      // this loop cannot mistake that call for a disturbance of it.
      if (!SubscriptRead) {
        for (const clang::Expr *Arg : Call->arguments())
          if (names(peelReadWrappers(Arg)))
            InsertedKey = nullptr;
      }
    }
    if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(S);
        Unary && Unary->getOpcode() == clang::UO_AddrOf &&
        names(Unary->getSubExpr()))
      InsertedKey = nullptr;

    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (!InsertedKey)
    return false;

  // The insert's own argument must name the SAME value the count reads
  // — the same two-tier comparison mapValueTarget's key-identity check
  // uses: a literal compares by spelling, a variable by identical
  // source text, purity, and nothing written to its operands between
  // the insert and the read.
  std::string InsertedLiteral = keyLiteralOf(InsertedKey);
  std::string ReadLiteral = keyLiteralOf(&KeyRead);
  if (!InsertedLiteral.empty() || !ReadLiteral.empty())
    return !InsertedLiteral.empty() && InsertedLiteral == ReadLiteral;

  return isSameMapKeyExpr(InsertedKey, &KeyRead, &Body, Context);
}

std::optional<SignedWindow>
mapCountWindow(clang::ASTContext &Context, const clang::Expr *E,
               const clang::ValueDecl *Container,
               const std::vector<GuardFact> &EnclosingConditions,
               const clang::CompoundStmt *Body, clang::SourceLocation UseLoc) {
  if (!Container || !E)
    return std::nullopt;

  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      peelReadWrappersAndCasts(E));
  if (!Call || !Call->getMethodDecl())
    return std::nullopt;
  const bool IsCount = simpleName(Call->getMethodDecl()) == "count";

  // A `size()` (or set/map `count(k)`, below) whose LAST reachable
  // mutation is `Container.clear()` reads the postcondition
  // [container.reqmts] gives clear() directly: every element erased,
  // size() == 0. Answered before the written-key-count arm below, since
  // a cleared local's own literal-key writes (if any came before the
  // clear) name keys that are no longer present.
  if (!IsCount && Body &&
      lastMutationIsClear(*Body, *Container, UseLoc,
                          Context.getSourceManager()))
    return SignedWindow{0, 0, std::vector<int64_t>{0}};

  // A LOCAL map this body built from nothing, written only at literal
  // keys, holds exactly those distinct keys — [map.access] gives
  // `operator[]` the effect of inserting a value_type at a key that is
  // absent, and [associative.reqmts] admits at most one element with a
  // given key, so the container ends up with one element per distinct key
  // written and no others. Its size is that many, exactly.
  //
  // Only for a map that started EMPTY. A parameter, or a local
  // constructed from a range, already holds elements the writes say
  // nothing about, and counting only the written keys would state a size
  // the program never proved.
  if (!IsCount && Body) {
    auto writtenKeyCount =
        [&](const clang::ValueDecl *Map) -> std::optional<int64_t> {
      if (!Map)
        return std::nullopt;
      return localMapElementCount(*Body, *Map, UseLoc,
                                  Context.getSourceManager());
    };
    if (std::optional<int64_t> Count = writtenKeyCount(Container))
      return SignedWindow{*Count, *Count, std::vector<int64_t>{*Count}};
    // A map RANGE-CONSTRUCTED from a copy chain that starts at another
    // map holds that map's own elements: each whole-range construction
    // copies every element and adds none, and the keys arriving are the
    // source map's, already distinct ([associative.reqmts]), so no two
    // collapse on the way in. Its count is the source map's count.
    if (const clang::ValueDecl *Source = rangeCopySourceMap(Container))
      if (std::optional<int64_t> Count = writtenKeyCount(Source))
        return SignedWindow{*Count, *Count, std::vector<int64_t>{*Count}};
  }

  // A map this body did not start empty — a PARAMETER above all — has a
  // count no construction states. But a `m[k] = v` before the read still
  // proves a LOWER BOUND on it: [map.access] gives `operator[]` the
  // effect of inserting a value_type at a key that is absent, so after
  // the assignment the key is present ([associative.reqmts] admits at
  // most one element per key, and at least this one is there). N
  // distinct literal keys written therefore put the count at N or more,
  // whatever the map held on entry.
  //
  // Only a LOWER bound: the map may have arrived holding any number of
  // other elements, so nothing caps it. A8.xfer.set's own
  // `m["b"] = Age{20}; m.size()` over a `std::map<std::string, Age>&`
  // parameter is exactly that shape, and [1, inf) is what the program
  // proves there — not the {1} the fixture's prose assumes from a map it
  // never states the entry contents of.
  int64_t WrittenFloor = 0;
  if (!IsCount && Body) {
    if (std::optional<std::vector<std::string>> Keys = literalKeysOfLocalMap(
            *Body, *Container, UseLoc, Context.getSourceManager())) {
      std::vector<std::string> Distinct = *Keys;
      std::sort(Distinct.begin(), Distinct.end());
      Distinct.erase(std::unique(Distinct.begin(), Distinct.end()),
                     Distinct.end());
      WrittenFloor = static_cast<int64_t>(Distinct.size());
    }
  }

  // `m.count(k)` on a UNIQUE-key container is 0 or 1, exactly:
  // [associative.reqmts] admits at most one element with a given key, so
  // no more than one can compare equal to k. That is a two-point set,
  // not a hull — and a `count(k) > 0` guard over it then pins {1}
  // through the ordinary comparison table below.
  SignedWindow Window{0, std::numeric_limits<int64_t>::max()};
  bool SeededExactly = false;
  if (IsCount &&
      isUniqueKeyMapType(Call->getImplicitObjectArgument()->getType())) {
    Window = SignedWindow{0, 1, std::vector<int64_t>{0, 1}};
    SeededExactly = true;
    // A `count(x)` whose LAST reachable mutation on the same container
    // is `Container.insert(x)` at the SAME unmodified x reads exactly
    // the postcondition [set.modifiers] gives insert: an element
    // equivalent to x is present, and [associative.reqmts]'s uniqueness
    // caps it at one — so the count is exactly {1}, tighter than the
    // bare {0, 1} the type alone states.
    if (Body && Call->getNumArgs() == 1 &&
        lastMutationIsInsertOfKey(*Body, *Container, *Call->getArg(0),
                                  UseLoc, Context))
      return SignedWindow{1, 1, std::vector<int64_t>{1}};
  }
  const SignedWindow Seed = Window;
  // The keys the statements above proved present lift the floor off zero.
  // A window a WRITE moved is a derived one, so it flows rather than
  // declining below, the same way a guard-narrowed one does.
  if (WrittenFloor > 0)
    Window.Lo = std::max(Window.Lo, WrittenFloor);

  foldGuards(EnclosingConditions,
             [&](const clang::Expr *Cond) {
               return isSameCountRead(Cond, Container);
             },
             Window);

  // `!m.empty()` — the portable non-emptiness guard, which names no
  // literal and so is invisible to the comparison table.
  // [container.reqmts] gives `c.empty()` the value `c.begin() ==
  // c.end()`, true exactly at length 0, so its negation proves length
  // >= 1. Only a SIZE read is bounded by it: emptiness says the map has
  // some element, never that it has THIS key.
  if (!IsCount) {
    std::function<void(const clang::Expr *)> foldEmptiness =
        [&](const clang::Expr *Cond) {
          const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
          if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
              Bin && Bin->getOpcode() == clang::BO_LAnd) {
            foldEmptiness(Bin->getLHS());
            foldEmptiness(Bin->getRHS());
            return;
          }
          const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
          if (!Not || Not->getOpcode() != clang::UO_LNot)
            return;
          if (emptyCallTarget(Not->getSubExpr()) == Container)
            Window.Lo = std::max(Window.Lo, static_cast<int64_t>(1));
        };
    for (const GuardFact &Fact : EnclosingConditions)
      if (Fact.Truth && Fact.Cond)
        foldEmptiness(Fact.Cond);
  }

  // A `size()` no guard touched is size_type's whole non-negative range —
  // [container.reqmts] (containers.tex line 554) gives `c.size()` the
  // value `distance(c.begin(), c.end())`, which says how the count is
  // obtained and never how large it is. That seed proves nothing about
  // the container this program built, so serving it lets a declared sink
  // refute a count the statements may well have pinned. The same rule the
  // mapped-value and set-element readers already hold: an untouched seed
  // declines rather than flowing. A `count` on a unique-key container is
  // exempt — its {0, 1} is a derived set, not a type range.
  if (!SeededExactly && Window.Lo == Seed.Lo && Window.Hi == Seed.Hi)
    return std::nullopt;
  if (Window.Lo > Window.Hi)
    return std::nullopt;
  // An Exact scatter the guards narrowed to a sub-range must drop the
  // members the narrowing excluded, or the set names values the guard
  // disproved.
  if (Window.Exact) {
    std::vector<int64_t> Kept;
    for (int64_t Member : *Window.Exact)
      if (Member >= Window.Lo && Member <= Window.Hi)
        Kept.push_back(Member);
    if (Kept.empty())
      return std::nullopt;
    Window.Exact = std::move(Kept);
  }
  return Window;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
