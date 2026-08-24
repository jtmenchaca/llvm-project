//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "StringIndexBounds.h"
#include "DeclNames.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/LangOptions.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// The element sort a recognized basic_string specialization stores,
/// or nothing when the template argument is neither `char` nor
/// `char8_t` — the two element sorts cpp-pins.md str.1 rules (plain
/// `char`'s per-target signedness window; `char8_t`'s pinned [0,255]
/// UTF-8-code-unit window). u16string/u32string/wstring's element
/// sorts are outside str.1's ruling and this recognizer declines them.
enum class StringElementSort { Char, Char8 };

/// Recognizes Record as std::basic_string<char> or
/// std::basic_string<char8_t> and names which element sort it carries,
/// or nothing for any other specialization (u16string/u32string/
/// wstring, or a non-basic_string record entirely).
std::optional<StringElementSort>
stdStringElementSort(const clang::CXXRecordDecl *Record) {
  if (!Record || !Record->isInStdNamespace())
    return std::nullopt;
  if (Record->getName() != "basic_string")
    return std::nullopt;
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization)
    return std::nullopt;
  const clang::TemplateArgumentList &Args =
      Specialization->getTemplateArgs();
  if (Args.size() == 0 || Args[0].getKind() != clang::TemplateArgument::Type)
    return std::nullopt;
  clang::QualType ElementType = Args[0].getAsType().getCanonicalType();
  // isCharType() covers exactly Char_U/UChar/Char_S/SChar (clang's own
  // Type::isCharType, lib/AST/Type.cpp) — char16_t/char32_t/wchar_t are
  // each a distinct BuiltinType::Kind it does not include, and
  // isChar8Type() is its own separate predicate (char8_t is not one of
  // the four isCharType() kinds), so the two checks together admit
  // exactly {char, char8_t} and nothing else.
  if (ElementType->isCharType())
    return StringElementSort::Char;
  if (ElementType->isChar8Type())
    return StringElementSort::Char8;
  return std::nullopt;
}

/// True when Record is std::basic_string<char> or
/// std::basic_string<char8_t> — the two element sorts str.1 rules.
bool isStdStringRecord(const clang::CXXRecordDecl *Record) {
  return stdStringElementSort(Record).has_value();
}

/// The per-target half of str.1's `char` element window: `char`'s
/// underlying type is an implementation-defined choice of `signed
/// char` or `unsigned char` ([basic.fundamental],
/// specifications/cpp/source/basic.tex:5565-5567 — "Type char is a
/// distinct type that has an implementation-defined... choice of
/// 'signed char' or 'unsigned char' as its underlying type"), read at
/// check time off LangOptions::CharIsSigned rather than assumed either
/// way — the same per-target-premise shape FloatPremise.cpp's
/// targetIsIEEEBinary64 takes for fp.1's is_iec559. CharIsSigned is
/// the exact field the frontend itself keys this choice on
/// (clang/lib/AST/ASTContext.cpp:1295 picks SignedCharTy/UnsignedCharTy
/// for `char`'s builtin type from this same flag). char8_t is NOT
/// this function's concern — its underlying type is fixed to `unsigned
/// char` with no implementation latitude (basic.tex:5593-5597), so a
/// char8_t element's window is always [0,255] unconditionally; see
/// charElementWindow below.
SignedWindow charSignednessWindow(const clang::ASTContext &Context) {
  if (Context.getLangOpts().CharIsSigned)
    return SignedWindow{-128, 127};
  return SignedWindow{0, 255};
}

/// The element window for Sort — charSignednessWindow's per-target read
/// for `char`, or the pinned [0,255] UTF-8-code-unit window str.1
/// states unconditionally for `char8_t` (its underlying type is FIXED
/// to unsigned char, no target premise to read).
SignedWindow elementWindow(const clang::ASTContext &Context,
                            StringElementSort Sort) {
  if (Sort == StringElementSort::Char8)
    return SignedWindow{0, 255};
  return charSignednessWindow(Context);
}

/// The element sort's own name, for RefinedWindow::Sort — matches the
/// vocabulary indexed_char/u8_literal_length's designed rows name
/// ("char" / "char8_t").
llvm::StringRef elementSortName(StringElementSort Sort) {
  return Sort == StringElementSort::Char8 ? "char8_t" : "char";
}

/// One recognized std::string element access: `s[i]` (operator[]) or
/// `s.at(i)`, alongside its receiver (`s`), index operand, and the
/// element sort the receiver's own specialization carries (`char` or
/// `char8_t` — str.1's two ruled element sorts).
struct StringAccess {
  const clang::Expr *AccessExpr;
  const clang::Expr *Receiver;
  const clang::Expr *IndexExpr;
  StringElementSort Sort;
};

/// Recognizes E as a std::string element access, or nothing. operator[]
/// on a class type lowers to a CXXOperatorCallExpr (unlike
/// ArraySubscriptExpr, which is for built-in arrays/pointers);
/// `.at(...)` lowers to a CXXMemberCallExpr naming a method called "at".
std::optional<StringAccess> recognizeStringAccess(const clang::Expr *E) {
  if (const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
    if (OpCall->getOperator() != clang::OO_Subscript ||
        OpCall->getNumArgs() != 2)
      return std::nullopt;
    const auto *Method =
        clang::dyn_cast_or_null<clang::CXXMethodDecl>(OpCall->getCalleeDecl());
    if (!Method)
      return std::nullopt;
    std::optional<StringElementSort> Sort =
        stdStringElementSort(Method->getParent());
    if (!Sort)
      return std::nullopt;
    return StringAccess{OpCall, OpCall->getArg(0), OpCall->getArg(1), *Sort};
  }

  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(E)) {
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (!Method || simpleName(Method) != "at")
      return std::nullopt;
    std::optional<StringElementSort> Sort =
        stdStringElementSort(Method->getParent());
    if (!Sort)
      return std::nullopt;
    if (MemberCall->getNumArgs() != 1)
      return std::nullopt;
    return StringAccess{MemberCall, MemberCall->getImplicitObjectArgument(),
                         MemberCall->getArg(0), *Sort};
  }

  return std::nullopt;
}

/// True when E (after peeling casts/parens) is a call to `.size()` on
/// the SAME Decl Receiver names — the symbolic bound indexed_char's
/// guard puts on its index. Peeling uses IgnoreParenCasts (not
/// IgnoreParenImpCasts): indexed_char's own guard spells the bound as
/// `i < static_cast<int32_t>(s.size())`, an EXPLICIT cast wrapping the
/// `.size()` call — IgnoreParenImpCasts only skips ImplicitCastExpr, so
/// it stops at the CXXStaticCastExpr node and never reaches the
/// CXXMemberCallExpr underneath. IgnoreParenCasts skips CastExpr
/// generally (implicit AND explicit), which peels through
/// static_cast/const_cast/reinterpret_cast/C-style-cast alike. "Same
/// Decl" (not source-range equality) is the same identity test
/// UseAfterMove.cpp's refToVar uses for "the same local": both the
/// access's receiver and the size() call's own receiver must be
/// DeclRefExprs naming one ValueDecl. Unlike a fixed-size array's
/// compile-time constant bound (GuardedIndex.cpp's arrayIndexWindow), a
/// parameter string's length is not a number the walk can read;
/// recognizing the guard's own .size() call as the bound needs no
/// numeric value, because the bound IS the string's own length by
/// construction.
bool namesReceiverSizeCall(const clang::Expr *E, const clang::Expr *Receiver) {
  const auto *ReceiverRef = clang::dyn_cast<clang::DeclRefExpr>(
      Receiver->IgnoreParenCasts());
  if (!ReceiverRef)
    return false;

  E = E->IgnoreParenCasts();
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(E);
  if (!Call)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "size" ||
      !isStdStringRecord(Method->getParent()))
    return false;
  const auto *CallReceiverRef = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getImplicitObjectArgument()->IgnoreParenCasts());
  return CallReceiverRef && CallReceiverRef->getDecl() == ReceiverRef->getDecl();
}

/// True when Cond, read as a THEN-branch proof for Index, establishes
/// BOTH `Index >= 0` and `Index < Receiver.size()` — read across `&&`
/// the same way WindowNarrowing.h's narrowWindowByCondition composes
/// literal bounds, but for this one symbolic bound instead. A lone
/// `Index >= 0` or a bound against a different receiver's size() proves
/// nothing on its own (a partial proof answers nothing, mirroring
/// narrowWindowByCondition's own all-or-nothing leaf discipline).
bool provesWithinReceiverLength(const clang::Expr *Cond,
                                 const clang::ParmVarDecl *Index,
                                 const clang::Expr *Receiver,
                                 bool &HasNonNegative, bool &HasBelowLength) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    provesWithinReceiverLength(Bin->getLHS(), Index, Receiver, HasNonNegative,
                                HasBelowLength);
    provesWithinReceiverLength(Bin->getRHS(), Index, Receiver, HasNonNegative,
                                HasBelowLength);
    return HasNonNegative && HasBelowLength;
  }

  if (!Bin)
    return HasNonNegative && HasBelowLength;

  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();
  clang::BinaryOperatorKind Op = Bin->getOpcode();

  // `index >= 0` (or `0 <= index`) — the non-negative half of the proof.
  if (signedParam(LHS) == Index) {
    std::optional<int64_t> Literal = integerLiteralValue(RHS);
    if (Literal && *Literal == 0 &&
        (Op == clang::BO_GE || Op == clang::BO_GT))
      HasNonNegative = true;
    // `index < receiver.size()` — the below-length half of the proof.
    if (Op == clang::BO_LT && namesReceiverSizeCall(RHS, Receiver))
      HasBelowLength = true;
  } else if (signedParam(RHS) == Index) {
    std::optional<int64_t> Literal = integerLiteralValue(LHS);
    if (Literal && *Literal == 0 &&
        (Op == clang::BO_LE || Op == clang::BO_LT))
      HasNonNegative = true;
    if (Op == clang::BO_GT && namesReceiverSizeCall(LHS, Receiver))
      HasBelowLength = true;
  }

  return HasNonNegative && HasBelowLength;
}

/// Peels a local VarDecl's own initializer down to the StringLiteral it
/// constructs from — `const std::string s = "hello";` lowers to a
/// CXXConstructExpr (the converting constructor) whose one argument
/// (after IgnoreParenImpCasts) is the StringLiteral itself. Any other
/// initializer shape (a parameter's value, a call result, ...) is not a
/// compile-time-known length, so this returns nullptr for those, the
/// same "no invention past what the AST states" discipline
/// localConstantArray takes for a non-ConstantArrayType base.
const clang::StringLiteral *literalInitializer(const clang::Expr *Receiver) {
  Receiver = Receiver->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Receiver);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || !Var->getInit())
    return nullptr;

  const clang::Expr *Init = Var->getInit()->IgnoreParenImpCasts();
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
  if (!Construct || Construct->getNumArgs() != 1)
    return nullptr;
  return clang::dyn_cast<clang::StringLiteral>(
      Construct->getArg(0)->IgnoreParenImpCasts());
}

/// One collected access, alongside the enclosing then-branch conditions
/// active at its site — the same ActiveConditions tracking
/// GuardedIndex.cpp's IndexCollector uses.
struct Found {
  StringAccess Access;
  const clang::ParmVarDecl *Index;
  SignedWindow IndexWindow;
  std::vector<const clang::Expr *> EnclosingConditions;
};

class StringAccessCollector
    : public clang::RecursiveASTVisitor<StringAccessCollector> {
public:
  explicit StringAccessCollector(clang::ASTContext &Context)
      : Context(Context) {}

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

  bool VisitCXXOperatorCallExpr(clang::CXXOperatorCallExpr *E) {
    return visitCandidate(E);
  }

  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *E) {
    return visitCandidate(E);
  }

  std::vector<Found> Accesses;

  /// Accesses whose index is a compile-time INTEGER LITERAL rather
  /// than a ParmVarDecl (`s[0]`, u8_literal_length's own shape) — a
  /// distinct collected list from Accesses because the bounds proof
  /// this file's Found/visitCandidate shape carries (a ParmVarDecl's
  /// window, narrowed by guards) does not apply: a literal index's
  /// value is already known outright, so the question checkStringIndexBounds
  /// asks of it is not "is the window a subset of [0,size())" but "is
  /// this exact index within the literal receiver's exact length" —
  /// answered directly against the literal, with no window arithmetic.
  std::vector<StringAccess> LiteralIndexAccesses;

private:
  bool visitCandidate(clang::Expr *E) {
    std::optional<StringAccess> Access = recognizeStringAccess(E);
    if (!Access)
      return true;
    if (const clang::ParmVarDecl *Index = signedParam(Access->IndexExpr)) {
      std::optional<SignedWindow> IndexWindow =
          signedIntegerWindow(Context, Index->getType());
      if (IndexWindow)
        Accesses.push_back({*Access, Index, *IndexWindow, ActiveConditions});
      return true;
    }
    if (integerLiteralValue(Access->IndexExpr))
      LiteralIndexAccesses.push_back(*Access);
    return true;
  }

  clang::ASTContext &Context;
  std::vector<const clang::Expr *> ActiveConditions;
};

} // namespace

void checkStringIndexBounds(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  StringAccessCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const Found &Item : Collector.Accesses) {
    // Path 1: the receiver is a local initialized from a string literal
    // — the literal's own length is the exact valid window [0, N-1],
    // read the same way GuardedIndex.cpp reads a ConstantArrayType's
    // size, then narrowed by any enclosing guard exactly like
    // GuardedIndex's containment check.
    if (const clang::StringLiteral *Literal =
            literalInitializer(Item.Access.Receiver)) {
      SignedWindow Narrowed = Item.IndexWindow;
      for (const clang::Expr *Cond : Item.EnclosingConditions)
        narrowWindowByCondition(Cond, Item.Index, Narrowed);
      SignedWindow Valid{0, static_cast<int64_t>(Literal->getLength()) - 1};
      if (Narrowed.Lo >= Valid.Lo && Narrowed.Hi <= Valid.Hi) {
        recordRefinedWindow(Item.Index->getSourceRange(), Narrowed,
                            Item.Index->getType().getAsString());
        continue;
      }
    }

    // Path 2: an enclosing guard proves the index non-negative AND
    // below the SAME receiver's own .size() — a decided fit needing no
    // numeric length, since the bound IS the string's own length.
    bool ProvenByGuard = false;
    for (const clang::Expr *Cond : Item.EnclosingConditions) {
      bool HasNonNegative = false;
      bool HasBelowLength = false;
      if (provesWithinReceiverLength(Cond, Item.Index, Item.Access.Receiver,
                                      HasNonNegative, HasBelowLength)) {
        ProvenByGuard = true;
        break;
      }
    }
    if (ProvenByGuard) {
      // The bounds axis is settled (the guard proves the index inside
      // [0, size())) but the receiver is a parameter, so its CONTENTS
      // are not known — the access names a real element of the
      // string's own alphabet, str.1's ruling, at a position this walk
      // cannot read a specific value for. What IS determined is the
      // element's WINDOW: charSignednessWindow's per-target read
      // (char) or the pinned [0,255] (char8_t), recorded the same way
      // Path 1 records the index's own window once its proof succeeds.
      SignedWindow ElementWindow =
          elementWindow(Function->getASTContext(), Item.Access.Sort);
      recordRefinedWindow(Item.Access.AccessExpr->getSourceRange(),
                          ElementWindow, elementSortName(Item.Access.Sort).str());
      continue;
    }

    clang::SourceLocation Loc = Item.Access.AccessExpr->getBeginLoc();
    Report(Loc,
           "undetermined: out-of-bounds-string-index (the index's window "
           "is not provably a subset of the string's valid [0, size()) "
           "range)");
  }

  // Path 3: a compile-time INTEGER LITERAL index into a receiver
  // itself initialized from a string/u8string LITERAL — both the
  // position and the contents are known outright, so this shape is
  // FULLY DETERMINED one way or the other; there is no undetermined
  // outcome available to it, the same "determined or undetermined,
  // nothing else" discipline every other row in this unit already
  // follows. literalInitializer peels the receiver's own StringLiteral
  // (the same accessor Path 1 uses for its length bound).
  //
  // In range (0 <= index < length): the element read is exact rather
  // than a window — StringLiteral::getCodeUnit reads the code unit at
  // the literal index directly, no constant-evaluation fold through
  // operator[]/at() needed. u8_literal_length's `s[0]` on `const
  // std::u8string s = u8"hi";` is exactly this shape: index 0,
  // receiver "hi" (UTF-8, ASCII-range) -> code unit 'h' = 104,
  // recorded as the SINGLETON window [104,104] (str.1's char8_t
  // element sort is byte-identical to its code point here, since 'h'
  // is single-byte in UTF-8).
  //
  // Out of range (index < 0 or index >= length): the comparison
  // "is this constant index inside this constant length" is itself
  // fully decidable — nothing is left open the way a ParmVarDecl
  // index's unproven window is in Path 1/2 — so this reports a FIRE
  // through the same Report() path those undetermined rows use,
  // naming the exact index and length rather than "undetermined,"
  // since the verdict here is not an open question but a decided
  // defect: the access is provably outside the literal's own element
  // range.
  for (const StringAccess &Access : Collector.LiteralIndexAccesses) {
    const clang::StringLiteral *Literal = literalInitializer(Access.Receiver);
    if (!Literal)
      continue;
    std::optional<int64_t> Index = integerLiteralValue(Access.IndexExpr);
    if (!Index)
      continue;
    uint64_t Length = Literal->getLength();
    if (*Index < 0 || static_cast<uint64_t>(*Index) >= Length) {
      Report(Access.AccessExpr->getBeginLoc(),
             "out-of-bounds-string-index: constant index " +
                 std::to_string(*Index) +
                 " is outside the literal receiver's constant length " +
                 std::to_string(Length) + " (a decided defect, not an "
                 "open question — both the index and the receiver's "
                 "contents are compile-time constants)");
      continue;
    }
    int64_t CodeUnit =
        static_cast<int64_t>(Literal->getCodeUnit(static_cast<size_t>(*Index)));
    recordRefinedWindow(Access.AccessExpr->getSourceRange(),
                        SignedWindow{CodeUnit, CodeUnit},
                        elementSortName(Access.Sort).str());
  }
}

} // namespace clang::tidy::refined
