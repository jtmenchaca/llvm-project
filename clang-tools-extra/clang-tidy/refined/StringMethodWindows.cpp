#include "StringMethodWindows.h"
#include "DeclNames.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when Record is std::basic_string<char> -- the same recognizer
/// StringIndexBounds.cpp's stdStringElementSort narrows to plain
/// std::string for; this unit does not read char8_t/u8string (substr
/// and find's own windows do not depend on the element sort the way
/// str.1's alphabet ruling does, but a second element sort is simply
/// not exercised by this unit's own fixture rows, so it stays narrow
/// rather than claiming untested coverage).
bool isStdString(const clang::CXXRecordDecl *Record) {
  if (!Record || !Record->isInStdNamespace() ||
      Record->getName() != "basic_string")
    return false;
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization)
    return false;
  const clang::TemplateArgumentList &Args = Specialization->getTemplateArgs();
  return Args.size() > 0 && Args[0].getKind() == clang::TemplateArgument::Type &&
         Args[0].getAsType().getCanonicalType()->isCharType();
}

/// Peels a local VarDecl's own initializer down to the StringLiteral it
/// constructs from -- the same shape StringIndexBounds.cpp's
/// literalInitializer and StringSets.cpp's own copy both read,
/// duplicated a third time here for the same reason StringSets.cpp
/// states (this unit does not depend on either file).
const clang::StringLiteral *literalInitializer(const clang::Expr *Receiver) {
  Receiver = Receiver->IgnoreParenImpCasts();

  // A std::string built right where it is used -- `std::string("AB").size()`
  // -- names its own literal with no variable in between. Measured
  // (`pnpm cpp:ast:dump ... A3.xfer.length.cpp`, emoji_size_outside): the
  // receiver arrives as MaterializeTemporaryExpr > CXXFunctionalCastExpr >
  // CXXBindTemporaryExpr > CXXConstructExpr > the StringLiteral, so the
  // three temporary/cast wrappers come off before the CXXConstructExpr
  // read below. Without this the receiver falls to the DeclRefExpr read
  // and declines, even though its bytes are fully known.
  if (const auto *Materialize =
          clang::dyn_cast<clang::MaterializeTemporaryExpr>(Receiver))
    Receiver = Materialize->getSubExpr()->IgnoreParenImpCasts();
  if (const auto *FunctionalCast =
          clang::dyn_cast<clang::CXXFunctionalCastExpr>(Receiver))
    Receiver = FunctionalCast->getSubExpr()->IgnoreParenImpCasts();
  if (const auto *Bind =
          clang::dyn_cast<clang::CXXBindTemporaryExpr>(Receiver))
    Receiver = Bind->getSubExpr()->IgnoreParenImpCasts();
  if (const auto *Temporary =
          clang::dyn_cast<clang::CXXConstructExpr>(Receiver)) {
    if (Temporary->getNumArgs() != 1)
      return nullptr;
    return clang::dyn_cast<clang::StringLiteral>(
        Temporary->getArg(0)->IgnoreParenImpCasts());
  }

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

/// A call argument read as a compile-time-constant, non-negative index
/// -- WindowNarrowing.h's integerLiteralValue narrowed to the
/// non-negative case every size_type position needs (size_type is
/// unsigned; a negative literal argument is never this call's own
/// well-formed usage).
///
/// An OMITTED argument is read through to the parameter's own default
/// expression ([dcl.fct.default]) first. Measured (`pnpm cpp:ast:dump
/// ... A3.xfer.search.cpp`, find_literal_inside): `s.find("z")` arrives
/// with TWO arguments -- the needle, and a CXXDefaultArgExpr >
/// ImplicitCastExpr <IntegralCast> > IntegerLiteral 0 for the `pos`
/// position [string.find] declares as `size_type pos = 0`.
/// integerLiteralValue's own IgnoreParenImpCasts does not strip a
/// CXXDefaultArgExpr, so without this read every defaulted-pos find call
/// declined its exact answer and fell to the position-or-npos hull --
/// the same peel CallResultWindow.cpp already states for its own
/// defaulted-argument position.
std::optional<int64_t> constantSizeArg(const clang::Expr *E) {
  if (const auto *DefaultArg = clang::dyn_cast<clang::CXXDefaultArgExpr>(
          E->IgnoreParenImpCasts()))
    E = DefaultArg->getExpr();
  std::optional<int64_t> V = integerLiteralValue(E);
  if (V && *V >= 0)
    return V;
  return std::nullopt;
}

/// One recognized `receiver.substr(pos, n)` call on a literal-
/// initialized receiver with a literal `pos` (n may be defaulted, read
/// as std::string::npos -- see the caller, which treats "no second
/// argument" as an unbounded n the same way the standard's own default
/// argument does).
struct SubstrFound {
  const clang::CXXMemberCallExpr *Call;
  const clang::StringLiteral *Receiver;
  int64_t Pos;
  std::optional<int64_t> N;
};

/// One recognized find-family call on a literal-initialized receiver
/// with a literal needle (a StringLiteral, or a single char literal) and
/// a literal (or defaulted) pos.
struct FindFound {
  const clang::CXXMemberCallExpr *Call;
  const clang::StringLiteral *Receiver;
  llvm::StringRef MethodName;
  std::string Needle;
  int64_t Pos;
};

/// One recognized `.size()` call on a literal-initialized receiver —
/// [string.capacity]'s own size() returns the character count exactly,
/// the SAME literal-receiver reading substr/find already take, extended
/// to this one more [string.classes] member (Hover recording only; the
/// judgment-facing derivation is stringMethodResultWindow below, which
/// covers this arm PLUS the non-literal-receiver case that arm alone
/// does not reach).
struct SizeFound {
  const clang::CXXMemberCallExpr *Call;
  const clang::StringLiteral *Receiver;
};

class StringMethodCollector
    : public clang::RecursiveASTVisitor<StringMethodCollector> {
public:
  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *Call) {
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    if (!Method || !isStdString(Method->getParent()))
      return true;
    const clang::StringLiteral *Receiver = literalInitializer(
        Call->getImplicitObjectArgument());
    if (!Receiver)
      return true;

    if (simpleName(Method) == "substr") {
      visitSubstr(Call, Receiver);
      return true;
    }
    if (simpleName(Method) == "size" && Call->getNumArgs() == 0) {
      Sizes.push_back({Call, Receiver});
      return true;
    }
    static const llvm::StringRef FindFamily[] = {
        "find",       "rfind",           "find_first_of",
        "find_last_of", "find_first_not_of", "find_last_not_of"};
    for (llvm::StringRef Name : FindFamily) {
      if (simpleName(Method) == Name) {
        visitFind(Call, Receiver, Name);
        break;
      }
    }
    return true;
  }

  std::vector<SubstrFound> Substrs;
  std::vector<FindFound> Finds;
  std::vector<SizeFound> Sizes;

private:
  void visitSubstr(clang::CXXMemberCallExpr *Call,
                    const clang::StringLiteral *Receiver) {
    int64_t Pos = 0;
    if (Call->getNumArgs() >= 1) {
      std::optional<int64_t> P = constantSizeArg(Call->getArg(0));
      if (!P)
        return; // a non-constant pos is outside this unit's recognized shapes
      Pos = *P;
    }
    std::optional<int64_t> N;
    if (Call->getNumArgs() >= 2) {
      N = constantSizeArg(Call->getArg(1));
      if (!N)
        return; // a non-constant n is outside this unit's recognized shapes
    }
    Substrs.push_back({Call, Receiver, Pos, N});
  }

  /// Reads Arg down to a literal needle's own bytes: a StringLiteral
  /// argument reads its full text; a single-char literal (`'x'`, the
  /// `find(charT c, ...)` overload) reads its one byte. Any other shape
  /// (a non-literal, a std::string argument) is outside this unit's
  /// recognized find shape.
  std::optional<std::string> literalNeedleText(const clang::Expr *Arg) {
    const clang::Expr *Peeled = Arg->IgnoreParenImpCasts();
    if (const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Peeled))
      return Literal->getString().str();
    if (const auto *CharLit =
            clang::dyn_cast<clang::CharacterLiteral>(Peeled))
      return std::string(1, static_cast<char>(CharLit->getValue()));
    // a std::string argument itself initialized from a literal --
    // find(const basic_string&, pos)'s own overload.
    if (const clang::StringLiteral *Nested = literalInitializer(Peeled))
      return Nested->getString().str();
    return std::nullopt;
  }

  void visitFind(clang::CXXMemberCallExpr *Call,
                 const clang::StringLiteral *Receiver, llvm::StringRef Name) {
    if (Call->getNumArgs() < 1)
      return;
    std::optional<std::string> Needle = literalNeedleText(Call->getArg(0));
    if (!Needle)
      return;
    int64_t Pos = 0; // overwritten below either from an explicit arg or the
                      // per-method default
    if (Call->getNumArgs() >= 2) {
      std::optional<int64_t> P = constantSizeArg(Call->getArg(1));
      if (!P)
        return; // a non-constant pos is outside this unit's recognized shapes
      Pos = *P;
    } else {
      // defaulted pos: find/find_first_of/find_first_not_of start at 0;
      // rfind/find_last_of/find_last_not_of start at npos (searched from
      // the end) -- represented here as the receiver's own length (the
      // effective start position for a backward search over a literal
      // receiver is never past its own last byte).
      bool Backward = Name == "rfind" || Name == "find_last_of" ||
                       Name == "find_last_not_of";
      Pos = Backward ? static_cast<int64_t>(Receiver->getLength()) : 0;
    }
    Finds.push_back({Call, Receiver, Name, *Needle, Pos});
  }
};

/// The byte sequence a literal StringLiteral spells, per str.1's byte
/// alphabet -- StringLiteral::getCodeUnit at every position, the same
/// read StringIndexBounds.cpp's Path 3 and StringSets.cpp's
/// byteTupleWireOf both take.
std::string literalBytes(const clang::StringLiteral &Literal) {
  std::string Bytes;
  for (unsigned I = 0; I < Literal.getLength(); ++I)
    Bytes.push_back(static_cast<char>(Literal.getCodeUnit(I)));
  return Bytes;
}

/// One direct byte-sequence search, computing exactly what the
/// corresponding std::string member would over two literal operands --
/// [string.find]'s own \effects clauses all reduce F to a
/// basic_string_view search, which the standard library implements as a
/// forward/backward substring/single-byte scan; this is that scan,
/// performed locally rather than asked of any kernel (both operands are
/// already fully known).
std::optional<size_t> findResult(llvm::StringRef Name, llvm::StringRef Hay,
                                  llvm::StringRef Needle, int64_t Pos) {
  size_t StartPos = Pos < 0 ? 0 : static_cast<size_t>(Pos);
  if (Name == "find") {
    size_t R = Hay.find(Needle, StartPos);
    return R == llvm::StringRef::npos ? std::nullopt : std::optional<size_t>(R);
  }
  if (Name == "rfind") {
    // std::string::rfind(needle, pos) semantics: llvm::StringRef's
    // substring rfind carries no start position, so compute through
    // std::string, whose rfind is exactly [string.find]'s own.
    size_t From = std::min(StartPos, Hay.size());
    size_t R = Hay.str().rfind(Needle.str(), From);
    return R == std::string::npos ? std::nullopt : std::optional<size_t>(R);
  }
  if (Hay.empty())
    return std::nullopt;
  bool Last = Name.starts_with("find_last");
  bool NotOf = Name.ends_with("not_of");
  size_t LastStart = std::min(StartPos, Hay.size() - 1);
  for (size_t Step = 0; Step < Hay.size(); ++Step) {
    if (Last && Step > LastStart)
      break;
    size_t Idx = Last ? (LastStart - Step) : (StartPos + Step);
    if (!Last && Idx >= Hay.size())
      break;
    bool In = Needle.find(Hay[Idx]) != llvm::StringRef::npos;
    if (In != NotOf)
      return Idx;
  }
  return std::nullopt;
}

// ── std::toupper/std::tolower: a per-TU locale premise ─────────────────

/// The NamedDecl a CallExpr's callee expression was FOUND through --
/// DeclRefExpr::getFoundDecl(), reached by peeling the callee expr's own
/// ImplicitCastExpr wrapping (FunctionToPointerDecay, measured present
/// on every call site in this file's own AST dumps) down to the
/// DeclRefExpr underneath. This is DELIBERATELY DIFFERENT from
/// CallExpr::getCalleeDecl() (== getCallee()->getReferencedDeclOfCallee()
/// == DeclRefExpr::getDecl()): getDecl() returns the UNDERLYING target a
/// using-declaration shadows, which for `std::toupper` is measured
/// (`pnpm cpp:ast:dump ... probe-toupper.cpp toupper`) to be the C
/// library's OWN FunctionDecl at /usr/include/_ctype.h:303 -- GLOBAL
/// namespace, `isInStdNamespace()` false -- while getFoundDecl() returns
/// the UsingShadowDecl libc++'s `using ::toupper;` (cctype:126) installs
/// INSIDE std, whose own getDeclContext() IS std. A qualified call
/// (`std::toupper(...)`) always goes through this shadow; an unqualified
/// call to the raw C function would not, so reading getFoundDecl() here
/// is also the correct way to require the qualified spelling.
const clang::NamedDecl *calleeFoundDecl(const clang::CallExpr *Call) {
  const clang::Expr *Callee = Call->getCallee()->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Callee);
  return Ref ? Ref->getFoundDecl() : nullptr;
}

/// True when Found is a UsingShadowDecl installed inside std (libc++'s
/// `using ::toupper;`/`using ::setlocale;` shape) OR a NamedDecl that is
/// itself directly in std (no shadow at all -- the shape regex_match/
/// format both take, measured with no UsingShadow annotation in their
/// own AST dumps). Checked on the SHADOW's own DeclContext when Found is
/// a shadow (never on its target -- the target's own namespace is a
/// libc++-implementation-detail fact this unit does not read), or on
/// Found directly otherwise.
bool foundThroughStd(const clang::NamedDecl *Found) {
  if (!Found)
    return false;
  if (const auto *Shadow = clang::dyn_cast<clang::UsingShadowDecl>(Found))
    return Shadow->isInStdNamespace();
  return Found->isInStdNamespace();
}

/// True when Call is a qualified `std::toupper(c)`/`std::tolower(c)`
/// call ([cctype.syn]) -- the C-inherited free function taking an `int`
/// and reading the CURRENT locale, never the locale-FACET member
/// `ctype<charT>::toupper`/`tolower` (a distinct, explicitly-imbued-locale
/// surface this unit does not read). Reads calleeFoundDecl/
/// foundThroughStd (see their own comments) rather than
/// Callee->isInStdNamespace(), which is FALSE for toupper/tolower's own
/// resolved target (the global-namespace C function) even though the
/// call is spelled `std::toupper` -- measured, not assumed.
std::optional<bool> stdCctypeCaseFunctionIsUpper(const clang::CallExpr *Call) {
  const clang::NamedDecl *Found = calleeFoundDecl(Call);
  if (!foundThroughStd(Found))
    return std::nullopt;
  if (simpleName(Found) == "toupper")
    return true;
  if (simpleName(Found) == "tolower")
    return false;
  return std::nullopt;
}

/// True when Callee names `std::locale::global` ([locale.global]) --
/// a static MEMBER function (global()'s own DeclContext is the
/// CXXRecordDecl `locale`, not a namespace), so this reads
/// isInStdNamespace() off the METHOD's own enclosing RECORD rather than
/// a NamespaceDecl at all -- CXXRecordDecl::isInStdNamespace() already
/// correctly walks through libc++'s `std::__1` inline namespace (this
/// file's own isStdString/basic_string check already relies on exactly
/// this) and locale::global is a genuine member function with no
/// using-shadow indirection (measured, `pnpm cpp:ast:dump ...
/// install_a_named_locale`: the DeclRefExpr names the CXXMethod
/// directly, no UsingShadow annotation), so no separate
/// getFoundDecl()/UsingShadowDecl read is needed here the way toupper/
/// setlocale need.
bool namesLocaleGlobal(const clang::FunctionDecl *Callee) {
  if (!Callee || simpleName(Callee) != "global")
    return false;
  const auto *Method = clang::dyn_cast<clang::CXXMethodDecl>(Callee);
  if (!Method)
    return false;
  const clang::CXXRecordDecl *Record = Method->getParent();
  return Record && Record->isInStdNamespace() && Record->getName() == "locale";
}

/// True when Call is a `::setlocale`/`std::setlocale` call --
/// [locale.global]'s own \effects clause states locale::global itself
/// calls `setlocale`, so a direct call to setlocale is the SAME
/// premise-refusing action taken through its own lower-level name.
/// `std::setlocale` is `<clocale>`'s own using-declaration re-export of
/// the SAME global C function toupper/tolower's own shape takes
/// (measured by direct analogy to the toupper probe -- both are
/// `<c++/v1/c...>` headers doing `using ::name;` inside std), so this
/// reads calleeFoundDecl/foundThroughStd for the std::setlocale spelling
/// the same way stdCctypeCaseFunctionIsUpper does, alongside the
/// unqualified ::setlocale spelling (Callee's own DeclContext IS the
/// translation unit directly for that call, no shadow involved).
bool namesSetlocale(const clang::CallExpr *Call,
                    const clang::FunctionDecl *Callee) {
  if (!Callee || simpleName(Callee) != "setlocale")
    return false;
  if (Callee->getDeclContext()->isTranslationUnit())
    return true; // the unqualified ::setlocale spelling from <locale.h>
  return foundThroughStd(calleeFoundDecl(Call)); // the std::setlocale spelling
}

/// One recognized `std::toupper(c)`/`std::tolower(c)` call.
struct CaseCallFound {
  const clang::CallExpr *Call;
  bool ToUpper; // true: toupper. false: tolower.
  const clang::Expr *Argument;
};

class CaseCallCollector : public clang::RecursiveASTVisitor<CaseCallCollector> {
public:
  bool VisitCallExpr(clang::CallExpr *Call) {
    if (std::optional<bool> IsUpper = stdCctypeCaseFunctionIsUpper(Call)) {
      if (Call->getNumArgs() == 1)
        Found.push_back({Call, *IsUpper, Call->getArg(0)});
      return true;
    }
    const auto *Callee =
        clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
    if (namesLocaleGlobal(Callee) || namesSetlocale(Call, Callee))
      PremiseRefusingCall = Call;
    return true;
  }

  std::vector<CaseCallFound> Found;
  const clang::CallExpr *PremiseRefusingCall = nullptr;
};

/// The int/char literal value E spells, reading BOTH shapes
/// `std::toupper`/`std::tolower`'s own call sites take: a plain integer
/// literal (`std::toupper(65)`), or a character literal
/// (`std::toupper('a')`, implicitly converted to `int` for the call --
/// WindowNarrowing.h's own integerLiteralValue only reads
/// clang::IntegerLiteral, never clang::CharacterLiteral, so this unit
/// reads the second shape itself rather than widen that shared reader's
/// own scope).
std::optional<int64_t> literalCaseArgumentValue(const clang::Expr *E) {
  if (std::optional<int64_t> IntLiteral = integerLiteralValue(E))
    return IntLiteral;
  const auto *CharLit =
      clang::dyn_cast<clang::CharacterLiteral>(E->IgnoreParenImpCasts());
  if (!CharLit)
    return std::nullopt;
  return static_cast<int64_t>(CharLit->getValue());
}

/// The exact byte toupper/tolower maps Byte to, per the C locale's own
/// case map read off the basic execution character set
/// (n1256.txt:1130-1144, "the 26 uppercase letters of the Latin
/// alphabet") -- ASCII A-Z/a-z. Outside that range: the argument is
/// "returned unchanged" per both [7.4.2.1]/[7.4.2.2]'s own \returns
/// clauses (n1256.txt:8065-8070, 8084-8089) -- identity.
int caseMappedByte(int Byte, bool ToUpper) {
  if (ToUpper && Byte >= 'a' && Byte <= 'z')
    return Byte - 0x20;
  if (!ToUpper && Byte >= 'A' && Byte <= 'Z')
    return Byte + 0x20;
  return Byte;
}

/// The case-mapped WINDOW caseMappedByte's own piecewise map produces
/// over [Lo, Hi] -- exact when [Lo, Hi] sits entirely inside one of the
/// three pieces the map splits the byte axis into (below the cased
/// range, inside it, above it), since the map is a fixed shift (or
/// identity) on each piece alone; str.1's own full byte window
/// ([0,255] or [-128,127]) otherwise, since a window straddling a case
/// boundary reaches all three pieces' own ranges and the map is not
/// affine across the whole window.
SignedWindow caseMappedWindow(SignedWindow Argument, bool ToUpper,
                              SignedWindow FullByteWindow) {
  int64_t CasedLo = ToUpper ? 'a' : 'A';
  int64_t CasedHi = ToUpper ? 'z' : 'Z';
  bool EntirelyOutside = Argument.Hi < CasedLo || Argument.Lo > CasedHi;
  bool EntirelyInside = Argument.Lo >= CasedLo && Argument.Hi <= CasedHi;
  if (EntirelyOutside)
    return Argument; // identity everywhere in this window
  if (EntirelyInside) {
    int64_t Shift = ToUpper ? -0x20 : 0x20;
    return SignedWindow{Argument.Lo + Shift, Argument.Hi + Shift};
  }
  return FullByteWindow; // straddles the boundary -- not affine across it
}

} // namespace

void checkStringMethodWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  StringMethodCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const SubstrFound &Found : Collector.Substrs) {
    int64_t Length = static_cast<int64_t>(Found.Receiver->getLength());
    if (Found.Pos > Length) {
      Report(Found.Call->getBeginLoc(),
             "out-of-bounds-string-index: constant substr position " +
                 std::to_string(Found.Pos) +
                 " is outside the literal receiver's constant length " +
                 std::to_string(Length) + " (a decided defect, not an "
                 "open question -- [string.substr]'s \\throws length_error "
                 "clause fires for pos > size(), and both are compile-time "
                 "constants)");
      continue;
    }
    // [string.substr]: return basic_string(*this, pos, n) --
    // [string.cons]'s substring constructor takes min(n, size() - pos).
    int64_t Available = Length - Found.Pos;
    int64_t ResultLength =
        Found.N ? std::min(*Found.N, Available) : Available;
    recordRefinedWindow(Found.Call->getSourceRange(),
                        SignedWindow{0, ResultLength}, "std::string");
  }

  for (const SizeFound &Found : Collector.Sizes) {
    int64_t Length = static_cast<int64_t>(Found.Receiver->getLength());
    recordRefinedWindow(Found.Call->getSourceRange(),
                        SignedWindow{Length, Length}, "std::string::size_type");
  }

  for (const FindFound &Found : Collector.Finds) {
    std::string Hay = literalBytes(*Found.Receiver);
    std::optional<size_t> Result =
        findResult(Found.MethodName, Hay, Found.Needle, Found.Pos);
    if (!Result) {
      // npos -- size_type(-1), the maximum representable size_type value.
      // SignedWindow is a signed int64 pair with no room for an unsigned
      // sentinel this large; the exact fact is stated in the recorded
      // Sort text instead of a numeric window, mirroring the way
      // RefinedWindow's own Sort field already carries a naming fact
      // ("char" vs "char8_t") beside the numeric Window.
      recordRefinedWindow(Found.Call->getSourceRange(), SignedWindow{-1, -1},
                          "std::string::npos");
      continue;
    }
    int64_t Value = static_cast<int64_t>(*Result);
    recordRefinedWindow(Found.Call->getSourceRange(), SignedWindow{Value, Value},
                        "std::string::size_type");
  }
}

void checkToupperTolowerPremise(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  CaseCallCollector Collector;
  Collector.TraverseStmt(Function->getBody());
  if (Collector.Found.empty())
    return;

  // The premise is TU-wide ([locale.global]'s own \remarks: "No library
  // function other than locale::global() affects the value returned by
  // locale()") -- a call anywhere in the TU, not just this function,
  // refuses it for every toupper/tolower call in the TU. This walk reads
  // the WHOLE TranslationUnitDecl's body rather than only Function's own
  // (mirroring checkBandPremises' own TU-wide compiler-flag read, here
  // generalized to a runtime call search) -- a call made from a sibling
  // function still refuses the premise, since this is a static AST
  // recognition, not a call-graph reachability analysis; a call the walk
  // finds ANYWHERE in the TU is read as reachable before program exit,
  // the same "no invention past what's provably absent" posture every
  // other refined/ premise read takes.
  CaseCallCollector TUCollector;
  TUCollector.TraverseDecl(Function->getASTContext().getTranslationUnitDecl());

  for (const CaseCallFound &Found : Collector.Found) {
    if (TUCollector.PremiseRefusingCall) {
      const auto *RefusingCallee = clang::dyn_cast_or_null<clang::FunctionDecl>(
          TUCollector.PremiseRefusingCall->getCalleeDecl());
      // getQualifiedNameAsString spells "std::locale::global" for the
      // method (the qualified spelling the coordinator's own ruling
      // names), or plain "setlocale"/"std::setlocale" for the C
      // library free function -- namesLocaleGlobal/namesSetlocale
      // already narrowed which of the two RefusingCallee names.
      std::string CalleeName = RefusingCallee
                                     ? RefusingCallee->getQualifiedNameAsString()
                                     : "std::locale::global";
      Report(Found.Call->getBeginLoc(),
             "undetermined: locale-premise-refused (" + CalleeName +
                 " called)");
      continue;
    }

    // the C locale premise holds -- derive exactly.
    if (std::optional<int64_t> Literal = literalCaseArgumentValue(Found.Argument)) {
      int64_t Mapped = caseMappedByte(static_cast<int>(*Literal), Found.ToUpper);
      recordRefinedWindow(Found.Call->getSourceRange(),
                          SignedWindow{Mapped, Mapped}, "int");
      continue;
    }

    if (const clang::ParmVarDecl *Param = signedParam(Found.Argument)) {
      if (std::optional<SignedWindow> ArgumentWindow =
              signedIntegerWindow(Function->getASTContext(), Param->getType())) {
        SignedWindow FullByteWindow =
            Function->getASTContext().getLangOpts().CharIsSigned
                ? SignedWindow{-128, 127}
                : SignedWindow{0, 255};
        SignedWindow Mapped = caseMappedWindow(*ArgumentWindow, Found.ToUpper,
                                               FullByteWindow);
        recordRefinedWindow(Found.Call->getSourceRange(), Mapped, "int");
      }
    }
    // any other argument shape (a call result, a compound expression):
    // outside this unit's recognized derivation shapes -- no window
    // recorded, no diagnostic (the same silent-decline posture
    // StringMethodCollector's own non-constant substr/find args take).
  }
}

namespace {

/// literalNeedleText's free-function twin -- StringMethodCollector::
/// literalNeedleText's own three-branch read (a StringLiteral argument's
/// full text; a single-char literal's one byte; a std::string argument
/// itself literal-initialized), duplicated here rather than exposed as a
/// public member, since stringMethodResultWindow below needs it at
/// namespace scope and StringMethodCollector's own instance state
/// (Substrs/Finds/Sizes) is not otherwise needed here.
std::optional<std::string> needleTextOf(const clang::Expr *Arg) {
  const clang::Expr *Peeled = Arg->IgnoreParenImpCasts();
  if (const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Peeled))
    return Literal->getString().str();
  if (const auto *CharLit = clang::dyn_cast<clang::CharacterLiteral>(Peeled))
    return std::string(1, static_cast<char>(CharLit->getValue()));
  if (const clang::StringLiteral *Nested = literalInitializer(Peeled))
    return Nested->getString().str();
  return std::nullopt;
}

} // namespace

std::optional<SignedWindow>
stringMethodResultWindow(const clang::CXXMemberCallExpr *Call) {
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !isStdString(Method->getParent()))
    return std::nullopt;
  llvm::StringRef Name = simpleName(Method);

  if (Name == "size") {
    if (Call->getNumArgs() != 0)
      return std::nullopt;
    if (const clang::StringLiteral *Receiver =
            literalInitializer(Call->getImplicitObjectArgument())) {
      int64_t Length = static_cast<int64_t>(Receiver->getLength());
      return SignedWindow{Length, Length};
    }
    // Any other std::string receiver (a parameter, a non-literal local,
    // a field): size_type is unsigned, so the result is non-negative and
    // otherwise unbounded -- [string.capacity] states no other bound
    // absent a known receiver.
    return SignedWindow{0, std::numeric_limits<int64_t>::max()};
  }

  static const llvm::StringRef FindFamily[] = {
      "find",       "rfind",           "find_first_of",
      "find_last_of", "find_first_not_of", "find_last_not_of"};
  bool IsFindFamily = false;
  for (llvm::StringRef Candidate : FindFamily)
    IsFindFamily = IsFindFamily || Name == Candidate;
  if (!IsFindFamily)
    return std::nullopt;
  if (Call->getNumArgs() < 1)
    return std::nullopt;

  const clang::StringLiteral *Receiver =
      literalInitializer(Call->getImplicitObjectArgument());
  std::optional<std::string> Needle = needleTextOf(Call->getArg(0));
  std::optional<int64_t> Pos;
  if (Call->getNumArgs() >= 2) {
    Pos = constantSizeArg(Call->getArg(1));
  } else if (Receiver) {
    bool Backward = Name == "rfind" || Name == "find_last_of" ||
                    Name == "find_last_not_of";
    Pos = Backward ? static_cast<int64_t>(Receiver->getLength()) : 0;
  }

  if (Receiver && Needle && Pos) {
    std::string Hay = literalBytes(*Receiver);
    std::optional<size_t> Result = findResult(Name, Hay, *Needle, *Pos);
    if (!Result)
      return SignedWindow{-1, -1}; // npos, folded to this window's sentinel
    int64_t Value = static_cast<int64_t>(*Result);
    return SignedWindow{Value, Value};
  }
  // Any other receiver/needle/pos shape: every find-family result is
  // either a non-negative position or the npos sentinel (folded to -1
  // the same way the exact-literal arm above states it) -- no tighter
  // bound is provable without all three operands literal.
  return SignedWindow{-1, std::numeric_limits<int64_t>::max()};
}

} // namespace clang::tidy::refined
