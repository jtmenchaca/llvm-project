#include "DeclaredJudgment/Pattern/Derive.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/MapRead.h"
#include "DeclaredJudgment/Pattern/Fill.h"
#include "DeclaredJudgment/Pattern/LengthGuards.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "DeclaredJudgment/Numeric/FloatTransfer.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
#include "WindowNarrowing.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/StmtCXX.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <charconv>
#include <cmath>
#include <functional>
#include <optional>
#include <string>
#include <system_error>
#include <variant>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// Declared here so the transfer readers above its definition can ask
/// whether an operand's own DECLARATION is what leaves it unbounded —
/// the one condition under which a reader states Σ* for it rather than
/// declining. Defined further down, beside the whole-value tail that
/// first used it.
const clang::Expr *bodilessStringSource(const clang::Expr *E);

/// One byte spelled as a regex atom that matches exactly it, escaped
/// where the regex syntax gives the byte a meaning of its own.
std::string literalByteAtom(char Byte) {
  std::string Atom;
  if (llvm::StringRef("\\^$.|?*+()[]{}").contains(Byte))
    Atom += '\\';
  Atom += Byte;
  return Atom;
}

/// A run of bytes spelled as a regex that matches exactly that run.
std::string literalTextGrammar(llvm::StringRef Text) {
  std::string Grammar;
  for (char Byte : Text)
    Grammar += literalByteAtom(Byte);
  return Grammar;
}

/// An image spelled as ONE regex atom, safe to place beside another atom
/// in a concatenation: an exact value becomes its own literal spelling,
/// a grammar is wrapped in a non-capturing group with its anchors taken
/// off (they describe that operand's own ends, not the composed
/// result's). A set-wire image has no regex text at all, so it composes
/// with nothing and the caller declines.
std::optional<std::string> grammarAtomOf(const StringImage &Image) {
  if (Image.ExactValue)
    return "(?:" + literalTextGrammar(*Image.ExactValue) + ")";
  if (!Image.GrammarSource)
    return std::nullopt;
  llvm::StringRef Bare(*Image.GrammarSource);
  Bare.consume_front("^");
  Bare.consume_back("$");
  return "(?:" + Bare.str() + ")";
}

/// The chrono conversion forms whose result text this reader knows
/// position by position, keyed by the whole format-string literal
/// ([time.format.spec], specifications/cpp/source/time.tex — `%F` is
/// equivalent to `%Y-%m-%d` and `%T` to `%H:%M:%S`). Each entry is the
/// per-position character class of the formatted result, so a slice of
/// the result has a grammar of its own. Only the four whole-literal
/// forms IsoDatetimeOutput.cpp already recognizes appear here; anything
/// else is left unread.
struct ChronoPositions {
  const char *Format;
  const char *Classes; // one class letter per result byte: 'd' digit, '-' literal
  const char *Literals; // the literal byte at each non-digit position
  /// The grammar of the WHOLE result, when the per-position table above
  /// does not state it. The four fixed-width forms leave this empty —
  /// their whole-result grammar is built from Classes/Literals, every
  /// position being either a digit or a fixed byte. `%Y` is the one form
  /// whose width is NOT fixed, so it carries its grammar written out.
  const char *WholeGrammar;
};

const ChronoPositions ChronoForms[] = {
    {"{:%F}", "dddd-dd-dd", "0000-00-00", ""},
    {"{:%T}", "dd:dd:dd", "00:00:00", ""},
    {"{:%FT%T}", "dddd-dd-ddTdd:dd:dd", "0000-00-00T00:00:00", ""},
    {"{:%FT%TZ}", "dddd-dd-ddTdd:dd:ddZ", "0000-00-00T00:00:00Z", ""},
    // %Y: "The year as a decimal number. If the result is less than four
    // digits, it is left-padded with 0 to four digits."
    // ([time.format.spec]'s own conversion-specifier table,
    // specifications/cpp/source/time.tex line 10807). The clause states a
    // MINIMUM width of four and no maximum, so the width is decided by
    // the year's own range rather than by the specifier: a
    // `std::chrono::year` holds [-32767, 32767] (time.tex:4610 states the
    // value is unspecified outside that range, and time.tex:4766/4777
    // give min()/max() as exactly those two), so the decimal spelling is
    // four or five digits, preceded by a '-' for a negative year.
    //
    // Written as a whole-result grammar because no per-position table can
    // state it — the sign is present or absent and the digit run varies,
    // which is precisely the difference between this form and the four
    // fixed-width ones above. This is the WIDEST true claim for an
    // unconstrained year argument; a year the caller has narrowed is
    // narrowed by the ordinary numeric path, not here.
    {"{:%Y}", "", "", "-?[0-9]{4,5}"},
};

/// The grammar of a chrono-formatted result TAKEN WHOLE — the form's
/// own written grammar when it carries one (`%Y`), otherwise the
/// per-position classes read end to end (a digit position becomes
/// [0-9], a literal byte spells itself, escaped where the regex syntax
/// gives it a meaning).
///
/// This is what lets `std::format("{:%F}", ymd)` state its own set
/// without a substr around it: the result is the ISO date grammar
/// whatever the argument's value, so a declared pattern that admits no
/// such text is refuted from the format call alone.
std::optional<std::string> chronoWholeGrammar(const ChronoPositions &Form) {
  llvm::StringRef Written(Form.WholeGrammar);
  if (!Written.empty())
    return Written.str();
  std::string Classes(Form.Classes);
  if (Classes.empty())
    return std::nullopt;
  std::string Grammar;
  for (size_t I = 0; I < Classes.size(); ++I) {
    if (Classes[I] == 'd') {
      Grammar += "[0-9]";
      continue;
    }
    char Literal = Form.Literals[I];
    if (llvm::StringRef("\\^$.|?*+()[]{}").contains(Literal))
      Grammar += '\\';
    Grammar += Literal;
  }
  return Grammar;
}

/// The grammar of the byte range [Pos, Pos+N) of a chrono-formatted
/// result whose per-position classes are known — a digit run becomes
/// [0-9]{k}, a literal byte is spelled as itself (escaped when the
/// regex syntax gives it a meaning). Returns nothing when the range
/// runs past the form's own fixed width.
std::optional<std::string> chronoSliceGrammar(const ChronoPositions &Form,
                                              int64_t Pos, int64_t N) {
  std::string Classes(Form.Classes);
  if (Pos < 0 || N < 0 ||
      static_cast<size_t>(Pos) + static_cast<size_t>(N) > Classes.size())
    return std::nullopt;
  std::string Grammar;
  for (int64_t I = Pos; I < Pos + N; ++I) {
    if (Classes[static_cast<size_t>(I)] == 'd') {
      Grammar += "[0-9]";
      continue;
    }
    char Literal = Form.Literals[static_cast<size_t>(I)];
    if (llvm::StringRef("\\^$.|?*+()[]{}").contains(Literal))
      Grammar += '\\';
    Grammar += Literal;
  }
  return Grammar;
}

/// The fill character and alignment of a `{:X<N}` / `{:X>N}` / `{:X^N}`
/// std-format spec ([format.string.std]: a fill character followed by an
/// alignment then a width). Returns nothing for any other spec — this
/// reader models only the pad-to-width shape, where the result is the
/// argument's own text with copies of the fill character added around
/// it.
struct FillSpec {
  char Fill;
  char Align; // '<' left, '>' right, '^' centered
  int64_t Width;
};

std::optional<FillSpec> readFillSpec(llvm::StringRef Fmt) {
  if (!Fmt.consume_front("{:") || !Fmt.consume_back("}"))
    return std::nullopt;
  if (Fmt.size() < 3)
    return std::nullopt;
  char Fill = Fmt[0];
  char Align = Fmt[1];
  if (Align != '<' && Align != '>' && Align != '^')
    return std::nullopt;
  int64_t Width = 0;
  llvm::StringRef Digits = Fmt.drop_front(2);
  if (Digits.empty() || Digits.getAsInteger(10, Width))
    return std::nullopt;
  return FillSpec{Fill, Align, Width};
}

/// A std::format FLOATING-POINT presentation this reader models: the
/// default (`{}`) and the fixed form (`{:.Nf}` / `{:.NF}`).
/// [format.string.std]'s own type table (specifications/cpp/source/
/// text.tex 6616-6651) states each as a to_chars call: type `f`/`F` is
/// "to_chars(first, last, value, chars_format::fixed, precision)", and
/// type NONE with no precision is "to_chars(first, last, value)" — the
/// shortest round-tripping form.
struct FloatPresentation {
  bool Fixed;             // true for `f`/`F`, false for the default form
  int64_t Precision = 0;  // the digits after the radix point, `f` only
};

std::optional<FloatPresentation> readFloatPresentation(llvm::StringRef Fmt) {
  if (Fmt == "{}")
    return FloatPresentation{/*Fixed=*/false};
  if (!Fmt.consume_front("{:") || !Fmt.consume_back("}"))
    return std::nullopt;
  // Only the bare `.Nf` spec — no fill, sign, width, or locale option,
  // each of which changes the result text in a way this reader does not
  // state.
  if (!Fmt.consume_front("."))
    return std::nullopt;
  if (Fmt.empty())
    return std::nullopt;
  char Type = Fmt.back();
  if (Type != 'f' && Type != 'F')
    return std::nullopt;
  Fmt = Fmt.drop_back();
  int64_t Precision = 0;
  if (Fmt.empty() || Fmt.getAsInteger(10, Precision) || Precision < 0 ||
      Precision > 64)
    return std::nullopt;
  return FloatPresentation{/*Fixed=*/true, Precision};
}

/// The exact text `to_chars(first, last, Value)` writes for one finite
/// double — the SHORTEST representation that round-trips
/// ([charconv.to.chars], specifications/cpp/source/text.tex 112-129:
/// "the smallest number of characters such that there is at least one
/// digit before the radix point (if present) and parsing the
/// representation using the corresponding from_chars function recovers
/// value exactly"). Computed by calling that very function on this
/// host's own binary64, which is the operation the clause names rather
/// than a re-derivation of it.
std::optional<std::string> shortestRoundTripText(double Value) {
  if (!std::isfinite(Value))
    return std::nullopt;
  char Buffer[64];
  std::to_chars_result Result =
      std::to_chars(Buffer, Buffer + sizeof(Buffer), Value);
  if (Result.ec != std::errc())
    return std::nullopt;
  return std::string(Buffer, Result.ptr);
}

/// The exact text the fixed presentation writes for one finite double at
/// the named precision — `to_chars(first, last, value,
/// chars_format::fixed, precision)`, the same call [format.string.std]
/// names for type `f`.
std::optional<std::string> fixedPrecisionText(double Value,
                                              int64_t Precision) {
  if (!std::isfinite(Value))
    return std::nullopt;
  std::vector<char> Buffer(512);
  std::to_chars_result Result =
      std::to_chars(Buffer.data(), Buffer.data() + Buffer.size(), Value,
                    std::chars_format::fixed, static_cast<int>(Precision));
  if (Result.ec != std::errc())
    return std::nullopt;
  return std::string(Buffer.data(), Result.ptr);
}

/// The GRAMMAR the fixed presentation writes over a whole window of
/// finite doubles: `to_chars(..., chars_format::fixed, precision)` is
/// printf's own `%f` ([charconv.to.chars] names the conversion specifier
/// `f` for chars_format::fixed), which writes an optional minus sign,
/// then at least one decimal digit, then — when precision is nonzero —
/// a '.' and exactly that many digits. The sign atom is dropped when
/// the window admits no negative value.
std::string fixedPrecisionGrammar(int64_t Precision, bool CanBeNegative) {
  std::string Grammar = CanBeNegative ? "-?[0-9]+" : "[0-9]+";
  if (Precision > 0)
    Grammar += "\\.[0-9]{" + std::to_string(Precision) + "}";
  return Grammar;
}

/// The recognized chrono format entry a std::format call names, when its
/// format argument is one of the whole-literal forms above.
const ChronoPositions *chronoFormOf(const clang::CallExpr *Call) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || simpleName(Callee) != "format" || !Callee->isInStdNamespace() ||
      Call->getNumArgs() != 2)
    return nullptr;
  const clang::StringLiteral *FmtLiteral =
      literalStringArgument(Call->getArg(0)->IgnoreParenImpCasts());
  if (!FmtLiteral)
    return nullptr;
  // A recognized form is the ENTIRE format string, brace and all — a
  // composed format like "Date: {:%F}" carries surrounding text this
  // reader does not model, so it stays unread.
  llvm::StringRef Written = FmtLiteral->getString();
  for (const ChronoPositions &Form : ChronoForms)
    if (Written == Form.Format)
      return &Form;
  return nullptr;
}

/// The source text of the Index-th capture group of Pattern, counting
/// '(' that open a capturing group in order ([re.grammar] — a group
/// opened by "(?" is non-capturing and is not counted). Index 1 is the
/// first group; index 0 would be the whole pattern and is not read here.
/// Returns nothing when the pattern has fewer groups, when a group is
/// unbalanced, or when a character class or escape makes the scan
/// ambiguous — this reader counts only what it can count exactly.
std::optional<std::string> captureGroupSource(llvm::StringRef Pattern,
                                              int64_t Index) {
  if (Index < 1)
    return std::nullopt;
  int64_t Seen = 0;
  for (size_t I = 0; I < Pattern.size(); ++I) {
    char C = Pattern[I];
    if (C == '\\') {
      ++I; // the escaped character is literal, never a group delimiter
      continue;
    }
    if (C == '[') {
      // Skip the character class whole; a '(' inside it is literal.
      size_t Close = I + 1;
      while (Close < Pattern.size() && Pattern[Close] != ']') {
        if (Pattern[Close] == '\\')
          ++Close;
        ++Close;
      }
      if (Close >= Pattern.size())
        return std::nullopt;
      I = Close;
      continue;
    }
    if (C != '(')
      continue;
    if (I + 1 < Pattern.size() && Pattern[I + 1] == '?')
      continue; // non-capturing or an assertion
    ++Seen;
    if (Seen != Index)
      continue;
    // Walk to this group's matching ')', tracking nesting.
    int Depth = 1;
    size_t Body = I + 1;
    for (size_t J = Body; J < Pattern.size(); ++J) {
      char D = Pattern[J];
      if (D == '\\') {
        ++J;
        continue;
      }
      if (D == '[') {
        size_t Close = J + 1;
        while (Close < Pattern.size() && Pattern[Close] != ']') {
          if (Pattern[Close] == '\\')
            ++Close;
          ++Close;
        }
        if (Close >= Pattern.size())
          return std::nullopt;
        J = Close;
        continue;
      }
      if (D == '(')
        ++Depth;
      else if (D == ')') {
        --Depth;
        if (Depth == 0)
          return Pattern.substr(Body, J - Body).str();
      }
    }
    return std::nullopt;
  }
  return std::nullopt;
}

/// The regex source a `std::regex_match(s, m, std::regex("..."))` guard
/// used to fill the match object Match names, searched among the
/// conditions enclosing this site. Only a guard whose match object is
/// the very one being read counts, so a second unrelated match object in
/// the same function never supplies a grammar.
std::optional<std::string>
matchFillingPattern(const clang::ValueDecl *Match,
                    const std::vector<GuardFact> &Conditions) {
  for (const GuardFact &Fact : Conditions) {
    if (!Fact.Truth)
      continue;
    const auto *Call =
        clang::dyn_cast<clang::CallExpr>(Fact.Cond->IgnoreParenImpCasts());
    if (!Call || Call->getNumArgs() < 3)
      continue;
    const clang::FunctionDecl *Callee =
        clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
    if (!Callee || simpleName(Callee) != "regex_match" ||
        !Callee->isInStdNamespace())
      continue;
    const auto *MatchRef = clang::dyn_cast<clang::DeclRefExpr>(
        Call->getArg(1)->IgnoreParenImpCasts());
    if (!MatchRef || MatchRef->getDecl() != Match)
      continue;
    const clang::Expr *PatternArg =
        peelConvertingConstruction(Call->getArg(2));
    const clang::StringLiteral *PatternLiteral = nullptr;
    if (const auto *Construct =
            clang::dyn_cast<clang::CXXConstructExpr>(PatternArg)) {
      if (Construct->getNumArgs() >= 1)
        PatternLiteral = literalStringArgument(Construct->getArg(0));
    }
    if (!PatternLiteral)
      PatternLiteral = literalStringArgument(Call->getArg(2));
    if (PatternLiteral)
      return PatternLiteral->getString().str();
  }
  return std::nullopt;
}

/// The bytes a needle argument names, reading the two spellings a
/// find-family call site uses: the literal written in place
/// (`s.find_first_not_of(" \t")`), and a named const character array
/// (`static const char Whitespace[] = " \t..."; s.find_first_not_of(
/// Whitespace)`). Measured (`pnpm cpp:ast:dump ... A3.xfer.trim.cpp`,
/// trim_literal_inside): the named form arrives as ImplicitCastExpr
/// <ArrayToPointerDecay> over a DeclRefExpr naming a NAMESPACE-scope
/// VarDecl, which literalStringArgument's own peel does not follow —
/// it strips casts, parens and one-argument constructions only. A
/// character array's trailing '\0' is not part of the needle's own
/// byte set, so getString() (which excludes it) is read rather than
/// the array's declared extent.
std::optional<std::string> needleBytesOf(const clang::Expr *Arg) {
  if (const clang::StringLiteral *Written = literalStringArgument(Arg))
    return Written->getString().str();
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Arg->IgnoreParenImpCasts());
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->getType().isConstQualified() || !Var->hasInit())
    return std::nullopt;
  if (const clang::StringLiteral *Init = literalStringArgument(Var->getInit()))
    return Init->getString().str();
  return std::nullopt;
}

/// The exact result a find-family call over two known byte sequences
/// gives, computed by [string.find]'s own definitions: find_first_of /
/// find_first_not_of return the LOWEST position at or after pos whose
/// byte is (respectively is not) equal to some byte of the needle, and
/// find_last_of / find_last_not_of the HIGHEST such position at or
/// before pos; when no such position exists the result is npos
/// (specifications/cpp/source/strings.tex:1557-1599 states the
/// basic_string_view members, and strings.tex:4368-4415 reduces every
/// basic_string spelling to them). Nothing is returned for npos — a
/// trim built on this idiom is only defined when a non-whitespace byte
/// exists, and a caller with no such byte is left unread rather than
/// given a sentinel.
std::optional<int64_t> findNotOfResult(llvm::StringRef Name,
                                       llvm::StringRef Hay,
                                       llvm::StringRef Needle) {
  bool Last = Name.starts_with("find_last");
  bool NotOf = Name.ends_with("not_of");
  if (Hay.empty())
    return std::nullopt;
  for (size_t Step = 0; Step < Hay.size(); ++Step) {
    size_t Idx = Last ? (Hay.size() - 1 - Step) : Step;
    bool InNeedle = Needle.find(Hay[Idx]) != llvm::StringRef::npos;
    if (InNeedle != NotOf)
      return static_cast<int64_t>(Idx);
  }
  return std::nullopt;
}

/// A size_type-valued expression this reader can evaluate exactly:
/// an integer literal, a defaulted argument standing for one, a sum or
/// difference of two such, or a find-family call over a receiver whose
/// own image is one exact value. This is what lets `s.substr(
/// s.find_first_not_of(ws), s.find_last_not_of(ws) - s.find_first_not_of(ws)
/// + 1)` — the standard-library spelling of a trim — state its exact
/// result: both endpoints are decided by [string.find] over bytes that
/// are already known.
std::optional<int64_t> exactSizeValue(clang::ASTContext &Context,
                                      const clang::Expr *E,
                                      const ConstructionSite &Site) {
  if (!E)
    return std::nullopt;
  const clang::Expr *Peeled = E->IgnoreParenImpCasts();
  if (const auto *Defaulted =
          clang::dyn_cast<clang::CXXDefaultArgExpr>(Peeled))
    return exactSizeValue(Context, Defaulted->getExpr(), Site);
  if (std::optional<int64_t> Literal = integerLiteralValue(Peeled))
    return Literal;
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Peeled)) {
    if (Bin->getOpcode() != clang::BO_Add && Bin->getOpcode() != clang::BO_Sub)
      return std::nullopt;
    std::optional<int64_t> Left = exactSizeValue(Context, Bin->getLHS(), Site);
    std::optional<int64_t> Right = exactSizeValue(Context, Bin->getRHS(), Site);
    if (!Left || !Right)
      return std::nullopt;
    return Bin->getOpcode() == clang::BO_Add ? *Left + *Right : *Left - *Right;
  }
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled);
  if (!Call || Call->getNumArgs() < 1)
    return std::nullopt;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method)
    return std::nullopt;
  llvm::StringRef Name = simpleName(Method);
  if (Name != "find_first_of" && Name != "find_last_of" &&
      Name != "find_first_not_of" && Name != "find_last_not_of")
    return std::nullopt;
  // Only the whole-string search is read: a written pos argument starts
  // the scan somewhere else, and that offset case is not what a trim
  // spells. A DEFAULTED pos is the whole-string search by definition
  // (0 forward, npos backward), and it is what a trim always writes —
  // measured, the backward default arrives as a DeclRefExpr naming
  // basic_string::npos rather than an IntegerLiteral, so it is
  // recognized here by its defaultedness, not by its value.
  if (Call->getNumArgs() >= 2 &&
      !clang::isa<clang::CXXDefaultArgExpr>(Call->getArg(1)))
    return std::nullopt;
  std::optional<std::string> Needle = needleBytesOf(Call->getArg(0));
  if (!Needle)
    return std::nullopt;
  std::optional<StringImage> Receiver =
      deriveStringImage(Context, Call->getImplicitObjectArgument(), Site);
  if (!Receiver || !Receiver->ExactValue)
    return std::nullopt;
  return findNotOfResult(Name, *Receiver->ExactValue, *Needle);
}

/// The byte std::toupper/std::tolower maps Byte to under the C locale's
/// basic character set — the only mapping [conversions.character]'s
/// default locale states, and the one StringMethodWindows.cpp already
/// derives from the C standard's own clauses: the 26 basic letters pair
/// up across a 0x20 gap and every other byte maps to itself.
int caseMappedByte(int Byte, bool ToUpper) {
  if (ToUpper && Byte >= 'a' && Byte <= 'z')
    return Byte - 0x20;
  if (!ToUpper && Byte >= 'A' && Byte <= 'Z')
    return Byte + 0x20;
  return Byte;
}

/// True when Call is a `std::toupper(x)` / `std::tolower(x)` whose one
/// argument reads Element — the per-character body this reader models.
/// ToUpper is set to which of the two it is.
bool namesCaseCallOn(const clang::Expr *E, const clang::ValueDecl *Element,
                     bool &ToUpper) {
  const auto *Call = clang::dyn_cast<clang::CallExpr>(E->IgnoreParenCasts());
  if (!Call || Call->getNumArgs() != 1)
    return false;
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee)
    return false;
  llvm::StringRef Name = simpleName(Callee);
  if (Name != "toupper" && Name != "tolower")
    return false;
  ToUpper = Name == "toupper";
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getArg(0)->IgnoreParenCasts());
  return Ref && Ref->getDecl() == Element;
}

/// True when Var carries a SOURCE-WRITTEN initializer — `= ...`,
/// `(...)`, or `{...}` actually present at the declaration.
///
/// `Var.hasInit()` alone is NOT this fact. For a class-typed local
/// declared with no initializer at all — `std::string s;`, which is
/// exactly what a getline fills — clang still attaches an implicit
/// CXXConstructExpr calling the type's default constructor as the
/// VarDecl's own Init, so hasInit() reads true while
/// [dcl.init.general] (specifications/cpp/source/declarations.tex line
/// 5241: "If no initializer is specified for an object, the object is
/// default-initialized") states the declaration wrote no source of its
/// own. The tell is CXXConstructExpr::getParenOrBraceRange(): invalid
/// when the call is implicit (no `()`/`{}` written), valid for
/// `std::string s{};`, which DOES carry a direct-initialization the
/// source states. A copy-initialization `std::string s = expr;` also
/// carries no written parens but holds the initializer as the
/// constructor's own argument, so only the ZERO-argument, range-less
/// construction reads as un-written. A non-CXXConstructExpr Init (a
/// literal, a DeclRefExpr) is source-written by construction.
///
/// UninitializedRead.cpp reads the identical AST fact for its own
/// question; the small helper is duplicated here rather than coupled
/// across files, this tree's stated convention for a reader this size.
bool hasSourceWrittenInitializer(const clang::VarDecl &Var) {
  if (!Var.hasInit())
    return false;
  const auto *Construct =
      clang::dyn_cast<clang::CXXConstructExpr>(Var.getInit());
  if (!Construct)
    return true;
  if (Construct->getNumArgs() > 0)
    return true;
  return Construct->getParenOrBraceRange().isValid();
}

/// True when Body holds a `std::getline(<stream>, Str, ...)` that fills
/// Str before UseLoc.
///
/// [string.io] (specifications/cpp/source/strings.tex:5108-5130) states
/// getline's effects on its string argument exactly: it "calls
/// str.erase() and then extracts characters from is and appends them to
/// str as if by calling str.append(1, c)" until end-of-file or the
/// delimiter (which "is extracted but not appended"). So the local's
/// whole value comes from the stream, and no clause bounds the bytes a
/// stream delivers — the line is Σ* without its terminator.
///
/// A local a getline wrote carries no SOURCE-WRITTEN initializer to
/// read (`std::string s;` states no source of its own — see
/// hasSourceWrittenInitializer just above), so without this arm the
/// ladder's own DeclRefExpr recursion (which reads an initializer) and
/// its bodiless tail (which requires one) both stop, and a value whose
/// source the clause fully states goes unread.
bool filledByGetline(const clang::CompoundStmt &Body,
                     const clang::ValueDecl *Str,
                     const clang::SourceManager &SM,
                     clang::SourceLocation UseLoc) {
  bool Found = false;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Found)
      return;
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      if (Callee && simpleName(Callee) == "getline" &&
          Callee->isInStdNamespace() && Call->getNumArgs() >= 2 &&
          SM.isBeforeInTranslationUnit(Call->getBeginLoc(), UseLoc)) {
        const auto *Filled = clang::dyn_cast<clang::DeclRefExpr>(
            Call->getArg(1)->IgnoreParenImpCasts());
        if (Filled && Filled->getDecl() == Str) {
          Found = true;
          return;
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  return Found;
}

/// The image a `for (char ch : <source>) out.push_back(toupper(ch));`
/// loop leaves in Out.
///
/// [conversions.character]'s own default-locale mapping is ONE BYTE TO
/// ONE BYTE — std::toupper/std::tolower take an int and answer an int,
/// with no expansion — so the result has exactly the source's LENGTH,
/// position for position. Two images follow from that:
///
///   - a source pinned to ONE VALUE gives one value, each byte
///     case-mapped through caseMappedByte;
///   - a source that is otherwise UNREAD gives Σ* — the mapping is
///     total over bytes, so an unread source's image passes through as
///     an unread result of the same width. That is the image the
///     source's own declaration states, not this unit's ignorance.
///
/// A source with a narrower GRAMMAR is not answered: the case map is
/// not the identity on a character class, so carrying that class
/// through would state a set the mapping does not produce.
/// Returns nothing for any other loop body — a loop that appends
/// anything else is a different transfer.
std::optional<StringImage> caseLoopResult(const clang::CompoundStmt *Body,
                                          const clang::VarDecl *Out,
                                          clang::ASTContext &Context,
                                          const ConstructionSite &Site) {
  for (const clang::Stmt *Child : Body->body()) {
    const auto *Loop = clang::dyn_cast<clang::CXXForRangeStmt>(Child);
    if (!Loop)
      continue;
    const clang::VarDecl *Element = Loop->getLoopVariable();
    if (!Element)
      continue;
    const clang::Expr *RangeInit = Loop->getRangeInit();
    std::optional<StringImage> Source =
        deriveStringImage(Context, RangeInit, Site);
    // A source pinned to one value maps byte by byte; a source nothing
    // narrowed — whether the ladder reached its Σ* image or reached
    // nothing at all — maps to a result nothing narrows either. The Σ*
    // image and the no-image case are the same fact here, so both take
    // the unread arm; a source with any NARROWER grammar takes neither,
    // since the case map does not carry a character class through.
    bool SourceIsAnyString =
        Source && Source->GrammarSource && *Source->GrammarSource == ".*";
    bool SourceUnread =
        SourceIsAnyString ||
        (!Source && bodilessStringSource(RangeInit) != nullptr);
    if ((!Source || !Source->ExactValue) && !SourceUnread)
      continue;
    // The body must be exactly one push_back of a case call on the loop
    // variable; anything else is a different transfer.
    const clang::Stmt *Inner = Loop->getBody();
    if (const auto *Block = clang::dyn_cast<clang::CompoundStmt>(Inner)) {
      if (Block->size() != 1)
        continue;
      Inner = *Block->body_begin();
    }
    const auto *InnerExpr = clang::dyn_cast<clang::Expr>(Inner);
    if (!InnerExpr)
      continue;
    const auto *Push = clang::dyn_cast<clang::CXXMemberCallExpr>(
        InnerExpr->IgnoreImplicit());
    if (!Push || Push->getNumArgs() != 1)
      continue;
    const clang::CXXMethodDecl *Method = Push->getMethodDecl();
    if (!Method || simpleName(Method) != "push_back")
      continue;
    const auto *Receiver = clang::dyn_cast<clang::DeclRefExpr>(
        Push->getImplicitObjectArgument()->IgnoreParenImpCasts());
    if (!Receiver || Receiver->getDecl() != Out)
      continue;
    bool ToUpper = false;
    if (!namesCaseCallOn(Push->getArg(0), Element, ToUpper))
      continue;
    if (SourceUnread)
      return StringImage{std::nullopt, std::string(".*"),
                         "string (any string — the case map is one byte to "
                         "one byte over a source nothing narrowed)"};
    std::string Result;
    for (char C : *Source->ExactValue)
      Result += static_cast<char>(
          caseMappedByte(static_cast<unsigned char>(C), ToUpper));
    return StringImage{Result, std::nullopt, "\"" + Result + "\""};
  }
  return std::nullopt;
}

/// The keys a `for (const auto& [k, v] : m) out.push_back(k);` loop
/// leaves in Out, in the order they land there.
///
/// Three clauses decide the whole answer and nothing else is assumed:
/// [map.overview] fixes a std::map's comparison object as `less<Key>`;
/// [associative.reqmts] makes the iteration follow that comparison and
/// admits at most one element per key; and [stmt.ranged] gives the loop
/// the container's elements in iteration order. So a map whose key set
/// its own `m[k] = v` writes state exactly hands the loop a KNOWN
/// sequence of keys, and pushing each in turn leaves that same sequence
/// in Out.
///
/// The body must be exactly one push of the loop's KEY binding onto Out
/// — a push of anything else is a different transfer, and a body doing
/// more than push may push conditionally. Returns nothing whenever the
/// map's key set is not stated, the range is not a named local map, or
/// the body is any other shape.
std::optional<std::vector<std::string>>
mapKeysPushedInto(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                  const clang::VarDecl &Out, clang::SourceLocation UseLoc) {
  std::optional<std::vector<std::string>> Found;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Found)
      return;
    const auto *Loop = clang::dyn_cast<clang::CXXForRangeStmt>(S);
    if (!Loop) {
      for (const clang::Stmt *Child : S->children())
        walk(Child);
      return;
    }
    // The range must name a LOCAL map whose key set its writes state.
    const clang::Expr *RangeInit = Loop->getRangeInit();
    if (!RangeInit)
      return;
    const auto *MapRef = clang::dyn_cast<clang::DeclRefExpr>(
        RangeInit->IgnoreParenImpCasts());
    if (!MapRef)
      return;
    std::optional<std::vector<std::string>> Keys =
        literalKeysOfLocalMap(Body, *MapRef->getDecl(), UseLoc,
                              Context.getSourceManager());
    if (!Keys)
      return;
    // The loop variable is a structured binding over the value_type pair
    // ([dcl.struct.bind]); its FIRST name is the key.
    const clang::VarDecl *Element = Loop->getLoopVariable();
    const auto *Decomposition =
        clang::dyn_cast_or_null<clang::DecompositionDecl>(Element);
    if (!Decomposition || Decomposition->bindings().size() != 2)
      return;
    const clang::BindingDecl *KeyBinding = Decomposition->bindings()[0];

    // The body pushes exactly the key onto Out. Other statements are
    // allowed alongside only when they cannot change what is pushed —
    // the `(void)v;` a key-only loop writes to silence the unused value.
    const clang::Stmt *Inner = Loop->getBody();
    const clang::CXXMemberCallExpr *Push = nullptr;
    std::function<void(const clang::Stmt *)> scan = [&](const clang::Stmt *B) {
      if (!B)
        return;
      if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(B)) {
        const clang::CXXMethodDecl *Method = Call->getMethodDecl();
        if (Method && Call->getNumArgs() == 1 &&
            (simpleName(Method) == "push_back" ||
             simpleName(Method) == "emplace_back")) {
          const auto *Receiver = clang::dyn_cast<clang::DeclRefExpr>(
              Call->getImplicitObjectArgument()->IgnoreParenImpCasts());
          if (Receiver && Receiver->getDecl() == &Out) {
            // A SECOND push into Out inside one body would make the
            // landed sequence something other than the key sequence.
            if (Push) {
              Push = nullptr;
              Found = std::vector<std::string>{};
              return;
            }
            Push = Call;
          }
        }
      }
      for (const clang::Stmt *Child : B->children())
        scan(Child);
    };
    scan(Inner);
    if (!Push)
      return;
    const auto *Pushed = clang::dyn_cast<clang::DeclRefExpr>(
        peelConvertingConstruction(Push->getArg(0)));
    if (!Pushed || Pushed->getDecl() != KeyBinding)
      return;
    Found = std::move(Keys);
  };
  walk(&Body);
  if (Found && Found->empty())
    return std::nullopt;
  return Found;
}

/// Every string literal a sequence container's braced element list holds,
/// when every element is a literal. Reaches the list through the
/// initializer-list machinery clang builds for `std::vector<std::string>
/// parts = {"A", "A"}`: measured with `pnpm cpp:ast:dump` on
/// e2e/membership/A3.xfer.join, the initializer is a one-argument
/// CXXConstructExpr whose argument is a CXXStdInitializerListExpr —
/// peelConvertingConstruction descends the construction but does not know
/// that wrapper, so the step through it is taken here. Returns nothing
/// unless every element is a string literal, so a list holding one unread
/// element never states an exact image.
std::optional<std::vector<std::string>>
literalElementsOfSequence(const clang::Expr *Sequence) {
  const clang::Expr *Peeled = peelConvertingConstruction(Sequence);
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
      if (Var->isLocalVarDecl() && Var->hasInit())
        return literalElementsOfSequence(Var->getInit());
    return std::nullopt;
  }
  // The braced list itself is what this reader wants, so the step from
  // the CXXStdInitializerListExpr down to it strips only the temporary
  // wrappers clang places in between. peelConvertingConstruction is NOT
  // used for that step: it collapses a ONE-element InitListExpr to its
  // single element, which for `= {"7"}` hands back the bare
  // StringLiteral and loses the list. Measured with `pnpm cpp:ast:dump`
  // on e2e/membership/A7.xfer.join, single_element_join_is_digits: the
  // subexpression is MaterializeTemporaryExpr → CXXBindTemporaryExpr →
  // InitListExpr.
  if (const auto *StdList =
          clang::dyn_cast<clang::CXXStdInitializerListExpr>(Peeled)) {
    const clang::Expr *Inner = StdList->getSubExpr();
    while (true) {
      if (const auto *Materialized =
              clang::dyn_cast<clang::MaterializeTemporaryExpr>(Inner)) {
        Inner = Materialized->getSubExpr();
        continue;
      }
      if (const auto *Bound =
              clang::dyn_cast<clang::CXXBindTemporaryExpr>(Inner)) {
        Inner = Bound->getSubExpr();
        continue;
      }
      if (const auto *Paren = clang::dyn_cast<clang::ParenExpr>(Inner)) {
        Inner = Paren->getSubExpr();
        continue;
      }
      break;
    }
    Peeled = Inner;
  }
  const auto *List = clang::dyn_cast<clang::InitListExpr>(Peeled);
  if (!List)
    return std::nullopt;
  std::vector<std::string> Elements;
  for (const clang::Expr *Element : List->inits()) {
    const clang::StringLiteral *Literal =
        literalStringArgument(Element->IgnoreParenImpCasts());
    if (!Literal)
      return std::nullopt;
    Elements.push_back(Literal->getString().str());
  }
  return Elements.empty() ? std::nullopt
                          : std::optional<std::vector<std::string>>(Elements);
}

/// The exact text a three-argument `std::accumulate(first, last, init)`
/// leaves, when the range is a sequence of string literals and init is a
/// default-constructed std::string. [accumulate]
/// (specifications/cpp/source/algorithms.tex:12344-12350) states the
/// effects exactly: the accumulator starts at init and is modified with
/// `acc = std::move(acc) + *i` for every iterator in the range in order —
/// so with an empty init the result is the elements' concatenation in
/// order, which for literal elements is one known value.
///
/// The four-argument overload takes a binary_op whose body this reader
/// does not model, so it is not read here and the caller falls back to
/// the length/grammar image. Measured with `pnpm cpp:ast:dump` on
/// e2e/membership/A3.xfer.join: `std::accumulate` is a plain CallExpr
/// whose callee is a FunctionTemplate specialization in namespace std,
/// and the begin/end arguments are CXXMemberCallExprs on the container.
std::optional<std::string> accumulatedLiteralText(const clang::CallExpr *Call) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || simpleName(Callee) != "accumulate" ||
      !Callee->isInStdNamespace() || Call->getNumArgs() != 3)
    return std::nullopt;
  // The initial value must be a default-constructed std::string; any
  // other init contributes text this reader has not read.
  const clang::Expr *Init = peelConvertingConstruction(Call->getArg(2));
  const auto *InitCtor = clang::dyn_cast<clang::CXXTemporaryObjectExpr>(Init);
  if (!InitCtor || InitCtor->getNumArgs() != 0)
    return std::nullopt;
  // Both ends must name the WHOLE of one container — `c.begin()` and
  // `c.end()` on the same declaration — or the range is a part this
  // reader cannot bound.
  auto containerOf = [](const clang::Expr *Arg,
                        llvm::StringRef Wanted) -> const clang::Expr * {
    const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
        Arg->IgnoreParenImpCasts());
    if (!MemberCall || MemberCall->getNumArgs() != 0)
      return nullptr;
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (!Method || simpleName(Method) != Wanted)
      return nullptr;
    return MemberCall->getImplicitObjectArgument();
  };
  const clang::Expr *First = containerOf(Call->getArg(0), "begin");
  const clang::Expr *Last = containerOf(Call->getArg(1), "end");
  if (!First || !Last)
    return std::nullopt;
  const auto *FirstRef =
      clang::dyn_cast<clang::DeclRefExpr>(First->IgnoreParenImpCasts());
  const auto *LastRef =
      clang::dyn_cast<clang::DeclRefExpr>(Last->IgnoreParenImpCasts());
  if (!FirstRef || !LastRef || FirstRef->getDecl() != LastRef->getDecl())
    return std::nullopt;
  std::optional<std::vector<std::string>> Elements =
      literalElementsOfSequence(First);
  if (!Elements)
    return std::nullopt;
  std::string Result;
  for (const std::string &Element : *Elements)
    Result += Element;
  return Result;
}

/// The container expression a `c.begin()` / `c.end()` pair names, when
/// both ends name the WHOLE of ONE container. Returns nothing for a
/// partial range, which this reader cannot bound.
const clang::Expr *wholeRangeContainer(const clang::CallExpr *Call) {
  auto endOf = [](const clang::Expr *Arg,
                  llvm::StringRef Wanted) -> const clang::Expr * {
    const auto *MemberCall =
        clang::dyn_cast<clang::CXXMemberCallExpr>(Arg->IgnoreParenImpCasts());
    if (!MemberCall || MemberCall->getNumArgs() != 0)
      return nullptr;
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (!Method || simpleName(Method) != Wanted)
      return nullptr;
    return MemberCall->getImplicitObjectArgument();
  };
  const clang::Expr *First = endOf(Call->getArg(0), "begin");
  const clang::Expr *Last = endOf(Call->getArg(1), "end");
  if (!First || !Last)
    return nullptr;
  const auto *FirstRef =
      clang::dyn_cast<clang::DeclRefExpr>(First->IgnoreParenImpCasts());
  const auto *LastRef =
      clang::dyn_cast<clang::DeclRefExpr>(Last->IgnoreParenImpCasts());
  if (!FirstRef || !LastRef || FirstRef->getDecl() != LastRef->getDecl())
    return nullptr;
  return First;
}

/// The regex atom ONE ELEMENT of a sequence contributes, read from the
/// element TYPE rather than from any expression: an element type that
/// declares a pattern contributes that pattern, and a plain string
/// element contributes Σ* (the declaration bounds it no further). Any
/// other element type states nothing.
std::optional<std::string> sequenceElementAtom(clang::ASTContext &Context,
                                               clang::QualType SequenceType,
                                               clang::SourceRange Range) {
  clang::QualType Bare = SequenceType.getNonReferenceType();
  // The AS-WRITTEN argument list, not the canonical one: an element
  // type's own `rfl::Pattern` alias survives only in the sugar, and
  // readDeclaredValidator reads exactly that sugared
  // TemplateSpecializationType. Canonicalizing here would hand it a
  // record type it does not recognize and every declared element would
  // read as unrefined.
  clang::QualType ElementType;
  if (const auto *Written =
          Bare->getAs<clang::TemplateSpecializationType>()) {
    clang::ArrayRef<clang::TemplateArgument> Args =
        Written->template_arguments();
    if (Args.empty() || Args[0].getKind() != clang::TemplateArgument::Type)
      return std::nullopt;
    ElementType = Args[0].getAsType();
  } else if (const auto *Instantiated =
                 clang::dyn_cast_or_null<
                     clang::ClassTemplateSpecializationDecl>(
                     Bare->getAsCXXRecordDecl())) {
    if (Instantiated->getTemplateArgs().size() < 1)
      return std::nullopt;
    const clang::TemplateArgument &First = Instantiated->getTemplateArgs()[0];
    if (First.getKind() != clang::TemplateArgument::Type)
      return std::nullopt;
    ElementType = First.getAsType();
  } else {
    return std::nullopt;
  }
  if (std::optional<DeclaredRefinement> Declared =
          readDeclaredValidator(Context, ElementType, Range))
    for (const DeclaredConstraint &Constraint : Declared->Constraints)
      if (const auto *Pattern = std::get_if<PatternConstraint>(&Constraint)) {
        // A declared pattern carries its own anchors; they describe
        // that element's ends, not the joined result's, so they come
        // off before the atom is placed beside a separator (a
        // mid-pattern '^' or '$' is not a set the grammar reader
        // compiles at all).
        llvm::StringRef Bare(Pattern->RegexText);
        Bare.consume_front("^");
        Bare.consume_back("$");
        return "(?:" + Bare.str() + ")";
      }
  const auto *ElementRecord =
      ElementType.getCanonicalType()->getAsCXXRecordDecl();
  if (ElementRecord && ElementRecord->isInStdNamespace() &&
      ElementRecord->getName() == "basic_string")
    return std::string("(?:.*)");
  return std::nullopt;
}

/// The separator a fold-with-separator lambda writes between elements —
/// the shape `[](const auto& acc, const auto& part) { return acc.empty()
/// ? part : acc + SEP + part; }`, which is how a join is spelled over
/// [accumulate]'s own four-argument overload
/// (specifications/cpp/source/algorithms.tex:12344-12350: the
/// accumulator is modified with `acc = binary_op(std::move(acc), *i)`
/// for every iterator in the range in order).
///
/// Returns the separator's bytes when the body is exactly that shape,
/// and nothing for any other fold — a lambda doing something else is a
/// different operation and states a different set.
std::optional<std::string> joinSeparatorOfLambda(const clang::Expr *Op) {
  const clang::Expr *Peeled = peelConvertingConstruction(Op);
  const auto *Lambda = clang::dyn_cast<clang::LambdaExpr>(Peeled);
  if (!Lambda)
    return std::nullopt;
  const clang::CXXMethodDecl *Body = Lambda->getCallOperator();
  if (!Body || Body->getNumParams() != 2 || !Body->getBody())
    return std::nullopt;
  const auto *Block = clang::dyn_cast<clang::CompoundStmt>(Body->getBody());
  if (!Block || Block->size() != 1)
    return std::nullopt;
  const auto *Return = clang::dyn_cast<clang::ReturnStmt>(*Block->body_begin());
  if (!Return || !Return->getRetValue())
    return std::nullopt;
  // Both arms of the ternary are converted to the lambda's own return
  // type, so clang wraps each in the construction/temporary layers
  // peelConvertingConstruction strips; IgnoreParenImpCasts alone stops
  // at a CXXConstructExpr and would find no parameter name under it.
  const auto *Ternary = clang::dyn_cast<clang::ConditionalOperator>(
      peelConvertingConstruction(Return->getRetValue()));
  if (!Ternary)
    return std::nullopt;
  const clang::ValueDecl *Accumulator = Body->getParamDecl(0);
  const clang::ValueDecl *Element = Body->getParamDecl(1);
  // The condition asks whether the accumulator is still empty — the
  // test that makes the FIRST element carry no separator before it.
  const auto *EmptyCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Ternary->getCond()->IgnoreParenImpCasts());
  if (!EmptyCall || EmptyCall->getNumArgs() != 0)
    return std::nullopt;
  const clang::CXXMethodDecl *EmptyMethod = EmptyCall->getMethodDecl();
  if (!EmptyMethod || simpleName(EmptyMethod) != "empty")
    return std::nullopt;
  // A name reaching one of the two lambda parameters, whether written
  // bare (`part`) or through the declared wrapper's own field
  // (`code.value_`) — both spell the same value, and the field read
  // carries the element's own declared set (which sequenceElementAtom
  // reads from the element TYPE, so nothing is lost by stepping past
  // it here).
  auto namesParameter = [](const clang::Expr *E,
                           const clang::ValueDecl *Wanted) {
    const clang::Expr *Bare = peelConvertingConstruction(E);
    if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Bare))
      if (Member->getMemberDecl()->getName() == "value_")
        Bare = peelConvertingConstruction(Member->getBase());
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Bare);
    return Ref && Ref->getDecl() == Wanted;
  };
  if (!namesParameter(EmptyCall->getImplicitObjectArgument(), Accumulator))
    return std::nullopt;
  // The empty arm is the element alone.
  if (!namesParameter(Ternary->getTrueExpr(), Element))
    return std::nullopt;
  // The non-empty arm is `acc + SEP + element`, which nests left: the
  // outer `+` joins `(acc + SEP)` with the element.
  const auto *Outer = clang::dyn_cast<clang::CXXOperatorCallExpr>(
      peelConvertingConstruction(Ternary->getFalseExpr()));
  if (!Outer || Outer->getOperator() != clang::OO_Plus ||
      Outer->getNumArgs() != 2)
    return std::nullopt;
  if (!namesParameter(Outer->getArg(1), Element))
    return std::nullopt;
  const auto *Inner = clang::dyn_cast<clang::CXXOperatorCallExpr>(
      peelConvertingConstruction(Outer->getArg(0)));
  if (!Inner || Inner->getOperator() != clang::OO_Plus ||
      Inner->getNumArgs() != 2)
    return std::nullopt;
  if (!namesParameter(Inner->getArg(0), Accumulator))
    return std::nullopt;
  const clang::StringLiteral *Separator =
      literalStringArgument(Inner->getArg(1)->IgnoreParenImpCasts());
  if (!Separator)
    return std::nullopt;
  return Separator->getString().str();
}

/// The GRAMMAR a four-argument `std::accumulate(first, last, string(),
/// <join lambda>)` leaves — the join of a whole container's elements
/// with one separator.
///
/// [accumulate] (specifications/cpp/source/algorithms.tex:12344-12350)
/// applies `binary_op(std::move(acc), *i)` for every iterator in order,
/// and joinSeparatorOfLambda establishes that this binary_op appends
/// `SEP` then the element to a non-empty accumulator and the element
/// alone to an empty one. Folding that over N elements leaves exactly
/// E (SEP E)* for N >= 1, and the empty initial value itself for N = 0
/// — so the set is `(?:E(?:SEP E)*)?`, with E the element type's own
/// atom.
std::optional<std::string> accumulatedJoinGrammar(clang::ASTContext &Context,
                                                  const clang::CallExpr *Call) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || simpleName(Callee) != "accumulate" ||
      !Callee->isInStdNamespace() || Call->getNumArgs() != 4)
    return std::nullopt;
  // The initial value must be a default-constructed std::string; any
  // other init contributes text this reader has not read.
  const clang::Expr *Init = peelConvertingConstruction(Call->getArg(2));
  const auto *InitCtor = clang::dyn_cast<clang::CXXTemporaryObjectExpr>(Init);
  if (!InitCtor || InitCtor->getNumArgs() != 0)
    return std::nullopt;
  const clang::Expr *Container = wholeRangeContainer(Call);
  if (!Container)
    return std::nullopt;
  std::optional<std::string> Separator =
      joinSeparatorOfLambda(Call->getArg(3));
  if (!Separator)
    return std::nullopt;
  std::optional<std::string> Element = sequenceElementAtom(
      Context, Container->getType(), Container->getSourceRange());
  if (!Element)
    return std::nullopt;
  std::string SeparatorAtom = literalTextGrammar(*Separator);
  return "(?:" + *Element + "(?:" + SeparatorAtom + *Element + ")*)?";
}

/// The text ONE `<<` insertion writes, when the inserted value names an
/// exact text. A string literal writes itself; a bool writes "1" or "0"
/// ([facet.num.put.virtuals]: without ios_base::boolalpha set, do_put
/// for a bool returns do_put(out, str, fill, (int)val), so the value is
/// formatted as the int [conv.prom]/6 gives it — specifications/cpp/
/// source/text.tex lines 3096-3098); an integer literal writes its own
/// decimal spelling. Nothing else is read, so a stream carrying an
/// unmodeled insertion yields no image at all rather than a partial one.
std::optional<std::string> insertedText(const clang::Expr *Value) {
  const clang::Expr *Bare = Value->IgnoreParenImpCasts();
  if (const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Bare))
    return Literal->getString().str();
  if (const auto *BoolLit = clang::dyn_cast<clang::CXXBoolLiteralExpr>(Bare))
    return BoolLit->getValue() ? std::string("1") : std::string("0");
  if (const auto *IntLit = clang::dyn_cast<clang::IntegerLiteral>(Bare))
    return std::to_string(IntLit->getValue().getSExtValue());
  return std::nullopt;
}

/// Everything inserted into Stream by `<<` in Body before UseLoc,
/// concatenated. A stream whose insertions are all exact texts holds
/// exactly their concatenation; one carrying any other insertion, or any
/// other use of the stream this reader does not model, yields nothing.
std::optional<std::string> streamInsertedText(clang::ASTContext &Context,
                                              const clang::CompoundStmt &Body,
                                              const clang::ValueDecl *Stream,
                                              clang::SourceLocation UseLoc) {
  const clang::SourceManager &SM = Context.getSourceManager();
  std::string Text;
  bool Unmodeled = false;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Unmodeled)
      return;
    if (const auto *Op = clang::dyn_cast<clang::CXXOperatorCallExpr>(S)) {
      if (Op->getOperator() == clang::OO_LessLess && Op->getNumArgs() == 2 &&
          SM.isBeforeInTranslationUnit(Op->getBeginLoc(), UseLoc)) {
        // The receiver is the stream itself, or the result of an
        // earlier insertion into it — `oss << a << b` nests left.
        const clang::Expr *Receiver = Op->getArg(0)->IgnoreParenImpCasts();
        while (const auto *Inner =
                   clang::dyn_cast<clang::CXXOperatorCallExpr>(Receiver)) {
          if (Inner->getOperator() != clang::OO_LessLess ||
              Inner->getNumArgs() != 2)
            break;
          Receiver = Inner->getArg(0)->IgnoreParenImpCasts();
        }
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Receiver)) {
          if (Ref->getDecl() == Stream) {
            // Walk the nested insertions left-to-right so the text lands
            // in the order the program writes it.
            std::function<bool(const clang::CXXOperatorCallExpr *)> collect =
                [&](const clang::CXXOperatorCallExpr *Insert) -> bool {
              const clang::Expr *Left =
                  Insert->getArg(0)->IgnoreParenImpCasts();
              if (const auto *Nested =
                      clang::dyn_cast<clang::CXXOperatorCallExpr>(Left))
                if (Nested->getOperator() == clang::OO_LessLess &&
                    Nested->getNumArgs() == 2)
                  if (!collect(Nested))
                    return false;
              std::optional<std::string> Piece =
                  insertedText(Insert->getArg(1));
              if (!Piece)
                return false;
              Text += *Piece;
              return true;
            };
            if (!collect(Op))
              Unmodeled = true;
            return;
          }
        }
      }
    }
    // Any OTHER mention of the stream — passing it to a function, a
    // manipulator applied through a different spelling, a second `.str()`
    // — is a use this reader does not model, and the image is withheld.
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(S))
      if (Ref->getDecl() == Stream &&
          SM.isBeforeInTranslationUnit(Ref->getBeginLoc(), UseLoc))
        Unmodeled = true;
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (Unmodeled)
    return std::nullopt;
  return Text;
}

/// The call, if any, that E's text ultimately comes from when that call
/// names a function DECLARED WITHOUT A BODY in this translation unit —
/// `std::getenv("X")` inside a `std::string(...)` construction, or a
/// bare `unread_string()`. The construction/cast layers between the
/// call and the string are stepped through, since the text is the
/// call's own either way; a call the checker could look inside is NOT
/// this shape (its body is the better source and the ladder above
/// already had its chance at it).
const clang::Expr *bodilessStringSource(const clang::Expr *E) {
  const clang::Expr *Cursor = E;
  for (int Steps = 0; Cursor && Steps < 12; ++Steps) {
    Cursor = Cursor->IgnoreImplicit();
    if (const auto *Member =
            clang::dyn_cast<clang::CXXMemberCallExpr>(Cursor)) {
      // A member call whose own RESULT is a string derived from the
      // receiver — `s.substr(...)` — carries the receiver's set forward
      // ([string.substr] answers a substring of the receiver's value),
      // so the opaque source is the receiver's, when the receiver has
      // one. Step through to it.
      const clang::CXXMethodDecl *Method = Member->getMethodDecl();
      if (Method && simpleName(Method) == "substr") {
        Cursor = Member->getImplicitObjectArgument();
        continue;
      }
    }
    // `v[0]` on a sequence — one ELEMENT of a container. The element's
    // text is whatever filled the container, so the opaque source is the
    // CONTAINER's, and the walk steps through to it. [sequence.reqmts]
    // gives the subscript the stored element, adding nothing of its own,
    // so an element of a sequence a bodiless call returned is bodiless
    // in exactly the same way the whole sequence is.
    //
    // Read before the CallExpr arm below: a class-typed receiver's `[]`
    // IS a CallExpr (a CXXOperatorCallExpr), and that arm asked whether
    // `operator[]` has a body — which it does, being a library template
    // instantiation — so the walk stopped at the subscript and every
    // element read of an opaque sequence went unread.
    if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(Cursor);
        Sub && Sub->getOperator() == clang::OO_Subscript &&
        Sub->getNumArgs() == 2) {
      Cursor = Sub->getArg(0);
      continue;
    }
    if (const auto *Sub = clang::dyn_cast<clang::ArraySubscriptExpr>(Cursor)) {
      Cursor = Sub->getBase();
      continue;
    }
    // `v.at(0)` and `v.front()` / `v.back()` name a stored element the
    // same way, so each carries the container's own source forward.
    if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(Cursor)) {
      const clang::CXXMethodDecl *Method = Member->getMethodDecl();
      if (Method && Method->getIdentifier()) {
        llvm::StringRef Name = simpleName(Method);
        if (Name == "at" || Name == "front" || Name == "back") {
          Cursor = Member->getImplicitObjectArgument();
          continue;
        }
      }
    }
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Cursor)) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      if (Callee && !Callee->hasBody() && !Callee->isTemplateInstantiation())
        return Cursor;
      // A callee WITH a body whose returned text this unit does not
      // derive leaves the value exactly as unbounded as a bodiless one:
      // the value is a string and nothing in the program says which. The
      // body is stepped into first — a callee returning a container it
      // filled from another opaque source carries that source forward,
      // which is what `file_lines(path)[0]` needs, since the local's
      // initializer is a call INTO this translation unit rather than out
      // of it — and only a body this walk cannot follow answers opaque.
      //
      // Declining here instead reported nothing at all for such a value:
      // no image, so no judgment, so a position whose set is plainly
      // every string went undetermined rather than refusing a narrow
      // declared pattern it cannot satisfy.
      if (!Callee || !Callee->hasBody())
        return nullptr;
      // A callee defined in a SYSTEM HEADER is another unit's construct —
      // its body is the library's, not this program's, and reading it
      // localizes the answer into an SDK header. Such a call is opaque in
      // the same way a bodiless one is: it returns a string and nothing
      // in THIS program says which.
      if (Callee->getASTContext().getSourceManager().isInSystemHeader(
              Callee->getBody()->getBeginLoc()))
        return Cursor;
      const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Callee->getBody());
      const clang::ReturnStmt *Returned = nullptr;
      if (Body) {
        for (const clang::Stmt *S : Body->body())
          if (const auto *R = clang::dyn_cast<clang::ReturnStmt>(S)) {
            // More than one value-producing exit is a join this walk does
            // not take.
            if (Returned)
              return nullptr;
            Returned = R;
          }
      }
      if (!Returned || !Returned->getRetValue())
        return nullptr;
      // The returned expression is read in the CALLEE's own body, whose
      // names are not this site's — so only a further opaque source is
      // taken from it, never a derived image.
      return bodilessStringSource(Returned->getRetValue());
    }
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Cursor)) {
      const clang::ValueDecl *Named = Ref->getDecl();
      // An unannotated string PARAMETER is the same kind of opaque
      // source as a bodiless call: nothing in the program narrows it,
      // so its image is every string — a fact the declaration states,
      // not this unit's ignorance. A LOCAL is not: its own initializer
      // is right there to read, and the ladder above already read it.
      if (clang::isa<clang::ParmVarDecl>(Named))
        return Cursor;
      if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Named)) {
        // A CONTAINER a loop appended to states its contents through what
        // it appended, not through its own (default) initializer. `for
        // (auto& e : <range>) out.push_back(e.path());` leaves every
        // element a copy of what the range yielded ([sequence.reqmts]:
        // push_back appends a copy of its argument), so the opaque source
        // is that appended expression's. Read BEFORE the initializer
        // below, which for such a container is a default construction
        // that states nothing and ended the walk with no answer at all.
        if (Local->isLocalVarDecl())
          if (const clang::DeclContext *Owner = Local->getDeclContext())
            if (const auto *Fn = clang::dyn_cast<clang::FunctionDecl>(Owner))
              if (const auto *FnBody =
                      clang::dyn_cast_or_null<clang::CompoundStmt>(
                          Fn->getBody())) {
                const clang::Expr *Appended = nullptr;
                int Appends = 0;
                std::function<void(const clang::Stmt *)> scan =
                    [&](const clang::Stmt *S) {
                      if (!S)
                        return;
                      if (const auto *Member =
                              clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
                        const clang::CXXMethodDecl *M = Member->getMethodDecl();
                        llvm::StringRef Name = M ? simpleName(M) : llvm::StringRef();
                        if ((Name == "push_back" || Name == "emplace_back") &&
                            Member->getNumArgs() == 1) {
                          const auto *Recv = clang::dyn_cast<clang::DeclRefExpr>(
                              Member->getImplicitObjectArgument()
                                  ->IgnoreParenImpCasts());
                          if (Recv && Recv->getDecl() == Local) {
                            ++Appends;
                            Appended = Member->getArg(0);
                          }
                        }
                      }
                      for (const clang::Stmt *Child : S->children())
                        scan(Child);
                    };
                scan(FnBody);
                // Exactly one append shape: two different appended
                // expressions state a union this walk does not form.
                if (Appends == 1 && Appended)
                  return bodilessStringSource(Appended);

                // A local WRITTEN THROUGH a non-const reference by a call
                // this unit does not read — `std::getline(in, line)`
                // ([istream.unformatted] stores the extracted characters
                // in the string argument). Whatever text the call put
                // there, nothing in the program states which, so the
                // value is exactly as unbounded as a bodiless call's
                // result. Reading it as the local's own (default,
                // empty-string) initializer instead would state a set the
                // program does not have.
                const clang::Expr *WrittenBy = nullptr;
                int Writers = 0;
                std::function<void(const clang::Stmt *)> scanWrites =
                    [&](const clang::Stmt *S) {
                      if (!S)
                        return;
                      if (const auto *Call =
                              clang::dyn_cast<clang::CallExpr>(S)) {
                        if (const clang::FunctionDecl *Fn2 =
                                Call->getDirectCallee()) {
                          unsigned N = std::min<unsigned>(
                              Call->getNumArgs(), Fn2->getNumParams());
                          for (unsigned I = 0; I < N; ++I) {
                            clang::QualType P =
                                Fn2->getParamDecl(I)->getType();
                            if (!P->isLValueReferenceType() ||
                                P.getNonReferenceType().isConstQualified())
                              continue;
                            const auto *Arg =
                                clang::dyn_cast<clang::DeclRefExpr>(
                                    Call->getArg(I)->IgnoreParenImpCasts());
                            if (Arg && Arg->getDecl() == Local) {
                              ++Writers;
                              WrittenBy = Call;
                            }
                          }
                        }
                      }
                      for (const clang::Stmt *Child : S->children())
                        scanWrites(Child);
                    };
                scanWrites(FnBody);
                if (Writers >= 1 && WrittenBy)
                  return WrittenBy;
              }
        if (Local->isLocalVarDecl() && Local->hasInit()) {
          Cursor = Local->getInit();
          continue;
        }
      }
      return nullptr;
    }
    if (const auto *Construct =
            clang::dyn_cast<clang::CXXConstructExpr>(Cursor)) {
      if (Construct->getNumArgs() != 1)
        return nullptr;
      Cursor = Construct->getArg(0);
      continue;
    }
    if (const auto *Cast = clang::dyn_cast<clang::CastExpr>(Cursor)) {
      Cursor = Cast->getSubExpr();
      continue;
    }
    return nullptr;
  }
  return nullptr;
}

/// The CONTAINER expression an element read names — `v[0]`, `v.at(0)`,
/// `v.front()`, `v.back()` — or nullptr when E is not an element read.
/// The subscript adds nothing of its own ([sequence.reqmts] gives it the
/// stored element), so a question about the element is a question about
/// the container.
const clang::Expr *sequenceElementBase(const clang::Expr *E) {
  const clang::Expr *Bare = E->IgnoreImplicit()->IgnoreParenImpCasts();
  if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(Bare);
      Sub && Sub->getOperator() == clang::OO_Subscript &&
      Sub->getNumArgs() == 2)
    return Sub->getArg(0);
  if (const auto *Sub = clang::dyn_cast<clang::ArraySubscriptExpr>(Bare))
    return Sub->getBase();
  if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(Bare)) {
    const clang::CXXMethodDecl *Method = Member->getMethodDecl();
    if (Method && Method->getIdentifier()) {
      llvm::StringRef Name = simpleName(Method);
      if (Name == "at" || Name == "front" || Name == "back")
        return Member->getImplicitObjectArgument();
      // `.string()` on a std::filesystem::path is the path's own text
      // ([fs.path.native.obs]: "Returns: pathname"), adding nothing, so
      // the question passes through to whatever the path came from —
      // which for `dir_listing(d)[0].string()` is the element read
      // underneath.
      if (Name == "string" || Name == "native" || Name == "generic_string" ||
          Name == "u8string")
        return sequenceElementBase(Member->getImplicitObjectArgument());
    }
  }
  return nullptr;
}

/// The sequence local Container names, when every string that reached it
/// before UseLoc came from a `std::getline` loop — the
/// `while (std::getline(in, line)) seq.push_back(line);` shape. nullptr
/// otherwise.
///
/// Read through the container's own initializer as well as its name, so
/// `std::vector<std::string> lines = restore_lines(out);` reaches the
/// loop inside the callee's body. [string.io] bounds nothing about the
/// bytes a stream delivers, so each pushed line — and thus each element
/// — is Σ*.
const clang::VarDecl *getlineFilledSequence(const clang::CompoundStmt &Body,
                                            const clang::Expr *Container,
                                            clang::SourceLocation UseLoc) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Container->IgnoreImplicit()->IgnoreParenImpCasts());
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var)
    return nullptr;

  // The body the fill happened in: this one when the local was filled
  // here, or the callee's when the local took a call's whole result.
  const clang::CompoundStmt *FillBody = &Body;
  if (Var->hasInit()) {
    const clang::Expr *Init = Var->getInit()->IgnoreImplicit();
    for (int Steps = 0; Init && Steps < 6; ++Steps) {
      Init = Init->IgnoreParenImpCasts();
      if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
          Construct && Construct->getNumArgs() == 1) {
        Init = Construct->getArg(0);
        continue;
      }
      break;
    }
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Init)) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      if (!Callee || !Callee->hasBody())
        return nullptr;
      const auto *CalleeBody =
          clang::dyn_cast<clang::CompoundStmt>(Callee->getBody());
      if (!CalleeBody)
        return nullptr;
      FillBody = CalleeBody;
      // Inside the callee, the container is whichever local it returns;
      // the loop search below does not need its name, only that SOME
      // sequence there was filled from getline and returned.
      UseLoc = clang::SourceLocation();
    }
  }

  // A `while (std::getline(...)) { ... push_back(...) }` anywhere in the
  // fill body, with the pushed value being the very string getline
  // wrote.
  bool Found = false;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Found)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        Var->getASTContext().getSourceManager().isBeforeInTranslationUnit(
            UseLoc, S->getBeginLoc()))
      return;
    // Whether a loop's own body pushes into a sequence — the fill itself.
    auto pushesIntoSequence = [&](const clang::Stmt *LoopBody) {
      bool Pushes = false;
      std::function<void(const clang::Stmt *)> scanBody =
          [&](const clang::Stmt *B) {
            if (!B || Pushes)
              return;
            if (const auto *Push =
                    clang::dyn_cast<clang::CXXMemberCallExpr>(B)) {
              const clang::CXXMethodDecl *Method = Push->getMethodDecl();
              if (Method && Method->getIdentifier() &&
                  (Method->getName() == "push_back" ||
                   Method->getName() == "emplace_back"))
                Pushes = true;
            }
            for (const clang::Stmt *Child : B->children())
              scanBody(Child);
          };
      scanBody(LoopBody);
      return Pushes;
    };

    // `while (std::getline(in, line)) seq.push_back(line);` — the lines a
    // stream delivered ([string.io] bounds none of their bytes).
    if (const auto *While = clang::dyn_cast<clang::WhileStmt>(S)) {
      bool IsGetline = false;
      std::function<void(const clang::Stmt *)> scanCond =
          [&](const clang::Stmt *C) {
            if (!C || IsGetline)
              return;
            if (const auto *Call = clang::dyn_cast<clang::CallExpr>(C)) {
              const clang::FunctionDecl *Callee = Call->getDirectCallee();
              if (Callee && Callee->getIdentifier() &&
                  Callee->getName() == "getline")
                IsGetline = true;
            }
            for (const clang::Stmt *Child : C->children())
              scanCond(Child);
          };
      scanCond(While->getCond());
      if (IsGetline && pushesIntoSequence(While->getBody()))
        Found = true;
    }
    // `for (auto& e : std::filesystem::directory_iterator{d})
    //    out.push_back(e.path());` — the entries a DIRECTORY holds.
    // [fs.class.directory.iterator] states the iteration order as
    // unspecified and the entries as whatever the directory contains, so
    // no clause bounds an entry's text: the element is Σ* for the same
    // reason a stream's line is.
    if (const auto *Range = clang::dyn_cast<clang::CXXForRangeStmt>(S)) {
      bool OpaqueRange = false;
      if (const clang::Expr *Init = Range->getRangeInit()) {
        clang::QualType T =
            Init->IgnoreImplicit()->getType().getNonReferenceType();
        if (const clang::CXXRecordDecl *Record = T->getAsCXXRecordDecl()) {
          const std::string Name = Record->getQualifiedNameAsString();
          if (Name == "std::filesystem::directory_iterator" ||
              Name == "std::filesystem::recursive_directory_iterator")
            OpaqueRange = true;
        }
      }
      if (OpaqueRange && pushesIntoSequence(Range->getBody()))
        Found = true;
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(FillBody);
  return Found ? Var : nullptr;
}

/// How the image names an opaque source, for the spelling.
std::string bodilessSourceName(const clang::Expr *Source) {
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Source))
    if (const clang::FunctionDecl *Callee = Call->getDirectCallee())
      return Callee->getNameAsString() +
             " is declared without a body, so its image is every string";
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Source))
    return Ref->getDecl()->getNameAsString() +
           " is an unread parameter, so its image is every string";
  return "the source is unread, so its image is every string";
}

} // namespace

/// The image the guards enclosing this use state for the named string
/// Str — an equality set, a regex_match grammar, a starts_with prefix,
/// a per-position character-class grammar, or a length grammar.
/// std::nullopt when no guard says anything about Str: that is this
/// unit having read nothing, never a fact to refuse against.
///
/// Defined below deriveStringImage, which calls it in two places: for a
/// named local BEFORE recursing into that local's own initializer (a
/// guard states a narrower fact about the value at this use than its
/// origin does), and for a bare name reaching the tail.
static std::optional<StringImage>
guardDerivedStringImage(const clang::ValueDecl *Str,
                        const ConstructionSite &Site);

/// The regex atom ONE OPERAND of a string-composing operation
/// contributes — a concatenation's left or right side, a `std::format`
/// hole, a joined element.
///
/// Read in two steps, both of which are statements about the value
/// rather than about this unit's reading:
///
///   1. The operand's own image, when deriveStringImage states one. A
///      literal contributes exactly its own bytes; a `Code`-typed
///      `.value_` contributes that type's declared pattern.
///   2. Otherwise, Σ* — but ONLY when the operand's own DECLARATION is
///      what leaves it unbounded: an unannotated string parameter, or a
///      call whose callee has no body here. That is the same fact
///      bodilessStringSource already states for a whole flowing value,
///      applied one operand in. An operand of any OTHER shape — a local
///      whose initializer this reader simply has no arm for — states
///      nothing, and the whole composition declines rather than
///      widening an unread value into a claim.
///
/// Defined below deriveStringImage, which it calls.
static std::optional<std::string>
stringOperandAtom(clang::ASTContext &Context, const clang::Expr *Operand,
                  const ConstructionSite &Site);

std::optional<StringImage> deriveStringImage(clang::ASTContext &Context,
                                             const clang::Expr *Init,
                                             const ConstructionSite &Site) {
  const clang::Expr *Peeled = peelConvertingConstruction(Init);

  // A string literal names exactly one value ([lex.string]), so the
  // image is that value itself — the strongest image there is. Reached
  // both directly and through a local initialized from a literal (the
  // DeclRefExpr recursion just below hands its initializer back here).
  if (const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Peeled)) {
    std::string Value = Literal->getString().str();
    return StringImage{Value, std::nullopt, "\"" + Value + "\""};
  }

  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Peeled)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Var->isLocalVarDecl() && Var->hasInit()) {
        // The origin is read FIRST, and its answer is taken when it
        // names ONE EXACT VALUE. `std::string s = "AA";` binds exactly
        // {"AA"} ([lex.string]), and a guard can only remove values
        // from the set a name ranges over — a one-member set has
        // nothing left for any guard to remove, so the guard image is
        // never the narrower statement about it. Taking the guard's
        // image there replaces the value the program computes with the
        // wider set the guard admits: A3.guard.prefix's own
        // `starts_with_inside` binds "AA", and reporting `A·Σ*` for it
        // refuses a value the declared set contains.
        std::optional<StringImage> FromOrigin =
            deriveStringImage(Context, Var->getInit(), Site);
        if (FromOrigin && FromOrigin->ExactValue)
          return FromOrigin;
        // No exact origin. A guard enclosing THIS use then states a
        // narrower fact about the value than its origin does —
        // `std::string text(env);` then `if (text.size() == 2 &&
        // text[0] >= 'A' && ...)` proves the value is in
        // `^[A-Z][A-Z]$` even though env's own source is every string
        // — so the guard image is preferred over the origin's wider
        // grammar.
        if (std::optional<StringImage> Guarded =
                guardDerivedStringImage(Ref->getDecl(), Site))
          return Guarded;
        if (FromOrigin)
          return FromOrigin;
      }
      // A local a per-character case loop wrote holds what that loop
      // appended — one exact value when the loop's source is pinned to
      // one, Σ* when the source's declaration leaves it unbounded.
      if (Var->isLocalVarDecl() && Site.Body) {
        if (std::optional<StringImage> Looped =
                caseLoopResult(Site.Body, Var, Context, Site))
          return Looped;
        // A local a getline filled holds the line the stream delivered
        // — Σ* without its terminator ([string.io]). Read only when the
        // local states NO SOURCE-WRITTEN initializer of its own, so a
        // written initializer stays the better source and this arm never
        // widens it.
        //
        // The test is hasSourceWrittenInitializer, not `!hasInit()`.
        // `std::string s;` — the declaration every getline row spells —
        // is default-initialized ([dcl.init.general]) and carries an
        // IMPLICIT default-constructor CXXConstructExpr as its Init, so
        // `hasInit()` reads true and this arm never fired for the one
        // shape it exists to read. `std::string s{};` and
        // `std::string s = t;` still hold their written source and are
        // left to it.
        if (!hasSourceWrittenInitializer(*Var) &&
            filledByGetline(*Site.Body, Var,
                            Context.getSourceManager(),
                            Site.Value->getBeginLoc()))
          return StringImage{
              std::nullopt, std::string(".*"),
              "string (any string — a line read from input, its "
              "terminator extracted but not appended)"};
      }
    }
  }

  // `oss.str()` on an output string stream holds exactly what was
  // inserted into it. Every insertion in the body is read in order, and
  // the image is their concatenation when every one of them names an
  // exact text.
  if (const auto *StrCall =
          clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    const clang::CXXMethodDecl *Method = StrCall->getMethodDecl();
    if (Method && simpleName(Method) == "str" && StrCall->getNumArgs() == 0 &&
        Site.Body) {
      if (const auto *StreamRef = clang::dyn_cast<clang::DeclRefExpr>(
              StrCall->getImplicitObjectArgument()->IgnoreParenImpCasts())) {
        if (std::optional<std::string> Streamed = streamInsertedText(
                Context, *Site.Body, StreamRef->getDecl(),
                StrCall->getBeginLoc()))
          return StringImage{*Streamed, std::nullopt,
                             "\"" + *Streamed + "\""};
      }
    }
  }

  // Reading a capture group off a match object — `m[1]` — gives text
  // that matched that group's own subexpression ([re.results]: the
  // sub_match at index n holds what the n-th capture group matched), so
  // when the filling regex_match guard names a literal pattern, the
  // group's own source is the image's grammar.
  // `std::string group1 = m[1];` converts the sub_match to a string
  // through sub_match's own conversion operator, so the subscript sits
  // under a member call rather than at the top; step through it.
  const clang::Expr *MaybeSubscript = Peeled;
  if (const auto *Conversion =
          clang::dyn_cast<clang::CXXMemberCallExpr>(MaybeSubscript))
    if (clang::isa_and_nonnull<clang::CXXConversionDecl>(
            Conversion->getMethodDecl()))
      MaybeSubscript = peelConvertingConstruction(
          Conversion->getImplicitObjectArgument());
  if (const auto *Subscript =
          clang::dyn_cast<clang::CXXOperatorCallExpr>(MaybeSubscript)) {
    if (Subscript->getOperator() == clang::OO_Subscript &&
        Subscript->getNumArgs() == 2) {
      const auto *MatchRef = clang::dyn_cast<clang::DeclRefExpr>(
          Subscript->getArg(0)->IgnoreParenImpCasts());
      std::optional<int64_t> Index =
          integerLiteralValue(Subscript->getArg(1)->IgnoreParenImpCasts());
      if (MatchRef && Index) {
        if (std::optional<std::string> Pattern = matchFillingPattern(
                MatchRef->getDecl(), Site.EnclosingConditions)) {
          if (std::optional<std::string> Group =
                  captureGroupSource(*Pattern, *Index))
            return StringImage{std::nullopt, Group, "string (" + *Group + ")"};
        }
      }
      // `keys[0]` over a local string SEQUENCE a range-for filled from a
      // map's keys. The map's key set is stated by its own `m[k] = v`
      // writes, [map.overview] orders the iteration by `less<Key>`, and
      // [container.reqmts] gives the range-for the container's elements in
      // that order — so the element at a literal index is ONE known
      // string, exactly as if it had been written there.
      if (MatchRef && Index && *Index >= 0 && Site.Body) {
        if (const auto *SeqVar =
                clang::dyn_cast<clang::VarDecl>(MatchRef->getDecl())) {
          if (std::optional<std::vector<std::string>> Filled =
                  mapKeysPushedInto(Context, *Site.Body, *SeqVar,
                                    Site.Value->getBeginLoc())) {
            if (static_cast<size_t>(*Index) < Filled->size()) {
              const std::string &Value = (*Filled)[static_cast<size_t>(*Index)];
              StringImage Image;
              Image.Spelling = "{\"" + Value + "\"}";
              Image.SetWire = wordUnionSetWire(std::vector<std::string>{Value});
              return Image;
            }
          }
        }
      }
    }
  }

  // Reading `.value_` off a value whose own type declares a pattern
  // gives a value of that pattern's set — the declaration is the
  // strongest statement there is about what the field holds.
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Peeled)) {
    if (Member->getMemberDecl()->getName() == "value_") {
      const clang::Expr *Base = Member->getBase()->IgnoreParenImpCasts();
      if (std::optional<DeclaredRefinement> BaseDeclared = readDeclaredValidator(
              Context, Base->getType(), Base->getSourceRange())) {
        for (const DeclaredConstraint &Constraint : BaseDeclared->Constraints) {
          if (const auto *BasePattern =
                  std::get_if<PatternConstraint>(&Constraint))
            return StringImage{std::nullopt, BasePattern->RegexText,
                               "string (" + BasePattern->RegexText + ")"};
        }
      }
    }
  }

  if (std::optional<FillConstruction> Fill =
          readFillConstruction(Context, Init, Site)) {
    if (Fill->Char && Fill->CountHi && Fill->CountLo == *Fill->CountHi) {
      return StringImage{std::string(static_cast<size_t>(Fill->CountLo),
                                     *Fill->Char),
                         std::nullopt,
                         "\"" +
                             std::string(static_cast<size_t>(Fill->CountLo),
                                         *Fill->Char) +
                             "\""};
    }
    std::string LengthText =
        Fill->CountHi
            ? (Fill->CountLo == *Fill->CountHi
                   ? std::to_string(Fill->CountLo)
                   : "[" + std::to_string(Fill->CountLo) + ", " +
                         std::to_string(*Fill->CountHi) + "]")
            : "[" + std::to_string(Fill->CountLo) + ", +inf)";
    return StringImage{std::nullopt,
                       anyByteLengthGrammar(Fill->CountLo, Fill->CountHi),
                       "string (length " + LengthText + ")"};
  }

  if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    const clang::CXXMethodDecl *Method = Call->getMethodDecl();
    llvm::StringRef Name = Method ? simpleName(Method) : "";
    // THE POSITIONAL REPLACE. [string.replace]
    // (specifications/cpp/source/strings.tex:4077-4096) states
    // `replace(pos1, n1, s, n2)` exactly: the effective length `xlen`
    // removed is the smaller of `n1` and `size() - pos1`, and the
    // function "replaces the characters in the range [begin() + pos1,
    // begin() + pos1 + xlen) with a copy of the range [s, s + n2)"; the
    // three-argument `replace(pos, n, s)` is that call with
    // `n2 = traits::length(s)` (strings.tex:4110-4116). With a receiver
    // whose own image is one exact value and a literal replacement, the
    // whole result is one exact value — computed here by performing
    // exactly the substitution the clause names.
    //
    // The call answers `*this`, a REFERENCE to the receiver, so the
    // result read here is the receiver's post-call value.
    if (Name == "replace" && Call->getNumArgs() >= 3) {
      std::optional<int64_t> Pos =
          exactSizeValue(Context, Call->getArg(0), Site);
      std::optional<int64_t> RemoveCount =
          exactSizeValue(Context, Call->getArg(1), Site);
      const clang::StringLiteral *Replacement =
          literalStringArgument(Call->getArg(2)->IgnoreParenImpCasts());
      if (Pos && *Pos >= 0 && RemoveCount && *RemoveCount >= 0 && Replacement) {
        if (std::optional<StringImage> Receiver = deriveStringImage(
                Context, Call->getImplicitObjectArgument(), Site)) {
          if (Receiver->ExactValue &&
              static_cast<size_t>(*Pos) <= Receiver->ExactValue->size()) {
            std::string Value = *Receiver->ExactValue;
            size_t Removed =
                std::min(static_cast<size_t>(*RemoveCount),
                         Value.size() - static_cast<size_t>(*Pos));
            Value.replace(static_cast<size_t>(*Pos), Removed,
                          Replacement->getString().str());
            // Carried as the ONE-MEMBER SET the substitution leaves,
            // not as a bare exact value: the transfer's answer is a set
            // the reader computed, and the judge asks containment of it
            // the same way it asks containment of any other derived set
            // — the equality-guard family's own singleton spelling.
            StringImage Image;
            Image.Spelling = "{\"" + Value + "\"}";
            Image.SetWire = wordUnionSetWire(std::vector<std::string>{Value});
            return Image;
          }
        }
      }
    }
    if (Name == "substr" && Call->getNumArgs() >= 1) {
      // Both positions are read through exactSizeValue, which covers the
      // plain integer literal AND the find-family spelling a trim writes
      // ([string.find] decides each endpoint exactly over known bytes).
      std::optional<int64_t> Pos =
          exactSizeValue(Context, Call->getArg(0), Site);
      // A count position the caller did not write is `n = npos`
      // ([string.substr] declares `size_type n = npos`). Measured
      // (`pnpm cpp:ast:dump ... A3.xfer.trim.cpp`,
      // trim_start_literal_inside): clang materializes that default as a
      // SECOND argument — a CXXDefaultArgExpr holding a DeclRefExpr to
      // basic_string::npos, not an IntegerLiteral — so getNumArgs() is 2
      // for `s.substr(pos)` and the written-count test is defaultedness,
      // never the argument count.
      bool CountWritten =
          Call->getNumArgs() >= 2 &&
          !clang::isa<clang::CXXDefaultArgExpr>(Call->getArg(1));
      std::optional<int64_t> N =
          CountWritten ? exactSizeValue(Context, Call->getArg(1), Site)
                       : std::nullopt;
      // With no written count the slice runs to the end of the receiver
      // — exact whenever the receiver is.
      if (Pos && *Pos >= 0 && !CountWritten) {
        if (std::optional<StringImage> Receiver = deriveStringImage(
                Context, Call->getImplicitObjectArgument(), Site)) {
          if (Receiver->ExactValue &&
              static_cast<size_t>(*Pos) <= Receiver->ExactValue->size()) {
            std::string Value =
                Receiver->ExactValue->substr(static_cast<size_t>(*Pos));
            return StringImage{Value, std::nullopt, "\"" + Value + "\""};
          }
        }
      }
      if (Pos && *Pos >= 0 && N && *N >= 0) {
        // When the receiver's own image is one exact value, the slice is
        // that value's own substring ([string.substr]: the result is the
        // rlen characters starting at pos, where rlen is the smaller of
        // n and size() - pos). Only pos <= size() is a defined call, so
        // a pos past the end is left to the receiver's own bounds check
        // and this reader falls back to the length-only image.
        if (std::optional<StringImage> Receiver = deriveStringImage(
                Context, Call->getImplicitObjectArgument(), Site)) {
          if (Receiver->ExactValue &&
              static_cast<size_t>(*Pos) <= Receiver->ExactValue->size()) {
            std::string Value = Receiver->ExactValue->substr(
                static_cast<size_t>(*Pos), static_cast<size_t>(*N));
            return StringImage{Value, std::nullopt, "\"" + Value + "\""};
          }
        }
        // A slice of a chrono-formatted result has the grammar of the
        // positions it covers — the year field of "%FT%TZ" is four
        // digits, not four unread bytes.
        const clang::Expr *Receiver =
            peelConvertingConstruction(Call->getImplicitObjectArgument());
        if (const auto *FormatCall =
                clang::dyn_cast<clang::CallExpr>(Receiver)) {
          if (const ChronoPositions *Form = chronoFormOf(FormatCall)) {
            if (std::optional<std::string> Sliced =
                    chronoSliceGrammar(*Form, *Pos, *N))
              return StringImage{std::nullopt, *Sliced,
                                 "string (" + *Sliced + ")"};
          }
        }
        return StringImage{std::nullopt, anyByteLengthGrammar(*N, *N),
                           "string (length " + std::to_string(*N) + ")"};
      }
    }
  }
  if (const auto *FillCtor =
          clang::dyn_cast<clang::CXXConstructExpr>(Peeled)) {
    const clang::CXXRecordDecl *Record =
        FillCtor->getConstructor()->getParent();
    if (Record && Record->isInStdNamespace() &&
        Record->getName() == "basic_string" && FillCtor->getNumArgs() == 2) {
      std::optional<int64_t> Count =
          integerLiteralValue(FillCtor->getArg(0)->IgnoreParenImpCasts());
      const auto *AtCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          FillCtor->getArg(1)->IgnoreParenImpCasts());
      if (Count && *Count == 1 && AtCall) {
        const clang::CXXMethodDecl *AtMethod = AtCall->getMethodDecl();
        if (AtMethod && simpleName(AtMethod) == "at")
          return StringImage{std::nullopt, anyByteLengthGrammar(1, 1),
                             "string (length 1)"};
      }
    }
  }

  // CONCATENATION. [string.op.plus] states `lhs + rhs` as
  // `basic_string r = lhs; r.append(rhs); return r;`, and
  // [string.append] reduces every append spelling to
  // `append(s, n)` — a copy of the argument's bytes placed after the
  // receiver's, adding and removing nothing. So the result's byte
  // sequence is exactly the left operand's followed by the right
  // operand's, and its SET is the concatenation of the two operands'
  // sets, position for position.
  //
  // Two literals give one value; anything else gives the concatenated
  // GRAMMAR, each operand contributing its own image (an operand whose
  // declaration leaves it unbounded contributes Σ*). Both spellings of
  // the operator are read: a `const char*` right side makes the AST a
  // plain BinaryOperator, two std::string operands make it a
  // CXXOperatorCallExpr.
  {
    const clang::Expr *Left = nullptr;
    const clang::Expr *Right = nullptr;
    if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Peeled)) {
      if (Bin->getOpcode() == clang::BO_Add) {
        Left = Bin->getLHS()->IgnoreParenImpCasts();
        Right = Bin->getRHS()->IgnoreParenImpCasts();
      }
    } else if (const auto *OpCall =
                   clang::dyn_cast<clang::CXXOperatorCallExpr>(Peeled)) {
      if (OpCall->getOperator() == clang::OO_Plus &&
          OpCall->getNumArgs() == 2) {
        Left = OpCall->getArg(0)->IgnoreParenImpCasts();
        Right = OpCall->getArg(1)->IgnoreParenImpCasts();
      }
    }
    // Only a `+` whose RESULT is a basic_string is a concatenation. An
    // integer sum, a duration sum, or any other overloaded `+` that
    // reaches this reader is a different operation, and reading it here
    // would state a set the operation does not produce.
    const clang::CXXRecordDecl *ResultRecord =
        Peeled->getType().getNonReferenceType()->getAsCXXRecordDecl();
    bool ResultIsString = ResultRecord && ResultRecord->isInStdNamespace() &&
                          ResultRecord->getName() == "basic_string";
    if (Left && Right && ResultIsString) {
      const clang::StringLiteral *LeftLiteral = literalStringArgument(Left);
      const clang::StringLiteral *RightLiteral = literalStringArgument(Right);
      if (LeftLiteral && RightLiteral) {
        std::string Value =
            LeftLiteral->getString().str() + RightLiteral->getString().str();
        return StringImage{Value, std::nullopt, "\"" + Value + "\""};
      }
      std::optional<std::string> LeftAtom =
          stringOperandAtom(Context, Left, Site);
      std::optional<std::string> RightAtom =
          stringOperandAtom(Context, Right, Site);
      if (LeftAtom && RightAtom) {
        std::string Grammar = *LeftAtom + *RightAtom;
        return StringImage{std::nullopt, Grammar, "string (" + Grammar + ")"};
      }
    }
  }

  // Accumulating a range of string literals from an empty initial value
  // leaves their concatenation, one known value ([accumulate]).
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Peeled)) {
    if (std::optional<std::string> Joined = accumulatedLiteralText(Call))
      return StringImage{*Joined, std::nullopt, "\"" + *Joined + "\""};
    // The four-argument overload with a join lambda: the elements'
    // texts separated by one written separator ([accumulate] applied to
    // the body joinSeparatorOfLambda reads).
    if (std::optional<std::string> Grammar =
            accumulatedJoinGrammar(Context, Call))
      return StringImage{std::nullopt, *Grammar, "string (" + *Grammar + ")"};
  }

  // `std::regex_replace(s, e, fmt)`. [re.alg.replace]
  // (specifications/cpp/source/text.tex:12163-12204) states the result
  // position by position: every unmatched stretch of the subject is
  // COPIED through (`out = copy(m.prefix().first, m.prefix().second,
  // out)` between matches, and the trailing suffix after the last one),
  // and each match is replaced by the format text.
  //
  // So the result's set follows the SUBJECT's: the copied stretches are
  // the subject's own bytes, and no clause narrows them. With a subject
  // whose declaration leaves it unbounded, the result is Σ* — the
  // widest true claim, and one that still refutes any declared pattern
  // admitting fewer strings. A subject with a narrower image is not
  // answered here: the copied-through stretches carry that image's
  // structure only where the pattern does not match, which this reader
  // does not state.
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Peeled)) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (Callee && simpleName(Callee) == "regex_replace" &&
        Callee->isInStdNamespace() && Call->getNumArgs() >= 3) {
      const clang::Expr *Subject = Call->getArg(0);
      std::optional<std::string> SubjectAtom =
          stringOperandAtom(Context, Subject, Site);
      if (SubjectAtom && *SubjectAtom == "(?:.*)")
        return StringImage{std::nullopt, std::string(".*"),
                           "string (any string — the subject is unread, so "
                           "every copied-through stretch is)"};
    }
  }

  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Peeled)) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (Callee && simpleName(Callee) == "format" && Callee->isInStdNamespace() &&
        Call->getNumArgs() >= 2) {
      const clang::Expr *FmtArg = Call->getArg(0)->IgnoreParenImpCasts();
      const clang::StringLiteral *FmtLiteral = literalStringArgument(FmtArg);
      if (!FmtLiteral) {
        const clang::Expr *Inner = peelConvertingConstruction(FmtArg);
        FmtLiteral = literalStringArgument(Inner);
      }
      if (FmtLiteral) {
        llvm::StringRef Fmt = FmtLiteral->getString();
        // A pad-to-width spec adds copies of ONE fill character around
        // the argument's own text ([format.string.std]), so when both
        // the fill character and the argument's grammar are known, the
        // result's grammar is known too.
        if (std::optional<FillSpec> Pad = readFillSpec(Fmt);
            Pad && Call->getNumArgs() == 2) {
          const clang::Expr *Padded = Call->getArg(1)->IgnoreParenImpCasts();
          if (std::optional<StringImage> Argument =
                  deriveStringImage(Context, Padded, Site)) {
            if (Argument->ExactValue) {
              // Both the text and the padding are known: the whole
              // result is one value. Width counts char-like objects
              // ([format.string.std] measures the estimated field width
              // in code units for a char-typed format), which for this
              // ASCII text is size() itself.
              std::string Value = *Argument->ExactValue;
              int64_t Missing =
                  Pad->Width - static_cast<int64_t>(Value.size());
              if (Missing > 0) {
                std::string Filler(static_cast<size_t>(Missing), Pad->Fill);
                if (Pad->Align == '<')
                  Value = Value + Filler;
                else if (Pad->Align == '>')
                  Value = Filler + Value;
                else
                  Value = std::string(static_cast<size_t>(Missing / 2),
                                      Pad->Fill) +
                          Value +
                          std::string(
                              static_cast<size_t>(Missing - Missing / 2),
                              Pad->Fill);
              }
              return StringImage{Value, std::nullopt, "\"" + Value + "\""};
            }
            // The text is a grammar rather than one value: the result is
            // that grammar with fill characters on either side, which is
            // stated exactly when the fill character is itself in the
            // argument's own alphabet.
            if (Argument->GrammarSource) {
              // The argument's grammar may carry its own anchors; they
              // describe the argument's ends, not the padded result's,
              // so they come off before the fill runs are joined on.
              llvm::StringRef Bare(*Argument->GrammarSource);
              Bare.consume_front("^");
              Bare.consume_back("$");
              std::string Inner = "(?:" + Bare.str() + ")";
              std::string FillAtom(1, Pad->Fill);
              if (llvm::StringRef("\\^$.|?*+()[]{}").contains(Pad->Fill))
                FillAtom = "\\" + FillAtom;
              std::string Grammar = FillAtom + "*" + Inner + FillAtom + "*";
              return StringImage{std::nullopt, Grammar,
                                 "string (" + Grammar + ")"};
            }
          }
        }
        // A FLOATING-POINT argument under the default or fixed
        // presentation. [format.string.std]'s own type table
        // (specifications/cpp/source/text.tex 6616-6651) states each as
        // a to_chars call, and [charconv.to.chars] (text.tex 112-129,
        // 168-186) states what that call writes — so a float set the
        // float ladder already derives has a fully stated result text.
        // An argument pinned to ONE value gives one result string; a
        // whole finite window under a fixed precision gives the decimal
        // grammar that precision writes. Without this arm every
        // `std::format` over a double reached the judge's own decline
        // and the site went undetermined for want of a reader, though
        // both the clause and the argument's set were in hand.
        if (std::optional<FloatPresentation> Presentation =
                readFloatPresentation(Fmt);
            Presentation && Call->getNumArgs() == 2 &&
            Call->getArg(1)->getType()->isFloatingType()) {
          std::optional<FloatSet> Argument =
              transferFloat(Context, Site, Call->getArg(1));
          // A format argument is an OPERAND of the call, not a value
          // standing in a declared position — and the float ladder
          // refuses a bare parameter at its own root by design
          // (FloatTransfer.cpp's Depth == 0 arm hands that position to
          // the guard family). Measured with a two-spelling probe
          // through this checker: `std::format("{:.2f}", 0.5)` gave
          // "0.50" while `std::format("{:.2f}", x)` under
          // `if (x >= 0 && x <= 1)` answered nothing at all. The
          // operand reader is the one that states a two-sided-guarded
          // parameter's window, so it answers where the root ladder
          // declines.
          if (!Argument && Site.Body) {
            std::vector<const clang::Expr *> TrueConditions;
            for (const GuardFact &Fact : Site.EnclosingConditions)
              if (Fact.Truth)
                TrueConditions.push_back(Fact.Cond);
            if (std::optional<FloatWindow> Operand = floatOperandWindow(
                    Context, *Site.Body, Call->getArg(1), TrueConditions))
              Argument = finiteFloatSet(*Operand);
          }
          if (Argument) {
            if (Argument->onlyFinite()) {
              bool OneValue = Argument->Window.Lo == Argument->Window.Hi;
              if (OneValue) {
                std::optional<std::string> Text =
                    Presentation->Fixed
                        ? fixedPrecisionText(Argument->Window.Lo,
                                             Presentation->Precision)
                        : shortestRoundTripText(Argument->Window.Lo);
                if (Text)
                  return StringImage{*Text, std::nullopt, "\"" + *Text + "\""};
              } else if (Presentation->Fixed) {
                // The default presentation over a WINDOW is not one
                // grammar this reader states — the shortest form switches
                // between the `f` and `e` styles at the magnitudes
                // [charconv.to.chars] names, and its digit count varies
                // value by value. The FIXED form does not: every member
                // of the window writes the same shape.
                std::string Grammar = fixedPrecisionGrammar(
                    Presentation->Precision, Argument->Window.Lo < 0);
                return StringImage{std::nullopt, Grammar,
                                   "string (" + Grammar + ")"};
              }
            }
          }
        }
        // A recognized chrono form taken WHOLE. The four fixed-width
        // forms and `%Y` each state their own result grammar for ANY
        // argument value ([time.format.spec]'s conversion-specifier
        // table), so the format call alone has an image — no substr
        // around it, and no narrowing of the chrono argument, is
        // required. Without this arm a `std::format("{:%F}", ymd)`
        // flowing into a declared pattern reached the judge's own
        // decline, and a refutation the clause fully states went
        // unreported.
        if (const ChronoPositions *Form = chronoFormOf(Call)) {
          if (std::optional<std::string> Grammar = chronoWholeGrammar(*Form))
            return StringImage{std::nullopt, *Grammar,
                               "string (" + *Grammar + ")"};
        }

        std::vector<std::string> ArgTexts;
        bool AllLiteral = true;
        for (unsigned I = 1; I < Call->getNumArgs(); ++I) {
          const clang::StringLiteral *ArgLiteral =
              literalStringArgument(Call->getArg(I)->IgnoreParenImpCasts());
          if (!ArgLiteral) {
            AllLiteral = false;
            break;
          }
          ArgTexts.push_back(ArgLiteral->getString().str());
        }
        if (AllLiteral) {
          std::string Value;
          size_t ArgIndex = 0;
          bool Malformed = false;
          for (size_t I = 0; I < Fmt.size();) {
            if (Fmt[I] == '{' && I + 1 < Fmt.size() && Fmt[I + 1] == '}') {
              if (ArgIndex >= ArgTexts.size()) {
                Malformed = true;
                break;
              }
              Value += ArgTexts[ArgIndex++];
              I += 2;
              continue;
            }
            Value += Fmt[I];
            ++I;
          }
          if (!Malformed && ArgIndex == ArgTexts.size())
            return StringImage{Value, std::nullopt, "\"" + Value + "\""};
        }

        // A `{}`-only format string whose HOLES are not all literals.
        // [format.string.general] states the whole result position by
        // position: "Each character that is not part of a replacement
        // field or an escape sequence is copied unchanged to the
        // output", and each replacement field is replaced by its own
        // argument's formatted text. So the result's set is the
        // concatenation of the literal runs — which spell themselves —
        // with each hole's own set, in written order.
        //
        // Three argument kinds have a set this reader states from the
        // clauses, all under the DEFAULT presentation `{}`:
        //   - a string argument: its own image, Σ* when its declaration
        //     is what leaves it unbounded;
        //   - a bool: exactly {"true", "false"} — [format.type.bool]
        //     (specifications/cpp/source/text.tex:6554-6559) states type
        //     none as "Copies textual representation, either true or
        //     false, to the output";
        //   - a sequence: range_formatter's own exposition-only members
        //     ([format.range.formatter], text.tex:7946-7949) fix the
        //     separator at ", " and the brackets at "[" and "]", so the
        //     result opens with '[', closes with ']', and carries the
        //     elements' texts separated by ", ".
        // Any other argument kind leaves the whole call unread.
        {
          std::vector<std::string> HoleGrammars;
          bool EveryHoleRead = true;
          for (unsigned I = 1; I < Call->getNumArgs(); ++I) {
            const clang::Expr *Arg = Call->getArg(I)->IgnoreParenImpCasts();
            clang::QualType ArgType = Arg->getType();
            if (ArgType->isBooleanType()) {
              HoleGrammars.push_back("(?:true|false)");
              continue;
            }
            if (std::optional<std::string> Atom =
                    stringOperandAtom(Context, Arg, Site)) {
              HoleGrammars.push_back(*Atom);
              continue;
            }
            if (const clang::CXXRecordDecl *Record =
                    ArgType->getAsCXXRecordDecl()) {
              // A standard sequence container prints through
              // range_formatter's own bracket-and-separator shape. Only
              // the SHAPE is claimed here — the elements' own texts are
              // left as Σ*, so the result is bracketed text of some
              // length rather than a pinned value, which is enough to
              // refute a pattern that admits no bracket.
              llvm::StringRef Name = Record->getName();
              if (Record->isInStdNamespace() &&
                  (Name == "vector" || Name == "array" || Name == "deque" ||
                   Name == "list" || Name == "set")) {
                HoleGrammars.push_back("(?:\\[.*\\])");
                continue;
              }
            }
            EveryHoleRead = false;
            break;
          }
          if (EveryHoleRead && !HoleGrammars.empty()) {
            std::string Grammar;
            size_t HoleIndex = 0;
            bool Malformed = false;
            for (size_t I = 0; I < Fmt.size();) {
              if (Fmt[I] == '{' && I + 1 < Fmt.size() && Fmt[I + 1] == '}') {
                if (HoleIndex >= HoleGrammars.size()) {
                  Malformed = true;
                  break;
                }
                Grammar += HoleGrammars[HoleIndex++];
                I += 2;
                continue;
              }
              // A brace that is not a `{}` hole is a spec this reader
              // has not read — the arms above own every spec it does.
              if (Fmt[I] == '{' || Fmt[I] == '}') {
                Malformed = true;
                break;
              }
              Grammar += literalByteAtom(Fmt[I]);
              ++I;
            }
            if (!Malformed && HoleIndex == HoleGrammars.size())
              return StringImage{std::nullopt, Grammar,
                                 "string (" + Grammar + ")"};
          }
        }
      }
    }
  }

  if (const auto *StrCall = clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    const clang::CXXMethodDecl *StrMethod = StrCall->getMethodDecl();
    // `str()` on a sub_match takes no written argument, but the match
    // object's own `str(size_type n = 0)` ([re.results.form]) carries a
    // defaulted index, which clang materializes as a CXXDefaultArgExpr
    // argument. Measured with `pnpm cpp:ast:dump` on
    // e2e/membership/A3.xfer.matchall: `it->str()` is a member call with
    // one CXXDefaultArgExpr holding the literal 0. Both spellings name
    // group 0, so a written-argument-free call is read either way.
    bool StrArgsAreDefaulted = true;
    for (unsigned I = 0; I < StrCall->getNumArgs(); ++I)
      if (!clang::isa<clang::CXXDefaultArgExpr>(StrCall->getArg(I))) {
        StrArgsAreDefaulted = false;
        break;
      }
    if (StrMethod && simpleName(StrMethod) == "str" && StrArgsAreDefaulted) {
      const clang::Expr *ObjectArg =
          StrCall->getImplicitObjectArgument()->IgnoreParenImpCasts();
      // `it->str()` calls the iterator's own operator->, which yields a
      // POINTER; clang then spells the member access as a dereference of
      // that pointer, so step through the deref to reach the operator
      // call itself.
      if (const auto *Deref =
              clang::dyn_cast<clang::UnaryOperator>(ObjectArg))
        if (Deref->getOpcode() == clang::UO_Deref)
          ObjectArg = Deref->getSubExpr()->IgnoreParenImpCasts();
      // The match is reached as `(*it).str()` or as `it->str()`; both
      // spellings name the same match object, so both dereference
      // operators are read here ([re.regiter] gives the iterator both).
      const auto *DerefCall =
          clang::dyn_cast<clang::CXXOperatorCallExpr>(ObjectArg);
      if (DerefCall &&
          (DerefCall->getOperator() == clang::OO_Star ||
           DerefCall->getOperator() == clang::OO_Arrow) &&
          DerefCall->getNumArgs() == 1) {
        const auto *IterRef = clang::dyn_cast<clang::DeclRefExpr>(
            DerefCall->getArg(0)->IgnoreParenImpCasts());
        const clang::VarDecl *IterVar =
            IterRef ? clang::dyn_cast<clang::VarDecl>(IterRef->getDecl())
                    : nullptr;
        const clang::Expr *IterInit =
            IterVar && IterVar->hasInit()
                ? peelConvertingConstruction(IterVar->getInit())
                : nullptr;
        if (IterInit) {
          if (const auto *AliasRef =
                  clang::dyn_cast<clang::DeclRefExpr>(IterInit)) {
            if (const auto *AliasVar =
                    clang::dyn_cast<clang::VarDecl>(AliasRef->getDecl()))
              if (AliasVar->hasInit())
                IterInit = peelConvertingConstruction(AliasVar->getInit());
          }
        }
        const auto *IterConstruct =
            IterInit ? clang::dyn_cast<clang::CXXConstructExpr>(IterInit)
                     : nullptr;
        if (IterConstruct && IterConstruct->getNumArgs() >= 3) {
          const clang::Expr *PatternArg =
              peelConvertingConstruction(IterConstruct->getArg(2));
          const clang::StringLiteral *PatternLiteral =
              literalStringArgument(PatternArg);
          if (!PatternLiteral) {
            if (const auto *PatternRef = clang::dyn_cast<clang::DeclRefExpr>(
                    PatternArg->IgnoreParenImpCasts()))
              if (const auto *PatternVar =
                      clang::dyn_cast<clang::VarDecl>(PatternRef->getDecl()))
                if (PatternVar->hasInit()) {
                  const clang::Expr *PatternInit =
                      peelConvertingConstruction(PatternVar->getInit());
                  PatternLiteral = literalStringArgument(PatternInit);
                  // `std::regex letters("[A-Z]{2}")` constructs with the
                  // written pattern plus a defaulted flag_type
                  // ([re.regex.construct]), so the construct has two
                  // arguments and the general peel — which descends only
                  // a one-argument construction — stops at it. Measured
                  // with `pnpm cpp:ast:dump` on
                  // e2e/membership/A3.xfer.matchall. The first argument
                  // is the pattern text; read it directly.
                  if (!PatternLiteral)
                    if (const auto *RegexCtor =
                            clang::dyn_cast<clang::CXXConstructExpr>(
                                PatternInit))
                      if (RegexCtor->getNumArgs() >= 1)
                        PatternLiteral =
                            literalStringArgument(RegexCtor->getArg(0));
                }
          }
          if (PatternLiteral && !PatternLiteral->getString().contains('('))
            return StringImage{std::nullopt, PatternLiteral->getString().str(),
                               "string (" + PatternLiteral->getString().str() +
                                   ")"};
        }
      }
    }
  }

  if (const clang::ValueDecl *Str = stringValueDecl(Peeled)) {
    if (std::optional<StringImage> Guarded =
            guardDerivedStringImage(Str, Site))
      return Guarded;
  }

  // A string built from a DECLARED-BODILESS source — `std::string(
  // std::getenv("X"))`, `unread_string()` — is Σ*, and that is a fact
  // DERIVED about the value, not this unit's ignorance: the callee's
  // own declaration states the return type and nothing narrower, so
  // every string is in the image. Read AFTER the guard-derived image
  // above, which states a narrower fact when the guards narrow one.
  if (const clang::Expr *Source = bodilessStringSource(Init))
    return StringImage{std::nullopt, std::string(".*"),
                       "string (any string — " + bodilessSourceName(Source) +
                           ")"};

  // One ELEMENT of a sequence the program filled from a source no clause
  // bounds — the lines a stream delivered
  // (`while (std::getline(in, line)) lines.push_back(line);`,
  // [string.io]) or the entries a directory holds
  // (`for (auto& e : directory_iterator{d}) out.push_back(e.path());`,
  // [fs.class.directory.iterator]). Neither clause says anything about
  // the bytes, so every element is Σ*.
  //
  // This is a fact about the VALUE, the same kind bodilessStringSource
  // states: the source's own contract is what leaves the bytes
  // unbounded, not this unit's reading. Without it an element read of
  // such a sequence reached the sink with no image at all, and the
  // judgment declined where the value is fully stated.
  if (Site.Body)
    if (const clang::Expr *Container = sequenceElementBase(Init))
      if (const clang::VarDecl *Filled = getlineFilledSequence(
              *Site.Body, Container, Init->getBeginLoc()))
        return StringImage{std::nullopt, std::string(".*"),
                           "string (any string — " +
                               Filled->getNameAsString() +
                               " is filled from a source no clause bounds)"};

  return std::nullopt;
}

static std::optional<std::string>
stringOperandAtom(clang::ASTContext &Context, const clang::Expr *Operand,
                  const ConstructionSite &Site) {
  if (!Operand)
    return std::nullopt;
  // Only a TEXT operand has a string image at all. A `char*`, a
  // std::string, or a declared Validator over one qualifies; an int or
  // a double reaching here is a different argument kind, and answering
  // Σ* for it would state a set WIDER than its true image — which,
  // against a declared pattern, turns a value the program satisfies
  // into a refusal.
  clang::QualType Bare = Operand->getType().getNonReferenceType();
  clang::QualType Pointee = Bare->isPointerType()   ? Bare->getPointeeType()
                            : Bare->isArrayType()
                                ? Context.getAsArrayType(Bare)->getElementType()
                                : clang::QualType();
  bool IsText = Bare->isAnyCharacterType() ||
                (!Pointee.isNull() && Pointee->isAnyCharacterType());
  if (const clang::CXXRecordDecl *Record = Bare->getAsCXXRecordDecl())
    IsText = IsText || (Record->isInStdNamespace() &&
                        Record->getName() == "basic_string") ||
             readDeclaredValidator(Context, Bare, Operand->getSourceRange())
                 .has_value();
  if (!IsText)
    return std::nullopt;
  if (std::optional<StringImage> Own =
          deriveStringImage(Context, Operand, Site))
    if (std::optional<std::string> Atom = grammarAtomOf(*Own))
      return Atom;
  // Nothing narrowed it. Σ* is the operand's own image only when its
  // DECLARATION is what leaves it that wide — the same reading the
  // whole-value tail already takes.
  if (bodilessStringSource(Operand))
    return std::string("(?:.*)");
  return std::nullopt;
}

static std::optional<StringImage>
guardDerivedStringImage(const clang::ValueDecl *Str,
                        const ConstructionSite &Site) {
  {
    if (std::optional<std::vector<std::string>> Literals =
            equalityGuardLiterals(Str, Site.EnclosingConditions)) {
      if (Literals->size() == 1) {
        return StringImage{Literals->front(), std::nullopt,
                           "\"" + Literals->front() + "\""};
      }
      std::string Spelling = "{";
      for (size_t I = 0; I < Literals->size(); ++I) {
        if (I != 0)
          Spelling += ", ";
        Spelling += "\"" + (*Literals)[I] + "\"";
      }
      Spelling += "}";
      StringImage Image;
      Image.Spelling = Spelling;
      Image.SetWire = wordUnionSetWire(*Literals);
      return Image;
    }
    if (std::optional<std::string> RegexGrammar =
            regexMatchGuardGrammar(Str, Site.EnclosingConditions))
      return StringImage{std::nullopt, RegexGrammar,
                         "string (" + *RegexGrammar + ")"};
    if (std::optional<std::string> PrefixGrammar =
            startsWithGuardGrammar(Str, Site.EnclosingConditions))
      return StringImage{std::nullopt, PrefixGrammar,
                         "string (" +
                             PrefixGrammar->substr(0, PrefixGrammar->size() - 2) +
                             "·Σ*)"};
    int64_t Lo = 0;
    std::optional<int64_t> Hi;
    narrowLengthByConditions(Str, Site.EnclosingConditions, Lo, Hi);
    // With the length pinned to one value, the same guards may also
    // state a byte window at every position — `text.size() == 2 &&
    // text[0] >= 'A' && text[0] <= 'Z' && text[1] >= 'A' && text[1] <=
    // 'Z'` proves the value is in `^[A-Z][A-Z]$`, a far narrower set
    // than the `.{2}` the length alone gives. Read before the
    // length-only grammar below, since a length-only image REFUSES
    // every narrower declared pattern (`.{2}` is a subset of no
    // character-restricted pattern of the same length) and would turn
    // a fully-guarded in-set value into a refusal.
    if (Hi && Lo == *Hi) {
      if (std::optional<std::string> CharGrammar = characterClassGuardGrammar(
              Str, Site.EnclosingConditions, Lo))
        return StringImage{std::nullopt, CharGrammar,
                           "string (" + *CharGrammar + ")"};
    }
    // Nothing along the way said anything about this string: no literal,
    // no equality guard, no regex guard, no length guard. "Any string"
    // is not a fact DERIVED about the value — it is this unit having
    // read nothing, and returning it as an image would let the judge
    // REFUTE a value it never determined (`.*` is a subset of no
    // narrower pattern, so every declared pattern refuses it). A value
    // whose set is unknown is undetermined, never refused.
    if (Lo == 0 && !Hi)
      return std::nullopt;
    std::string Spelling =
        Hi ? (Lo == *Hi ? "string (length " + std::to_string(Lo) + ")"
                        : "string (length [" + std::to_string(Lo) + ", " +
                              std::to_string(*Hi) + "])")
           : "string (length [" + std::to_string(Lo) + ", inf))";
    return StringImage{std::nullopt, anyByteLengthGrammar(Lo, Hi), Spelling};
  }
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
