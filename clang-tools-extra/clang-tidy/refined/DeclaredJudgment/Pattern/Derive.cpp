#include "DeclaredJudgment/Pattern/Derive.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/Pattern/Fill.h"
#include "DeclaredJudgment/Pattern/LengthGuards.h"
#include "DeclaredJudgment/Pattern/StringImage.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
#include "WindowNarrowing.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/StmtCXX.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <functional>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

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
};

const ChronoPositions ChronoForms[] = {
    {"{:%F}", "dddd-dd-dd", "0000-00-00"},
    {"{:%T}", "dd:dd:dd", "00:00:00"},
    {"{:%FT%T}", "dddd-dd-ddTdd:dd:dd", "0000-00-00T00:00:00"},
    {"{:%FT%TZ}", "dddd-dd-ddTdd:dd:ddZ", "0000-00-00T00:00:00Z"},
};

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

/// The exact text a `for (char ch : <source>) out.push_back(toupper(ch));`
/// loop leaves in Out, when the source string's own image is one exact
/// value. Returns nothing for any other loop body — a loop that appends
/// anything else, or over a source with no exact image, states no exact
/// result.
std::optional<std::string> caseLoopResult(const clang::CompoundStmt *Body,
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
    std::optional<StringImage> Source =
        deriveStringImage(Context, Loop->getRangeInit(), Site);
    if (!Source || !Source->ExactValue)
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
    std::string Result;
    for (char C : *Source->ExactValue)
      Result += static_cast<char>(
          caseMappedByte(static_cast<unsigned char>(C), ToUpper));
    return Result;
  }
  return std::nullopt;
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

} // namespace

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
        if (std::optional<StringImage> Referenced =
                deriveStringImage(Context, Var->getInit(), Site))
          return Referenced;
      }
      // A local a per-character case loop wrote holds exactly what that
      // loop appended, when the loop's source has an exact image.
      if (Var->isLocalVarDecl() && Site.Body) {
        if (std::optional<std::string> Looped =
                caseLoopResult(Site.Body, Var, Context, Site))
          return StringImage{*Looped, std::nullopt, "\"" + *Looped + "\""};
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

  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Peeled)) {
    if (Bin->getOpcode() == clang::BO_Add) {
      const clang::StringLiteral *Left =
          literalStringArgument(Bin->getLHS()->IgnoreParenImpCasts());
      const clang::StringLiteral *Right =
          literalStringArgument(Bin->getRHS()->IgnoreParenImpCasts());
      if (Left && Right) {
        std::string Value = Left->getString().str() + Right->getString().str();
        return StringImage{Value, std::nullopt, "\"" + Value + "\""};
      }
    }
  }
  if (const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(Peeled)) {
    if (OpCall->getOperator() == clang::OO_Plus && OpCall->getNumArgs() == 2) {
      const clang::StringLiteral *Left =
          literalStringArgument(OpCall->getArg(0)->IgnoreParenImpCasts());
      const clang::StringLiteral *Right =
          literalStringArgument(OpCall->getArg(1)->IgnoreParenImpCasts());
      if (Left && Right) {
        std::string Value = Left->getString().str() + Right->getString().str();
        return StringImage{Value, std::nullopt, "\"" + Value + "\""};
      }
    }
  }

  // Accumulating a range of string literals from an empty initial value
  // leaves their concatenation, one known value ([accumulate]).
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Peeled)) {
    if (std::optional<std::string> Joined = accumulatedLiteralText(Call))
      return StringImage{*Joined, std::nullopt, "\"" + *Joined + "\""};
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

  return std::nullopt;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
