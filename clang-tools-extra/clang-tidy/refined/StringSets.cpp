//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "StringSets.h"
#include "DeclNames.h"
#include "KernelSeam.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <cctype>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// A wire-building failure this file's grammar reader declines rather
/// than guesses at — mirrors regex_compiler.go's UnsupportedPattern, one
/// message string carried up through every reader function.
struct Unsupported {
  std::string Message;
};

/// The result of compiling a pattern's supported subset: either a wire
/// literal for the RefinedSet the pattern denotes, or a decline message —
/// FormatGrammar's own GrammarResult (regex_compiler.go), restated as a
/// two-branch struct rather than an exception, since this reader is
/// hand-written recursive descent with no exception machinery threaded
/// through it (the same no-throw discipline every other refined/ unit's
/// AST walk already keeps).
struct GrammarResult {
  std::string Wire; // valid only when Ok
  std::string DeclineMessage;
  bool Ok = false;
};

/// One wire-building step's own result: Ok and a Wire, or a propagated
/// Unsupported. Every reader function below returns this rather than
/// throwing, threading a decline up to FormatGrammar's own caller.
struct ReadResult {
  std::string Wire;
  std::optional<Unsupported> Failure;

  bool ok() const { return !Failure.has_value(); }
};

ReadResult ok(std::string Wire) { return ReadResult{std::move(Wire), std::nullopt}; }
ReadResult fail(std::string Message) {
  return ReadResult{"", Unsupported{std::move(Message)}};
}

/// A oneOf wire over the single byte B — `one([]float64{cp})`'s C++ twin,
/// at the byte alphabet str.1 rules for plain `char` rather than JS's
/// Unicode-scalar-value alphabet.
std::string oneOfByteWire(int Byte) {
  return R"({"form":"oneOf","w":[{"num":)" + std::to_string(Byte) +
         R"(,"exp":0}]})";
}

/// The atLeast/atMost integer-range wire over [Lo, Hi] — codeRange's C++
/// twin (regex_compiler.go), wrapped in the same `{"forms":[...]}`
/// intersection envelope every RefinedSet wire carries (encodeSet,
/// boundary/encode_sets.lean:117-118).
std::string byteRangeSetWire(int Lo, int Hi) {
  return R"({"forms":[{"form":"integer"},{"form":"atLeast","a":{"num":)" +
         std::to_string(Lo) +
         R"(,"exp":0}},{"form":"atMost","a":{"num":)" + std::to_string(Hi) +
         R"(,"exp":0}}]})";
}

/// A oneOf wire wrapped in the one-form intersection envelope, for use
/// wherever a full RefinedSet (not a bare Refinement form) is needed.
std::string oneOfByteSetWire(int Byte) {
  return R"({"forms":[)" + oneOfByteWire(Byte) + "]}";
}

std::string unionSetWire(const std::string &A, const std::string &B) {
  return R"({"forms":[{"form":"union","A":)" + A + R"(,"B":)" + B + "}]}";
}

std::string differenceSetWire(const std::string &A, const std::string &B) {
  return R"({"forms":[{"form":"difference","A":)" + A + R"(,"B":)" + B + "}]}";
}

std::string concatenationSetWire(const std::string &A, const std::string &B) {
  return R"({"forms":[{"form":"concatenation","A":)" + A + R"(,"B":)" + B +
         "}]}";
}

std::string starSetWire(const std::string &A) {
  return R"({"forms":[{"form":"star","A":)" + A + "}]}";
}

std::string repeatSetWire(const std::string &A, int Lo,
                           std::optional<int> Hi) {
  std::string Wire = R"({"forms":[{"form":"repeat","A":)" + A +
                      R"(,"lo":)" + std::to_string(Lo);
  if (Hi)
    Wire += R"(,"hi":)" + std::to_string(*Hi);
  Wire += "}]}";
  return Wire;
}

/// Bytes is the full char alphabet — codeRange(0,255)'s C++ twin, str.1's
/// [0,255] window read unconditionally here (the SIGNED [-128,127]
/// reading is a per-target premise over what a byte's decimal spelling
/// MEANS, not over which 256 distinct bit patterns exist; the grammar
/// compiles over bit patterns, matching StringLiteral::getCodeUnit's own
/// unsigned byte reading, str.1's char8_t path).
std::string bytesSetWire() { return byteRangeSetWire(0, 255); }

/// ByteStrings is Strings' C++ twin: Bytes* — every finite byte sequence.
std::string byteStringsSetWire() { return starSetWire(bytesSetWire()); }

const std::string DigitsWire = byteRangeSetWire('0', '9');

std::string wordSetWire() {
  std::string Upper = byteRangeSetWire('A', 'Z');
  std::string LowerOrUnderscore =
      unionSetWire(byteRangeSetWire('a', 'z'), oneOfByteSetWire('_'));
  return unionSetWire(unionSetWire(DigitsWire, Upper), LowerOrUnderscore);
}

std::string spaceSetWire() {
  // one([]float64{0x20, 0x09, 0x0A, 0x0D, 0x0B, 0x0C}) -- regexSpace's own
  // six-member set, folded as nested unions of one-byte oneOfs (a single
  // multi-member oneOf wire would work too; nested unions keep this
  // reader's every branch the same two-argument shape).
  std::string Set = oneOfByteSetWire(0x20);
  for (int B : {0x09, 0x0A, 0x0D, 0x0B, 0x0C})
    Set = unionSetWire(Set, oneOfByteSetWire(B));
  return Set;
}

/// A recursive-descent reader over a pattern's runes, the byte-alphabet
/// twin of regex_compiler.go's regexReader -- iterates BYTES (an
/// ECMAScript-syntax std::regex pattern read as a literal C string
/// literal is itself an ordinary char sequence; there is no separate
/// UTF-16-vs-code-point distinction for a byte-alphabet grammar the way
/// JS's u/v flags require).
class RegexReader {
public:
  explicit RegexReader(llvm::StringRef Source) : Source(Source) {}

  bool done() const { return I >= Source.size(); }
  char peek() const { return done() ? '\0' : Source[I]; }
  char peekAt(size_t Offset) const {
    return I + Offset >= Source.size() ? '\0' : Source[I + Offset];
  }
  char next() {
    if (done())
      return '\0';
    return Source[I++];
  }
  bool take(char C) {
    if (peek() == C) {
      ++I;
      return true;
    }
    return false;
  }

  /// alternation: sequence ('|' sequence)*
  ReadResult alternation() {
    ReadResult First = sequence();
    if (!First.ok())
      return First;
    std::string Set = First.Wire;
    while (take('|')) {
      ReadResult Next = sequence();
      if (!Next.ok())
        return Next;
      Set = unionSetWire(Set, Next.Wire);
    }
    return ok(Set);
  }

  ReadResult sequence() {
    std::vector<std::string> Parts;
    while (!done() && peek() != '|' && peek() != ')') {
      ReadResult Part = quantified();
      if (!Part.ok())
        return Part;
      Parts.push_back(Part.Wire);
    }
    if (Parts.empty())
      return ok(R"({"forms":[{"form":"emptyTuple"}]})");
    std::string Set = Parts.back();
    for (size_t K = Parts.size() - 1; K-- > 0;)
      Set = concatenationSetWire(Parts[K], Set);
    return ok(Set);
  }

  ReadResult quantified() {
    ReadResult Atom = atom();
    if (!Atom.ok())
      return Atom;
    if (take('*'))
      return ok(repeatSetWire(Atom.Wire, 0, std::nullopt));
    if (take('+'))
      return ok(repeatSetWire(Atom.Wire, 1, std::nullopt));
    if (take('?'))
      return ok(repeatSetWire(Atom.Wire, 0, 1));
    if (peek() == '{')
      return counted(Atom.Wire);
    return Atom;
  }

  ReadResult counted(const std::string &AtomWire) {
    next(); // '{'
    std::string Digits;
    while (isdigit(static_cast<unsigned char>(peek())))
      Digits += next();
    if (Digits.empty())
      return fail("a counted quantifier needs a count");
    int Lo = std::stoi(Digits);
    if (take('}'))
      return ok(repeatSetWire(AtomWire, Lo, Lo));
    if (!take(','))
      return fail("malformed counted quantifier");
    if (take('}'))
      return ok(repeatSetWire(AtomWire, Lo, std::nullopt));
    std::string Upper;
    while (isdigit(static_cast<unsigned char>(peek())))
      Upper += next();
    if (Upper.empty() || !take('}'))
      return fail("malformed counted quantifier");
    return ok(repeatSetWire(AtomWire, Lo, std::stoi(Upper)));
  }

  ReadResult atom() {
    char C = next();
    if (C == '(') {
      if (peek() == '?') {
        next();
        if (take(':')) {
          ReadResult Inner = alternation();
          if (!Inner.ok())
            return Inner;
          if (!take(')'))
            return fail("unclosed group");
          return Inner;
        }
        return fail(
            "lookaround and special groups do not denote regular languages");
      }
      ReadResult Inner = alternation();
      if (!Inner.ok())
        return Inner;
      if (!take(')'))
        return fail("unclosed group");
      return Inner;
    }
    if (C == '[')
      return characterClass();
    if (C == '.')
      // an unflagged dot: any byte except the line terminators \n \r
      // (regexTerminators' LS/PS members are astral of a byte alphabet's
      // 0..255 range, so only \n/\r are excluded here).
      return ok(differenceSetWire(
          bytesSetWire(),
          unionSetWire(oneOfByteSetWire(0x0A), oneOfByteSetWire(0x0D))));
    if (C == '\\')
      return escape(next());
    if (llvm::StringRef("*+?{}()|]").contains(C))
      return fail(std::string("unexpected '") + C + "' in the pattern");
    if (C == '^' || C == '$')
      return fail(std::string("a mid-pattern '") + C + "' anchor is not supported");
    return ok(oneOfByteSetWire(static_cast<unsigned char>(C)));
  }

  ReadResult escape(char C) {
    switch (C) {
    case 'd':
      return ok(DigitsWire);
    case 'D':
      return ok(differenceSetWire(bytesSetWire(), DigitsWire));
    case 'w':
      return ok(wordSetWire());
    case 'W':
      return ok(differenceSetWire(bytesSetWire(), wordSetWire()));
    case 's':
      return ok(spaceSetWire());
    case 'S':
      return ok(differenceSetWire(bytesSetWire(), spaceSetWire()));
    case 'n':
      return ok(oneOfByteSetWire(0x0A));
    case 't':
      return ok(oneOfByteSetWire(0x09));
    case 'r':
      return ok(oneOfByteSetWire(0x0D));
    default:
      if (isdigit(static_cast<unsigned char>(C)))
        return fail("backreferences do not denote regular languages");
      return ok(oneOfByteSetWire(static_cast<unsigned char>(C)));
    }
  }

  ReadResult characterClass() {
    bool Negated = take('^');
    std::vector<std::string> Members;
    while (!done() && peek() != ']') {
      char C = next();
      if (C == '\\') {
        char Escaped = next();
        std::optional<std::string> Named;
        switch (Escaped) {
        case 'd':
          Named = DigitsWire;
          break;
        case 'w':
          Named = wordSetWire();
          break;
        case 's':
          Named = spaceSetWire();
          break;
        case 'n':
          Named = oneOfByteSetWire(0x0A);
          break;
        case 't':
          Named = oneOfByteSetWire(0x09);
          break;
        case 'r':
          Named = oneOfByteSetWire(0x0D);
          break;
        default:
          break;
        }
        if (Named) {
          Members.push_back(*Named);
          continue;
        }
        C = Escaped;
      }
      unsigned char Start = static_cast<unsigned char>(C);
      if (peek() == '-' && peekAt(1) != ']') {
        next();
        char EndChar = next();
        if (EndChar == '\\')
          EndChar = next();
        Members.push_back(
            byteRangeSetWire(Start, static_cast<unsigned char>(EndChar)));
        continue;
      }
      Members.push_back(oneOfByteSetWire(Start));
    }
    if (!take(']'))
      return fail("unclosed character class");
    if (Members.empty())
      return fail("an empty character class");
    std::string Inside = Members[0];
    for (size_t K = 1; K < Members.size(); ++K)
      Inside = unionSetWire(Inside, Members[K]);
    if (Negated)
      return ok(differenceSetWire(bytesSetWire(), Inside));
    return ok(Inside);
  }

private:
  llvm::StringRef Source;
  size_t I = 0;
};

/// FormatGrammar's C++ twin (regex_compiler.go): compiles Pattern's
/// supported subset to the RefinedSet wire it denotes, or a decline.
/// Anchors pin their side; an unanchored side pads with ByteStrings*
/// (a regex matches a substring) -- but see checkStringSets below,
/// which only ever compiles an ALREADY-anchored (^...$) pattern, since
/// regex_match's own semantics ([re.alg.match]) require the entire
/// sequence to match regardless of whether the pattern text itself
/// carries explicit anchors; this compiler still honors literal
/// anchors when present so `^a$` and `a` compile to the same set once
/// checkStringSets pads it.
GrammarResult formatGrammar(llvm::StringRef Pattern) {
  llvm::StringRef Body = Pattern;
  bool AnchoredStart = !Body.empty() && Body.front() == '^';
  if (AnchoredStart)
    Body = Body.drop_front();
  bool AnchoredEnd = !Body.empty() && Body.back() == '$' &&
                     !(Body.size() >= 2 && Body[Body.size() - 2] == '\\');
  if (AnchoredEnd)
    Body = Body.drop_back();

  RegexReader Reader(Body);
  ReadResult Result = Reader.alternation();
  if (!Result.ok())
    return GrammarResult{"", Result.Failure->Message, false};
  if (!Reader.done())
    return GrammarResult{"", "trailing pattern content", false};

  std::string Set = Result.Wire;
  if (!AnchoredEnd)
    Set = concatenationSetWire(Set, byteStringsSetWire());
  if (!AnchoredStart)
    Set = concatenationSetWire(byteStringsSetWire(), Set);
  return GrammarResult{Set, "", true};
}

/// The byte tuple wire for Literal's own bytes -- decodeTuple's own
/// array-of-{num,exp} shape (boundary/decode_sets.lean:87), generalizing
/// EnumeratorSet.cpp's tupleWireOf(int64_t) (a one-element tuple) to N
/// bytes. Reads StringLiteral::getCodeUnit the same way
/// StringIndexBounds.cpp's Path 3 does, over every position rather than
/// one constant index.
std::string byteTupleWireOf(const clang::StringLiteral &Literal) {
  std::string Wire = "[";
  for (unsigned I = 0; I < Literal.getLength(); ++I) {
    if (I != 0)
      Wire += ",";
    Wire += "{\"num\":" + std::to_string(Literal.getCodeUnit(I)) +
            ",\"exp\":0}";
  }
  Wire += "]";
  return Wire;
}

/// Peels a local VarDecl's own initializer down to the StringLiteral it
/// constructs from -- the SAME shape StringIndexBounds.cpp's own
/// literalInitializer reads (a `const std::string s = "...";` local's
/// CXXConstructExpr wrapping one StringLiteral argument), duplicated here
/// rather than reused because that function lives in StringIndexBounds.cpp's
/// anonymous namespace and this unit does not depend on that file.
const clang::StringLiteral *literalInitializer(const clang::Expr *Receiver) {
  Receiver = Receiver->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Receiver);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || !Var->getInit())
    return nullptr;
  const clang::Expr *Init = Var->getInit()->IgnoreParenImpCasts();
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init)) {
    if (Construct->getNumArgs() != 1)
      return nullptr;
    return clang::dyn_cast<clang::StringLiteral>(
        Construct->getArg(0)->IgnoreParenImpCasts());
  }
  // A `std::regex pattern("...");` direct-init or a plain StringLiteral
  // initializer (no converting constructor call in the AST, e.g. a
  // `const char*` local) reads the literal directly.
  return clang::dyn_cast<clang::StringLiteral>(Init);
}

/// One recognized `std::regex_match(receiver, std::regex(pattern))` call:
/// both arguments read down to their own literal initializer.
struct RegexMatchCall {
  const clang::CallExpr *Call;
  const clang::StringLiteral *Receiver;
  const clang::StringLiteral *Pattern;
};

/// True when Callee names the free function `std::regex_match` (never a
/// member call -- std::regex_match is always a free function per
/// [re.alg.match]'s own synopsis). isInStdNamespace() (not a hand-rolled
/// NamespaceDecl::getName() == "std" check) is required here: libc++
/// declares every std:: entity inside an INLINE namespace (`std::__1`),
/// so Callee->getDeclContext() resolves to the `__1` NamespaceDecl, not
/// `std` directly -- a plain name comparison against that DeclContext
/// silently never matches. isInStdNamespace() itself walks out through
/// enclosing inline namespaces to find the SPELLED std, the same call
/// this file's own record recognizers (basic_regex, below) already use
/// correctly for a CXXRecordDecl -- this fixes the free-function side to
/// match.
bool namesStdRegexMatch(const clang::FunctionDecl *Callee) {
  return Callee && simpleName(Callee) == "regex_match" &&
         Callee->isInStdNamespace();
}

/// Strips every wrapper node a temporary construction's own argument can
/// sit under, to a fixpoint -- verified against the ACTUAL AST
/// (`pnpm cpp:ast:dump ... matches_lowercase_word`) rather than assumed:
/// `std::regex("[a-z]+")`'s own construction is
/// `MaterializeTemporaryExpr -> ImplicitCastExpr(NoOp) ->
/// CXXFunctionalCastExpr -> CXXBindTemporaryExpr -> CXXConstructExpr`.
/// IgnoreParenCasts alone reaches through the two cast nodes but stops at
/// MaterializeTemporaryExpr and CXXBindTemporaryExpr, NEITHER of which is
/// a Paren or a CastExpr (CXXBindTemporaryExpr marks the point a
/// temporary's destructor runs; MaterializeTemporaryExpr marks a
/// prvalue-to-glvalue materialization) -- both measured present here, so
/// both are stripped, alongside IgnoreParenCasts, in one loop until
/// nothing more peels.
const clang::Expr *peelToConstructExpr(const clang::Expr *E) {
  while (true) {
    const clang::Expr *Peeled = E->IgnoreParenCasts();
    if (const auto *Materialized =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Peeled))
      Peeled = Materialized->getSubExpr();
    else if (const auto *Bound =
                 clang::dyn_cast<clang::CXXBindTemporaryExpr>(Peeled))
      Peeled = Bound->getSubExpr();
    if (Peeled == E)
      return Peeled;
    E = Peeled;
  }
}

/// True when Arg (after peeling casts/parens) is a `std::regex(pattern)`
/// (or `std::basic_regex<char>(pattern)`) temporary construction whose
/// sole argument is itself readable as a literal -- literalInitializer
/// reads a StringLiteral bound to a local; this reads the SAME literal
/// bound instead as a std::regex CONSTRUCTOR's direct argument (the
/// fixture's own `std::regex(pattern)` inline-construction shape),
/// falling back to literalInitializer for a `std::regex re(pattern);`
/// local passed by name.
const clang::StringLiteral *regexPatternLiteral(const clang::Expr *Arg) {
  const clang::Expr *Peeled = peelToConstructExpr(Arg);
  if (const auto *Construct =
          clang::dyn_cast<clang::CXXConstructExpr>(Peeled)) {
    const auto *Record = Construct->getConstructor()->getParent();
    if (Record && Record->isInStdNamespace() &&
        Record->getName() == "basic_regex" && Construct->getNumArgs() >= 1) {
      const clang::Expr *PatternArg =
          peelToConstructExpr(Construct->getArg(0));
      if (const auto *Literal =
              clang::dyn_cast<clang::StringLiteral>(PatternArg))
        return Literal;
      return literalInitializer(PatternArg);
    }
  }
  return literalInitializer(Peeled);
}

class RegexMatchCollector
    : public clang::RecursiveASTVisitor<RegexMatchCollector> {
public:
  bool VisitCallExpr(clang::CallExpr *Call) {
    const auto *Callee =
        clang::dyn_cast_or_null<clang::FunctionDecl>(Call->getCalleeDecl());
    if (!namesStdRegexMatch(Callee) || Call->getNumArgs() < 2)
      return true;
    const clang::StringLiteral *Receiver =
        literalInitializer(Call->getArg(0));
    const clang::StringLiteral *Pattern = regexPatternLiteral(Call->getArg(1));
    if (Receiver && Pattern)
      Found.push_back({Call, Receiver, Pattern});
    return true;
  }

  std::vector<RegexMatchCall> Found;
};

} // namespace

StringGrammarResult compileStringGrammar(llvm::StringRef Pattern) {
  GrammarResult Result = formatGrammar(Pattern);
  return StringGrammarResult{Result.Wire, Result.DeclineMessage, Result.Ok};
}

std::string stringLiteralByteTupleWire(const clang::StringLiteral &Literal) {
  return byteTupleWireOf(Literal);
}

void checkStringSets(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  RegexMatchCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const RegexMatchCall &Found : Collector.Found) {
    clang::SourceLocation Loc = Found.Call->getBeginLoc();

    // regex_match considers only the whole sequence a match
    // ([re.alg.match]) -- an already-anchored pattern text compiles the
    // same either way; an unanchored one is read as if both anchors were
    // present, mirroring the standard's own "entire character sequence"
    // reading rather than the substring reading an unanchored pattern
    // gets everywhere else (regex_search, or a bare std::regex used in
    // FormatGrammar's own general-purpose padding).
    std::string PatternText = Found.Pattern->getString().str();
    if (PatternText.empty() || PatternText.front() != '^')
      PatternText = "^" + PatternText;
    if (PatternText.empty() || PatternText.back() != '$' ||
        (PatternText.size() >= 2 && PatternText[PatternText.size() - 2] == '\\'))
      PatternText += "$";

    GrammarResult Grammar = formatGrammar(PatternText);
    if (!Grammar.Ok) {
      Report(Loc, "undetermined: regex-pattern-not-modeled (" +
                      Grammar.DeclineMessage + ")");
      continue;
    }

    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                   "library did not load / the symbol table is incomplete "
                   "/ initialization failed)");
      continue;
    }

    std::string TupleWire = byteTupleWireOf(*Found.Receiver);
    std::optional<std::string> Answer =
        Seam->Ask2("kernel_member", Grammar.Wire, TupleWire);
    if (!Answer) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                   "membership question returned nothing)");
      continue;
    }

    if (Answer->find(R"("member":true)") != std::string::npos)
      continue; // the literal receiver matches the literal pattern -- silent

    Report(Loc, "undetermined: regex-match-not-confirmed (the kernel "
                 "confirmed the literal receiver's byte tuple is not a "
                 "member of the compiled pattern set)");
  }
}

} // namespace clang::tidy::refined
