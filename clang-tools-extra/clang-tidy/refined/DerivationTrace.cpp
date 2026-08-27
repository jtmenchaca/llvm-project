#include "DerivationTrace.h"

#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Path.h"
#include <algorithm>
#include <cctype>
#include <chrono>
#include <utility>

namespace clang::tidy::refined {

namespace {

/// The active trace is per thread: clang-tidy runs one translation unit
/// per thread and the kernel seam's owner thread never opens spans of
/// its own (the ask chokepoint records against the ASKING thread's
/// trace, before the request is handed over).
thread_local DerivationTrace *CurrentTrace = nullptr;

/// JSON string escaping for the attribute values, which carry source
/// spellings and kernel wire text verbatim.
std::string quoted(llvm::StringRef Text) {
  std::string Out = "\"";
  for (char C : Text) {
    switch (C) {
    case '"':
      Out += "\\\"";
      break;
    case '\\':
      Out += "\\\\";
      break;
    case '\n':
      Out += "\\n";
      break;
    case '\r':
      Out += "\\r";
      break;
    case '\t':
      Out += "\\t";
      break;
    default:
      if (static_cast<unsigned char>(C) < 0x20) {
        static const char *const Hex = "0123456789abcdef";
        Out += "\\u00";
        Out += Hex[(static_cast<unsigned char>(C) >> 4) & 0xF];
        Out += Hex[static_cast<unsigned char>(C) & 0xF];
      } else {
        Out += C;
      }
    }
  }
  Out += "\"";
  return Out;
}

void appendAttribute(std::string &Out, llvm::StringRef Key,
                     llvm::StringRef Value, bool &First,
                     const std::string &Indent) {
  if (Value.empty())
    return;
  if (!First)
    Out += ",\n";
  First = false;
  Out += Indent + quoted(Key) + ": " + quoted(Value);
}

/// Assigns every span's ordinal id AT EMISSION, in tree order: the root
/// first, then depth-first through its children, then each chained root
/// in turn. Walk order — the order the seams happened to open spans in —
/// is not the emitted order once a chain is reclaimed, and a document
/// whose ids do not ascend in reading order is one a conformance diff
/// cannot line up. The counter is carried by reference so the main tree
/// and the chain share one sequence.
void assignIds(TraceSpan &Span, unsigned &Next) {
  Span.Id = "s" + std::to_string(Next++);
  for (const auto &Child : Span.Children)
    assignIds(*Child, Next);
}

void appendSpan(std::string &Out, const TraceSpan &Span, unsigned Depth) {
  const std::string Pad(Depth * 2, ' ');
  const std::string Inner(Depth * 2 + 2, ' ');
  const std::string Attr(Depth * 2 + 4, ' ');

  Out += Pad + "{\n";
  Out += Inner + "\"id\": " + quoted(Span.Id) + ",\n";
  Out += Inner + "\"name\": " + quoted(Span.Name) + ",\n";
  Out += Inner + "\"status\": " + quoted(Span.Status) + ",\n";
  if (Span.DurationNs)
    Out += Inner + "\"durationNs\": " + std::to_string(*Span.DurationNs) + ",\n";
  Out += Inner + "\"attributes\": {\n";
  bool First = true;
  appendAttribute(Out, "refinery.language", Span.Language, First, Attr);
  appendAttribute(Out, "refinery.position", Span.Position, First, Attr);
  appendAttribute(Out, "refinery.construct", Span.Construct, First, Attr);
  appendAttribute(Out, "refinery.range", Span.Range, First, Attr);
  appendAttribute(Out, "refinery.answer", Span.Answer, First, Attr);
  appendAttribute(Out, "refinery.gate", Span.Gate, First, Attr);
  appendAttribute(Out, "refinery.operand", Span.Operand, First, Attr);
  appendAttribute(Out, "refinery.held", Span.Held, First, Attr);
  appendAttribute(Out, "refinery.question", Span.Question, First, Attr);
  appendAttribute(Out, "refinery.last-touch", Span.LastTouch, First, Attr);
  if (!First)
    Out += "\n";
  Out += Inner + "}";

  if (!Span.Children.empty()) {
    Out += ",\n" + Inner + "\"children\": [\n";
    for (std::size_t I = 0; I < Span.Children.size(); ++I) {
      appendSpan(Out, *Span.Children[I], Depth + 2);
      Out += (I + 1 == Span.Children.size()) ? "\n" : ",\n";
    }
    Out += Inner + "]";
  }
  Out += "\n" + Pad + "}";
}

/// The deepest declined span, tie-broken by EVALUATION ORDER: a deeper
/// subtree's decline outranks a shallower one, and at equal depth the
/// FIRST recorded wins — the standing "every undetermined names the
/// first construct that blocked it" rule, applied to the tree. Both
/// halves are strict: `>` keeps the first span at a depth, and children
/// are walked in the order they were recorded.
///
/// A gateless deeper leaf outranks a gated ancestor, and the sentence
/// then degrades to the reader-and-range fallback. That is intended: it
/// keeps the missing-gate work item visible in the sentence as well as
/// in the trace, rather than hiding it behind an ancestor's gate.
const TraceSpan *deepestDeclined(const TraceSpan &Span, unsigned Depth,
                                 unsigned &BestDepth,
                                 const TraceSpan *Best = nullptr) {
  if (Span.Status == "declined" && (!Best || Depth > BestDepth)) {
    BestDepth = Depth;
    Best = &Span;
  }
  for (const auto &Child : Span.Children)
    Best = deepestDeclined(*Child, Depth + 1, BestDepth, Best);
  return Best;
}

/// The first span at or under Node whose range is exactly Range and
/// which carries a construct. One walk, used both to answer "does the
/// document already name this operand?" and to read the spelling back
/// when the projection template needs the operand by name.
const TraceSpan *spanCovering(const TraceSpan &Node, const std::string &Range) {
  if (Node.Range == Range && !Node.Construct.empty())
    return &Node;
  for (const auto &Child : Node.Children)
    if (const TraceSpan *Found = spanCovering(*Child, Range))
      return Found;
  return nullptr;
}

/// True when Text is one C++ identifier and nothing else — the test for
/// "the derivation stopped at a BARE NAME". A construct that spells a
/// call, an operator, a member access or a cast names a real
/// sub-expression and already says what blocked; only a lone identifier
/// leaves the true blocker in the name's binding statement.
bool isBareName(llvm::StringRef Text) {
  if (Text.empty())
    return false;
  if (!(std::isalpha(static_cast<unsigned char>(Text[0])) || Text[0] == '_'))
    return false;
  for (char C : Text)
    if (!(std::isalnum(static_cast<unsigned char>(C)) || C == '_'))
      return false;
  return true;
}

} // namespace

std::string repoRelativePath(llvm::StringRef Path) {
  if (Path.empty() || !llvm::sys::path::is_absolute(Path))
    return std::string(Path);
  // Walk up from the file for the directory that HOLDS `packages/tests`
  // — the one marker every one of this repository's three language trees
  // sits under, and the same anchor the corpus scripts spell paths from.
  // A path in no such tree (a system header) keeps its own spelling:
  // there is no repository-relative form for it to take.
  llvm::SmallString<256> Probe(Path);
  while (true) {
    llvm::sys::path::remove_filename(Probe);
    if (Probe.empty() || Probe == llvm::sys::path::root_path(Probe))
      return std::string(Path);
    llvm::SmallString<256> Marker(Probe);
    llvm::sys::path::append(Marker, "packages", "tests");
    if (llvm::sys::fs::is_directory(Marker)) {
      llvm::StringRef Root(Probe);
      llvm::StringRef Rest = Path.substr(Root.size());
      while (!Rest.empty() && (Rest[0] == '/' || Rest[0] == '\\'))
        Rest = Rest.substr(1);
      return std::string(Rest);
    }
  }
}

DerivationTrace::DerivationTrace(clang::ASTContext &Context,
                                 std::string Position, unsigned RequestedLine,
                                 bool Timed)
    : Context(Context), Position(std::move(Position)),
      RequestedLine(RequestedLine), Timed(Timed) {
  Root = std::make_unique<TraceSpan>();
  // Id left empty: emission assigns every id in tree order.
  Root->Name = "refined-check";
  // The root is the walk itself, not a step that can refuse: it stays
  // answered and carries only language and position plus the construct
  // and range every span owes the schema. Its construct is the source
  // line the position names and its range is that whole line — the
  // widest range in the trace, so every child's range sits inside it.
  Root->Status = "answered";
  Root->Language = "cpp";
  Root->Position = this->Position;
  Root->Construct = requestedLineText();
  Root->Range = requestedLineRange();
  Current = Root.get();
}

/// The main file's buffer and the requested line's extent within it.
/// Both root-span helpers read the same two numbers, so the lookup is
/// performed once here.
std::optional<std::pair<llvm::StringRef, llvm::StringRef>>
DerivationTrace::requestedLineBuffer() const {
  if (RequestedLine == 0)
    return std::nullopt;
  const clang::SourceManager &SM = Context.getSourceManager();
  clang::FileID Main = SM.getMainFileID();
  bool Invalid = false;
  llvm::StringRef Buffer = SM.getBufferData(Main, &Invalid);
  if (Invalid)
    return std::nullopt;
  // Walk to the requested line: 1-based, so line 1 starts at offset 0.
  std::size_t Start = 0;
  for (unsigned Line = 1; Line < RequestedLine; ++Line) {
    std::size_t Break = Buffer.find('\n', Start);
    if (Break == llvm::StringRef::npos)
      return std::nullopt;
    Start = Break + 1;
  }
  if (Start > Buffer.size())
    return std::nullopt;
  std::size_t End = Buffer.find('\n', Start);
  if (End == llvm::StringRef::npos)
    End = Buffer.size();
  return std::make_pair(Buffer, Buffer.substr(Start, End - Start));
}

std::string DerivationTrace::requestedLineText() const {
  auto Found = requestedLineBuffer();
  if (!Found)
    return Position;
  llvm::StringRef Line = Found->second.trim();
  // The construct is one line with its interior whitespace collapsed,
  // exactly as spellingOf renders a sub-expression's own text.
  std::string Out;
  bool PendingSpace = false;
  for (char C : Line) {
    if (C == '\n' || C == '\r' || C == '\t' || C == ' ') {
      PendingSpace = !Out.empty();
      continue;
    }
    if (PendingSpace) {
      Out += ' ';
      PendingSpace = false;
    }
    Out += C;
  }
  return Out.empty() ? Position : Out;
}

std::string DerivationTrace::requestedLineRange() const {
  auto Found = requestedLineBuffer();
  if (!Found)
    return "";
  const clang::SourceManager &SM = Context.getSourceManager();
  clang::PresumedLoc Where =
      SM.getPresumedLoc(SM.getLocForStartOfFile(SM.getMainFileID()));
  if (Where.isInvalid())
    return "";
  const std::string Line = std::to_string(RequestedLine);
  // Repo-relative, per the specification's one-spelling rule: a
  // conformance diff across three languages compares these strings, and
  // an absolute path makes every such diff machine-specific.
  return repoRelativePath(Where.getFilename()) + ":" + Line + ":1-" + Line +
         ":" + std::to_string(Found->second.size() + 1);
}

std::string DerivationTrace::rangeText(clang::SourceLocation Begin,
                                       clang::SourceLocation End) const {
  const clang::SourceManager &SM = Context.getSourceManager();
  if (Begin.isInvalid() || End.isInvalid())
    return "";
  clang::SourceLocation FileBegin = SM.getFileLoc(Begin);
  clang::SourceLocation FileEnd = SM.getFileLoc(End);
  if (!FileBegin.isFileID() || !FileEnd.isFileID())
    return "";
  // The end location clang carries is the START of the last token; the
  // range a reader wants ends past that token's last character.
  clang::SourceLocation PastEnd = clang::Lexer::getLocForEndOfToken(
      FileEnd, 0, SM, Context.getLangOpts());
  if (PastEnd.isValid())
    FileEnd = PastEnd;

  clang::PresumedLoc PB = SM.getPresumedLoc(FileBegin);
  clang::PresumedLoc PE = SM.getPresumedLoc(FileEnd);
  if (PB.isInvalid() || PE.isInvalid())
    return "";
  // Repo-relative here too — every emitted refinery.range flows through
  // this one producer, so the rule is applied once.
  return repoRelativePath(PB.getFilename()) + ":" +
         std::to_string(PB.getLine()) + ":" + std::to_string(PB.getColumn()) +
         "-" + std::to_string(PE.getLine()) + ":" +
         std::to_string(PE.getColumn());
}

std::string DerivationTrace::constructText(clang::SourceLocation Begin,
                                           clang::SourceLocation End) const {
  return spellingOf(Context, Begin, End);
}

std::string DerivationTrace::constructTextOf(clang::ASTContext &Context,
                                             const clang::Expr *Node) {
  if (!Node)
    return "";
  return spellingOf(Context, Node->getBeginLoc(), Node->getEndLoc());
}

std::string DerivationTrace::spellingOf(clang::ASTContext &Context,
                                        clang::SourceLocation Begin,
                                        clang::SourceLocation End) {
  const clang::SourceManager &SM = Context.getSourceManager();
  if (Begin.isInvalid() || End.isInvalid())
    return "";
  clang::CharSourceRange Range = clang::CharSourceRange::getTokenRange(
      SM.getFileLoc(Begin), SM.getFileLoc(End));
  bool Invalid = false;
  llvm::StringRef Text =
      clang::Lexer::getSourceText(Range, SM, Context.getLangOpts(), &Invalid);
  if (Invalid)
    return "";
  // A construct spelling is the sub-expression's own text on one line;
  // a multi-line sub-expression collapses its interior whitespace so
  // the sentence and the attribute stay one line each.
  std::string Out;
  bool PendingSpace = false;
  for (char C : Text) {
    if (C == '\n' || C == '\r' || C == '\t' || C == ' ') {
      PendingSpace = !Out.empty();
      continue;
    }
    if (PendingSpace) {
      Out += ' ';
      PendingSpace = false;
    }
    Out += C;
  }
  return Out;
}

bool DerivationTrace::touchesRequestedLine(clang::SourceLocation Begin,
                                           clang::SourceLocation End) const {
  if (RequestedLine == 0)
    return true;
  const clang::SourceManager &SM = Context.getSourceManager();
  if (Begin.isInvalid())
    return false;
  clang::PresumedLoc PB = SM.getPresumedLoc(SM.getFileLoc(Begin));
  if (PB.isInvalid())
    return false;
  unsigned First = PB.getLine();
  unsigned Last = First;
  if (End.isValid()) {
    clang::PresumedLoc PE = SM.getPresumedLoc(SM.getFileLoc(End));
    if (PE.isValid())
      Last = PE.getLine();
  }
  if (Last < First)
    std::swap(First, Last);
  return RequestedLine >= First && RequestedLine <= Last;
}

TraceSpan *DerivationTrace::open(llvm::StringRef Name,
                                 clang::SourceLocation Begin,
                                 clang::SourceLocation End) {
  if (!Current)
    return nullptr;
  // The line scope selects which DERIVATIONS are recorded, not which
  // spans. A dispatcher opening directly under the root starts a
  // derivation, and only there does the requested line decide: its own
  // sub-expression must touch that line. Every span nested inside an
  // already-open derivation is a STEP of it and records whatever line it
  // is spelled on — `offset_ms`'s window at line 21 is derived through
  // the `t - REFERENCE` difference written at line 19, and dropping that
  // step for being on another line is what lost the gate that actually
  // blocked the position.
  // A step inside a dispatcher the line already refused is refused with
  // it. Without this the step would be offered to the ROOT, re-tested
  // against the requested line, and — when it happens to be spelled on
  // that line — opened as a derivation of its own, grafting a walk the
  // position never asked for onto the document.
  if (RefusedDepth > 0)
    return nullptr;
  if (Current == Root.get() && !touchesRequestedLine(Begin, End))
    return nullptr;
  std::string Range = rangeText(Begin, End);
  if (Range.empty())
    return nullptr;

  auto Owned = std::make_unique<TraceSpan>();
  TraceSpan *Span = Owned.get();
  Span->Name = std::string(Name);
  Span->Status = "declined";
  Span->Construct = constructText(Begin, End);
  Span->Range = Range;
  Current->Children.push_back(std::move(Owned));
  Current = Span;
  return Span;
}

TraceSpan *DerivationTrace::openInherited(llvm::StringRef Name) {
  if (!Current || Current == Root.get())
    return nullptr;
  auto Owned = std::make_unique<TraceSpan>();
  TraceSpan *Span = Owned.get();
  Span->Name = std::string(Name);
  Span->Status = "declined";
  Span->Construct = Current->Construct;
  Span->Range = Current->Range;
  Current->Children.push_back(std::move(Owned));
  Current = Span;
  return Span;
}

void DerivationTrace::close(TraceSpan *Span) {
  if (!Span || Current != Span)
    return;
  // Walk back to the parent by searching from the root: spans are
  // closed in strict LIFO order, so the parent is the span whose last
  // child is the one closing.
  struct Finder {
    static TraceSpan *parentOf(TraceSpan &Node, TraceSpan *Target) {
      for (const auto &Child : Node.Children) {
        if (Child.get() == Target)
          return &Node;
        if (TraceSpan *Found = parentOf(*Child, Target))
          return Found;
      }
      return nullptr;
    }
  };
  Current = Finder::parentOf(*Root, Span);
  if (!Current)
    Current = Root.get();
}

std::string DerivationTrace::projectionOf(const TraceSpan &Subtree) {
  unsigned BestDepth = 0;
  const TraceSpan *Leaf = deepestDeclined(Subtree, 0, BestDepth, nullptr);
  if (!Leaf)
    return "";
  // The specification's ONE template. A declined span with no gate has
  // not adopted the decline helper: it still localizes, by reader and
  // range, and its fallback projection says so — a visible work item,
  // never a lost position.
  if (Leaf->Gate.empty())
    return Leaf->Construct + ": " + Leaf->Name + " declined";
  return Leaf->Construct + ": " + Leaf->Gate + " — " +
         operandConstructFor(Subtree, *Leaf) + " held " + Leaf->Held;
}

std::string DerivationTrace::operandConstructFor(const TraceSpan &Subtree,
                                                 const TraceSpan &Leaf) {
  // The template's <operand construct> is recovered from a span covering
  // the operand's EXACT range: a step the trace already recorded names
  // that sub-expression in the same spelling every other attribute uses.
  // Searched from the LEAF first, then from the enclosing subtree: the
  // operand child declineSpan records sits directly under the leaf, so
  // the nearer span answers before any same-ranged span elsewhere in the
  // walk can, and the sentence a reader of the emitted document
  // reconstructs is the one the checker printed.
  if (!Leaf.Operand.empty()) {
    if (const TraceSpan *Covering = spanCovering(Leaf, Leaf.Operand))
      return Covering->Construct;
    if (const TraceSpan *Covering = spanCovering(Subtree, Leaf.Operand))
      return Covering->Construct;
  }
  // The site's own recorded spelling, when it kept one — a decline
  // helper reads the operand's source directly, so this is the ordinary
  // case and no search is needed for it.
  if (!Leaf.OperandConstruct.empty())
    return Leaf.OperandConstruct;
  // Nothing covers the operand and the site recorded no spelling: the
  // raw range, which still localizes exactly. This is the stated rule,
  // not a guess at what the operand said.
  return Leaf.Operand.empty() ? Leaf.Construct : Leaf.Operand;
}

bool DerivationTrace::coversRange(const std::string &OperandRange) const {
  if (OperandRange.empty() || !Root)
    return false;
  return spanCovering(*Root, OperandRange) != nullptr;
}

void DerivationTrace::noteOperandSpan(TraceSpan &Declining,
                                      const std::string &OperandRange,
                                      const std::string &OperandConstruct,
                                      llvm::StringRef HeldSpelling) {
  if (OperandRange.empty() || OperandConstruct.empty())
    return;
  // Already named somewhere in the document: the derivation opened a
  // span for this operand on its own, and a second one would say the
  // same thing twice.
  if (coversRange(OperandRange))
    return;
  auto Owned = std::make_unique<TraceSpan>();
  Owned->Name = "operand";
  // ANSWERED with what the operand held — the same value the declining
  // span records as refinery.held, read here as this step's own answer.
  // That keeps the leaf the projection reads on the DECLINING span.
  Owned->Status = "answered";
  Owned->Construct = OperandConstruct;
  Owned->Range = OperandRange;
  Owned->Answer = std::string(HeldSpelling);
  Declining.Children.push_back(std::move(Owned));
}

void DerivationTrace::recordBinding(const clang::VarDecl *Var,
                                    const TraceSpan *Span, unsigned Offset) {
  if (!Var || !Span)
    return;
  // One entry per WRITE. Within one offset the FIRST recording wins: the
  // readers re-derive a local's window at every use, so the same write
  // is offered many times in one run, and the first offer is the walk
  // that produced the value rather than a repeat of it under a later
  // reader. A DIFFERENT offset is a different write and is kept beside
  // the others, so a read can pick the last one before itself.
  for (const auto &Entry : Bindings)
    if (Entry.Var == Var && Entry.Offset == Offset)
      return;
  Bindings.push_back(BindingEntry{Var, Span, Offset});
}

void DerivationTrace::noteNameRange(const std::string &Range,
                                    const clang::VarDecl *Var,
                                    unsigned Offset) {
  if (Range.empty() || !Var)
    return;
  for (const auto &Entry : NameRanges)
    if (Entry.Range == Range)
      return;
  NameRanges.push_back(NameRangeEntry{Range, Var, Offset});
}

std::pair<const clang::VarDecl *, unsigned>
DerivationTrace::bareNameBindingOf(const TraceSpan &Subtree) const {
  unsigned BestDepth = 0;
  const TraceSpan *Leaf = deepestDeclined(Subtree, 0, BestDepth, nullptr);
  if (!Leaf)
    return {nullptr, 0};
  // A leaf that named a real construct already says what blocked; only a
  // BARE NAME leaves the true blocker in the binding statement.
  if (!isBareName(Leaf->Construct))
    return {nullptr, 0};
  for (const auto &Entry : NameRanges)
    if (Entry.Range == Leaf->Range)
      return {Entry.Var, Entry.Offset};
  return {nullptr, 0};
}

std::unique_ptr<TraceSpan>
DerivationTrace::copyOfSubtree(const TraceSpan &Subtree) {
  auto Copy = std::make_unique<TraceSpan>();
  // Id left empty: emission assigns it, in tree order, after the main
  // tree's own spans.
  Copy->Name = Subtree.Name;
  Copy->Status = Subtree.Status;
  Copy->DurationNs = Subtree.DurationNs;
  // language and position stay OFF a chained root: the schema reserves
  // them for the document's own root, and a chain root is a derivation
  // of another statement, not a second judged position.
  Copy->Construct = Subtree.Construct;
  Copy->Range = Subtree.Range;
  Copy->Answer = Subtree.Answer;
  Copy->Gate = Subtree.Gate;
  Copy->Operand = Subtree.Operand;
  Copy->Held = Subtree.Held;
  Copy->Question = Subtree.Question;
  Copy->OperandConstruct = Subtree.OperandConstruct;
  Copy->LastTouch = Subtree.LastTouch;
  for (const auto &Child : Subtree.Children)
    Copy->Children.push_back(copyOfSubtree(*Child));
  return Copy;
}

void DerivationTrace::reclaimChain(const clang::VarDecl *Var,
                                   unsigned ReadOffset) {
  // Nearest binding first, recursive, cycles refused BY DECL: a decl
  // already reclaimed in this trace is never reclaimed twice, which
  // terminates a mutually-referring pair of initializers as well as a
  // self-referring one. The 64 bound is a second, structural stop — the
  // decl set is finite and the refusal above already terminates, so it
  // never fires on a well-formed ledger.
  for (unsigned Guard = 0; Var && Guard < 64; ++Guard) {
    if (std::find(Reclaimed.begin(), Reclaimed.end(), Var) != Reclaimed.end())
      return;
    // The LAST write at or before the read: a place written more than
    // once is read as whatever the most recent preceding write left
    // there, and the ledger reclaims that write's derivation, not the
    // first one it happened to record.
    const TraceSpan *Recorded = nullptr;
    unsigned Best = 0;
    bool Found = false;
    for (const auto &Entry : Bindings) {
      if (Entry.Var != Var || Entry.Offset > ReadOffset)
        continue;
      // Strictly greater: at ONE offset the first recorded entry stands,
      // which is the same first-recording-wins rule recordBinding states.
      if (!Found || Entry.Offset > Best) {
        Best = Entry.Offset;
        Recorded = Entry.Span;
        Found = true;
      }
    }
    if (!Recorded)
      return;
    Reclaimed.push_back(Var);
    // COPIED, never moved: the recorded subtree may also stand nested
    // under an answered reader in the main tree, and reclaiming must not
    // remove it from where it already reads correctly.
    std::unique_ptr<TraceSpan> Root = copyOfSubtree(*Recorded);
    std::pair<const clang::VarDecl *, unsigned> Next = bareNameBindingOf(*Root);
    Chain.push_back(std::move(Root));
    // A chained root whose OWN leaf is again a bare name reclaims that
    // name's binding in turn — the recursion the specification states,
    // resolved against that leaf's own offset.
    Var = Next.first;
    ReadOffset = Next.second;
  }
}

std::string DerivationTrace::projection() const {
  if (!Root)
    return "";
  // The root is answered by construction, so the deepest declined span
  // in the whole tree is a real step, never the root itself.
  return projectionOf(*Root);
}

std::string DerivationTrace::toJson() const {
  // Ids are assigned HERE, in tree order — root, depth-first, then each
  // chained root — never in the order the seams opened spans. The tree
  // is mutated only in this id field, so the emitter takes the one
  // const_cast that lets emission own the numbering.
  unsigned Next = 1;
  assignIds(const_cast<TraceSpan &>(*Root), Next);
  for (const auto &Chained : Chain)
    assignIds(const_cast<TraceSpan &>(*Chained), Next);

  // The root is ANSWERED always and owes the schema a construct and a
  // range. Both are read off the requested line, and a position whose
  // line does not resolve in the main file (a path that named a file
  // this translation unit is not compiling) would leave them empty and
  // the document invalid. The position string itself is the honest
  // fallback for the construct; the range falls back to the position's
  // own line so the attribute keeps its pattern.
  TraceSpan &Mutable = const_cast<TraceSpan &>(*Root);
  Mutable.Status = "answered";
  if (Mutable.Construct.empty())
    Mutable.Construct = Position;
  if (Mutable.Range.empty()) {
    const std::string Line =
        std::to_string(RequestedLine == 0 ? 1 : RequestedLine);
    std::string Path = Position;
    std::size_t Colon = Path.rfind(':');
    if (Colon != std::string::npos)
      Path = Path.substr(0, Colon);
    if (Path.empty())
      Path = "<unknown>";
    Mutable.Range = repoRelativePath(Path) + ":" + Line + ":1-" + Line + ":1";
  }

  // Repo-relative, the same one spelling every range takes. Applied to
  // the document's position AND to the root span's own
  // refinery.position, so the two never disagree.
  std::string Where = Position;
  std::size_t Colon = Where.rfind(':');
  if (Colon != std::string::npos)
    Where = repoRelativePath(Where.substr(0, Colon)) + Where.substr(Colon);
  else
    Where = repoRelativePath(Where);
  Mutable.Position = Where;

  std::string Out = "{\n";
  Out += "  \"language\": \"cpp\",\n";
  Out += "  \"position\": " + quoted(Where) + ",\n";
  Out += "  \"root\":\n";
  appendSpan(Out, *Root, 2);
  // The binding ledger's reclaimed roots, nearest binding first. Absent
  // entirely when nothing chained — the schema makes `chain` optional,
  // and an empty array would claim a reclaim was attempted.
  if (!Chain.empty()) {
    Out += ",\n  \"chain\": [\n";
    for (std::size_t I = 0; I < Chain.size(); ++I) {
      appendSpan(Out, *Chain[I], 2);
      Out += (I + 1 == Chain.size()) ? "\n" : ",\n";
    }
    Out += "  ]";
  }
  Out += "\n}\n";
  return Out;
}

ActiveTrace::ActiveTrace(DerivationTrace *Trace) : Previous(CurrentTrace) {
  CurrentTrace = Trace;
}

ActiveTrace::~ActiveTrace() { CurrentTrace = Previous; }

DerivationTrace *activeTrace() { return CurrentTrace; }

SpanScope::SpanScope(llvm::StringRef Name, const clang::Expr *Node) {
  if (!CurrentTrace || !Node)
    return;
  start(Name, Node->getBeginLoc(), Node->getEndLoc());
}

SpanScope::SpanScope(llvm::StringRef Name, clang::SourceLocation Begin,
                     clang::SourceLocation End) {
  if (!CurrentTrace)
    return;
  start(Name, Begin, End);
}

void SpanScope::start(llvm::StringRef Name, clang::SourceLocation Begin,
                      clang::SourceLocation End) {
  Trace = CurrentTrace;
  Span = Trace->open(Name, Begin, End);
  if (!Span) {
    // Refused. The sub-walk still RUNS, so the refusal is recorded for
    // its duration and every step inside it is refused as one group —
    // see enterRefusedDerivation's own doc for why re-offering those
    // steps to the root is wrong. Trace is kept (not nulled) precisely
    // so the destructor can leave the group.
    Refused = true;
    Trace->enterRefusedDerivation();
    return;
  }
  // The clock is read only when the timing flag rode in with TraceVerdict.
  if (Trace->timed())
    StartedNs = static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
}

SpanScope::~SpanScope() {
  if (Refused) {
    if (Trace)
      Trace->leaveRefusedDerivation();
    return;
  }
  if (!Trace || !Span)
    return;
  if (Trace->timed()) {
    const uint64_t NowNs = static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
    Span->DurationNs = NowNs >= StartedNs ? NowNs - StartedNs : 0;
  }
  Trace->close(Span);
}

void SpanScope::answered(llvm::StringRef DerivedSpelling) {
  if (!Span)
    return;
  Span->Status = "answered";
  Span->Answer = std::string(DerivedSpelling);
  // A reader that refused on one arm and then answered on a later one
  // left that arm's gate recorded here. gate/operand/held are the
  // DECLINED span's vocabulary; carrying them on a span that answered
  // would name a premise this step did not fail on, and would let the
  // projection read a gate off a span whose derivation succeeded.
  Span->Gate.clear();
  Span->Operand.clear();
  Span->Held.clear();
  Span->OperandConstruct.clear();
  Span->LastTouch.clear();
}

std::string declineSpan(clang::ASTContext &Context, llvm::StringRef Gate,
                        const clang::Expr *SiteExpr,
                        const clang::Expr *OperandExpr,
                        llvm::StringRef HeldSpelling) {
  const std::string SiteConstruct =
      DerivationTrace::constructTextOf(Context, SiteExpr);
  const std::string OperandConstruct =
      DerivationTrace::constructTextOf(Context, OperandExpr);

  if (DerivationTrace *Trace = CurrentTrace) {
    if (TraceSpan *Span = Trace->current()) {
      Span->Status = "declined";
      Span->Gate = std::string(Gate);
      Span->Held = std::string(HeldSpelling);
      Span->OperandConstruct = OperandConstruct;
      // A SELF-OPERAND — the site refusing on its own root — records no
      // operand range. The range would repeat the span's own, and a
      // repeated range is what lets a duplicate leaf win the
      // deepest-declined tie-break carrying fewer attributes than the
      // span it duplicates. The operand construct still renders in the
      // sentence; only the redundant range is refused.
      if (OperandExpr && OperandExpr != SiteExpr) {
        Span->Operand = Trace->rangeText(OperandExpr->getBeginLoc(),
                                         OperandExpr->getEndLoc());
        // The operand's own spelling, recorded where a READER OF THE
        // EMITTED DOCUMENT can find it. The schema carries the operand
        // as a range and the projection names it by construct, so
        // without a span covering that range the document cannot
        // reproduce the sentence this call is about to return — and the
        // conformance rule "the printed sentence equals the projection"
        // would then fail on a spelling the reader had no way to read.
        Trace->noteOperandSpan(*Span, Span->Operand, OperandConstruct,
                               HeldSpelling);
      }
      // A span opened by its own seam already carries the construct it
      // is judging; one opened without a range of its own (an inherited
      // span) takes the site's spelling here.
      if (Span->Construct.empty())
        Span->Construct = SiteConstruct;
    }
  }

  // The projection, rendered from the same three pieces with or without
  // a trace installed, so the printed sentence never depends on whether
  // the run was explained.
  return SiteConstruct + ": " + std::string(Gate) + " — " + OperandConstruct +
         " held " + std::string(HeldSpelling);
}

std::string projectedSentence(const std::string &OwnSentence) {
  // Tracing off: the site's own sentence, untouched. This is the whole
  // of the gating — a null test — and it is what makes an untraced run
  // byte-identical to one with this carrier absent.
  DerivationTrace *Trace = CurrentTrace;
  if (!Trace)
    return OwnSentence;
  // Scoped to the reporter's OWN derivation: the projection is read from
  // the span open at this report site, never from the whole trace. A
  // reporter at a position this trace is not explaining has no span
  // open, and its sentence stands unchanged — without this the one
  // explained position's leaf would be printed at every other position
  // in the translation unit.
  TraceSpan *Here = Trace->current();
  if (!Here)
    return OwnSentence;
  std::string Projected = DerivationTrace::projectionOf(*Here);
  return Projected.empty() ? OwnSentence : Projected;
}

namespace {

/// A location's own offset in the main file — the ledger's ordering key,
/// the same number "the last write at or before the read" is stated in.
/// Zero when the location is not a file location, which orders it before
/// every real write and so is never picked over one.
unsigned offsetOf(const DerivationTrace &Trace, clang::SourceLocation Loc) {
  if (Loc.isInvalid())
    return 0;
  const clang::SourceManager &SM = Trace.context().getSourceManager();
  clang::SourceLocation File = SM.getFileLoc(Loc);
  if (!File.isFileID())
    return 0;
  return SM.getFileOffset(File);
}

} // namespace

void SpanScope::recordsBindingFor(const clang::VarDecl *Var) {
  if (!Trace || !Span || !Var)
    return;
  // The WRITE's own offset: the declaration this derivation is deriving,
  // so a local written again later records a second entry rather than
  // being refused as a repeat of this one.
  Trace->recordBinding(Var, Span, offsetOf(*Trace, Var->getBeginLoc()));
}

void noteNameRangeOf(const clang::Expr *NameExpr, const clang::VarDecl *Var) {
  DerivationTrace *Trace = CurrentTrace;
  if (!Trace || !NameExpr || !Var)
    return;
  // The range is spelled by the trace's own producer, so it matches a
  // span's refinery.range byte for byte — the lookup is an equality on
  // that string, and two spellings of one range would never meet.
  Trace->noteNameRange(
      Trace->rangeText(NameExpr->getBeginLoc(), NameExpr->getEndLoc()), Var,
      offsetOf(*Trace, NameExpr->getBeginLoc()));
}

void reclaimBindingChain() {
  DerivationTrace *Trace = CurrentTrace;
  if (!Trace)
    return;
  TraceSpan *Here = Trace->current();
  if (!Here)
    return;
  // Only a leaf that stopped at a BARE NAME reclaims: every other leaf
  // already names the construct that blocked, and chaining behind it
  // would add a derivation nothing asked for.
  std::pair<const clang::VarDecl *, unsigned> Bare =
      Trace->bareNameBindingOf(*Here);
  if (Bare.first)
    Trace->reclaimChain(Bare.first, Bare.second);
}

void reclaimBindingChainFor(const clang::VarDecl *Var,
                            const clang::Expr *ReadExpr) {
  DerivationTrace *Trace = CurrentTrace;
  if (!Trace || !Var)
    return;
  Trace->reclaimChain(
      Var, ReadExpr ? offsetOf(*Trace, ReadExpr->getBeginLoc()) : ~0u);
}

void noteLastTouch(llvm::StringRef Kind, const clang::Stmt *TouchStmt) {
  DerivationTrace *Trace = CurrentTrace;
  if (!Trace || !TouchStmt)
    return;
  TraceSpan *Span = Trace->current();
  if (!Span)
    return;
  const std::string Construct =
      DerivationTrace::spellingOf(Trace->context(), TouchStmt->getBeginLoc(),
                                  TouchStmt->getEndLoc());
  const std::string Range =
      Trace->rangeText(TouchStmt->getBeginLoc(), TouchStmt->getEndLoc());
  if (Construct.empty() || Range.empty())
    return;
  // `<kind> by <construct>  @<range>` — the one spelling every reader
  // that calls this produces, so a document reader parses one shape
  // regardless of which walk found the disturbance.
  Span->LastTouch = Kind.str() + " by " + Construct + "  @" + Range;
}

void recordKernelAsk(llvm::StringRef Symbol, const std::string &Question,
                     const std::optional<std::string> &Answer) {
  DerivationTrace *Trace = CurrentTrace;
  if (!Trace)
    return;
  TraceSpan *Span = Trace->openInherited("kernel." + Symbol.str());
  if (!Span)
    return;
  Span->Question = Question;
  if (Answer) {
    Span->Status = "answered";
    Span->Answer = *Answer;
  }
  Trace->close(Span);
}

} // namespace clang::tidy::refined
