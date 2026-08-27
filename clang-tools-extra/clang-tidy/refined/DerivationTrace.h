//
// The derivation trace: the one diagnostics carrier, per
// packages/tests/DERIVATION-TRACE.md and diagnostics/trace.schema.json.
//
// A judged position's verdict comes from a walk the checker already
// performs and discards — dispatcher, reader, sub-reads, kernel asks.
// This unit records that walk as a tree of spans so a position can
// answer where the derivation stopped, what each operand held, who was
// asked, and which gate refused.
//
// SHAPE. A span is a small struct: an ordinal id ("s1", "s2", …), the
// adapter-local reader id that owned the step, a two-value status
// (answered | declined), the refinery.* attributes, an optional
// durationNs, and its children in evaluation order. Nothing else — no
// SDK, no exporter, no resource envelope.
//
// CARRIER. The active trace is one pointer, held per thread by this
// unit. Every dispatch seam opens a SpanScope; when no trace is active
// the scope's constructor is a single null test and the checker's
// ordinary run is unaffected. The seams that push spans are the ones
// the specification names for clang-tidy: judgeNumericSite,
// computeTransferred, judgeStringImage, chronoDurationCountWindow, and
// the presence / null-dereference judgment entries. Readers below those
// seams never manage spans.
//
// KERNEL ASKS. KernelSeam::Ask1/Ask2 record a `kernel.<op>` child span
// carrying refinery.question and refinery.answer, so the wire text is
// recorded once at the ONE ask chokepoint rather than per reader.
//
// DECLINES. A refusal site that wants precision calls declineSpan(gate,
// operandExpr, heldSpelling): it records refinery.gate /
// refinery.operand / refinery.held AND renders the undetermined
// sentence by the specification's projection template
//
//     <construct>: <gate> — <operand construct> held <held>
//
// so the printed sentence and the trace are one carrier and cannot
// drift. A seam that has not adopted the helper still produces a span
// with its reader id and range, and its projection falls back to
// `<construct>: <reader> declined` — a visible work item, never an
// accepted state.
//
// LAST TOUCH. A flow-fact walk that declines because some STATEMENT
// disturbed a container (MapRead.cpp's disturbance checks, the
// analogous ones in FlowingWindow.cpp) knows that statement's own
// spelling and range at the moment it refuses. noteLastTouch records
// it on the currently open span as refinery.last-touch, spelled
// `<kind> by <construct>  @<range>` — "havocked" for an opaque call
// that could have changed the container, "written" for a direct
// write, "forgotten" for anything else the walk dropped on purpose. A
// decline with no such statement to name (the container was never
// reachable, or the reader's own seed was never narrowed at all)
// records nothing, exactly as an untraced run would.
//
// SENTENCES. Only UNDETERMINED sentences are projected. The
// "undetermined: " prefix the sweep counts on is untouched; only the
// body after it becomes the projection. Error sentences are matched
// against corpus markers and this unit never rewrites them.
//
// THE BINDING LEDGER. A read whose derivation stops at a bare name
// answers "the name held nothing" and names no construct — the true
// blocker is in the name's BINDING statement, which the read never
// walked. The ledger closes that: at every point a local's value is
// derived FOR ITS DECLARATION, the produced span subtree is recorded
// against that VarDecl, and a read that leafs at a bare name reclaims
// the subtree into the document's `chain`. Nearest binding first,
// recursive, cycles refused by decl. Off costs nothing — the ledger is
// a member of the trace and exists only while one is installed.
//
// The C++ form differs from Go's and Rust's in WHERE it records, and
// the difference is forced by this adapter's own shape: the readers
// RE-DERIVE a local's window at each use (localVarWindowAtUse walks
// Var.getInit() afresh every time), so there is no single
// environment-write moment to hook. The ledger therefore records at the
// FIRST traced derivation of each VarDecl's initializer, wherever that
// falls. Because derivation-scoped recording already nests a use-site
// re-derivation's initializer spans under the reading dispatcher, many
// shapes never leaf at a bare name at all and never chain — the ledger
// covers the shapes whose dispatcher span was REFUSED (a derivation
// opened directly under the root at a line other than the requested
// one), where the whole sub-walk would otherwise be dropped.
//
// The projection still reads the MAIN root. The chain sharpens the work
// item; it never changes the sentence.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_DERIVATIONTRACE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_DERIVATIONTRACE_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang {
class ASTContext;
class Expr;
class SourceManager;
class LangOptions;
class VarDecl;
class Stmt;
} // namespace clang

namespace clang::tidy::refined {

/// One recorded step of a derivation. Field names and value domains
/// mirror diagnostics/trace.schema.json exactly.
struct TraceSpan {
  /// Assigned at EMISSION, in tree order (root, depth-first, chained
  /// roots after) — empty while the tree is being built, because walk
  /// order is not emitted order once a chain is reclaimed.
  std::string Id;
  std::string Name;
  /// "answered" or "declined" — the only two states.
  std::string Status = "declined";
  std::optional<uint64_t> DurationNs;

  // The refinery.* attributes. An empty string means the attribute is
  // absent from the emitted JSON.
  std::string Language;  ///< refinery.language  (root span only)
  std::string Position;  ///< refinery.position  (root span only)
  std::string Construct; ///< refinery.construct
  std::string Range;     ///< refinery.range
  std::string Answer;    ///< refinery.answer
  std::string Gate;      ///< refinery.gate
  std::string Operand;   ///< refinery.operand
  std::string Held;      ///< refinery.held
  std::string Question;  ///< refinery.question
  std::string LastTouch; ///< refinery.last-touch

  /// The failing operand's own source spelling. Not an emitted
  /// attribute — the schema carries the operand as a RANGE — but the
  /// projection template names the operand by its construct, so the
  /// spelling is kept here rather than re-read from source at print
  /// time.
  std::string OperandConstruct;

  std::vector<std::unique_ptr<TraceSpan>> Children;
};

/// One trace: the language, the judged position it explains, and the
/// root span. Owns the whole span tree.
class DerivationTrace {
public:
  /// Timed is the adapter's existing timing flag, passed TOGETHER with
  /// TraceVerdict: only then does every span carry durationNs.
  /// TraceVerdict alone leaves the field absent, which is what keeps an
  /// explained run free of clock reads it was not asked for.
  DerivationTrace(clang::ASTContext &Context, std::string Position,
                  unsigned RequestedLine, bool Timed);

  /// True when spans record their own elapsed time.
  bool timed() const { return Timed; }

  /// The judged position this trace explains ("path:line").
  const std::string &position() const { return Position; }

  /// The source line the TraceVerdict option asked about. A span whose own
  /// range does not touch this line is not recorded.
  unsigned requestedLine() const { return RequestedLine; }

  clang::ASTContext &context() const { return Context; }

  /// The requested line's own source text, trimmed — the root span's
  /// construct. Empty when the line is not in the main file.
  std::string requestedLineText() const;
  /// `path:line:1-line:<width+1>` for the requested line — the root
  /// span's range, wide enough to contain every child's.
  std::string requestedLineRange() const;

  /// The whole trace as schema-valid JSON, two-space indented.
  std::string toJson() const;

  /// True once at least one dispatch seam recorded a span.
  bool hasSpans() const { return Root && !Root->Children.empty(); }

  // --- span construction, used by SpanScope and the ask chokepoint ---

  /// Opens a child span under the current open span and makes it
  /// current. Returns the span, or nullptr when Loc does not touch the
  /// requested line.
  TraceSpan *open(llvm::StringRef Name, clang::SourceLocation Begin,
                  clang::SourceLocation End);
  /// Opens a child span with no source range of its own (a kernel ask
  /// inherits its parent reader's construct and range).
  TraceSpan *openInherited(llvm::StringRef Name);
  /// Closes Span, restoring the previously current span.
  void close(TraceSpan *Span);

  /// Records the failing operand of a decline as an ANSWERED child of
  /// the declining span, carrying that operand's own construct and
  /// range.
  ///
  /// The projection template names the operand by its CONSTRUCT while
  /// the schema carries it as a RANGE, so a reader of the emitted
  /// document — the conformance harness, a cross-language diff — can
  /// only recover the spelling from a span that covers that range. When
  /// no step of the derivation happens to have opened one (a bare `t`
  /// inside `t - REFERENCE` is nobody's dispatch seam), the document
  /// cannot reproduce the sentence the checker printed, and
  /// "sentence == projection" fails on a spelling difference rather than
  /// on a real disagreement. This child closes that: the operand is a
  /// step the derivation genuinely read, and recording what it held is
  /// the same act every other span performs.
  ///
  /// ANSWERED, so it never wins the deepest-declined tie-break away from
  /// the leaf it belongs to. A no-op when a covering span already exists
  /// — the ordinary case, where a real dispatch seam named the operand.
  void noteOperandSpan(TraceSpan &Declining, const std::string &OperandRange,
                       const std::string &OperandConstruct,
                       llvm::StringRef HeldSpelling);

  /// True when some span anywhere under the root spells OperandRange
  /// and carries a construct — the test noteOperandSpan uses to stay a
  /// no-op wherever the derivation already names the operand.
  bool coversRange(const std::string &OperandRange) const;

  /// A dispatcher whose own span the requested line refused still runs
  /// its whole sub-walk, and every step inside that walk asks to open a
  /// span of its own. Without a record of the refusal each such step is
  /// offered to the ROOT and re-tested against the requested line — so a
  /// step spelled ON the requested line, inside a derivation the line
  /// did not select, would open as a derivation of its own and graft an
  /// unrelated walk onto the document. These two calls bracket a refused
  /// dispatcher so its steps are refused with it, as one group.
  void enterRefusedDerivation() { ++RefusedDepth; }
  void leaveRefusedDerivation() {
    if (RefusedDepth > 0)
      --RefusedDepth;
  }
  /// True while a refused dispatcher's sub-walk is running.
  bool inRefusedDerivation() const { return RefusedDepth > 0; }
  /// The span a decline or an ask attaches to, or nullptr when no
  /// dispatch seam has a span open. The ROOT is never returned: a
  /// decline recorded at a position no seam opened a span for belongs to
  /// no step of this position's derivation, and writing it onto the root
  /// would both put decline attributes on a span the specification
  /// reserves for language/position and make the root itself the
  /// deepest declined span the projection reads.
  TraceSpan *current() const {
    return (Current && Current != Root.get()) ? Current : nullptr;
  }

  /// The projection of the deepest declined span, per the template
  /// `<construct>: <gate> — <operand construct> held <held>`, falling
  /// back to `<construct>: <name> declined` when no gate was recorded.
  /// Empty when the trace holds no declined span.
  std::string projection() const;

  /// The same projection read from ONE subtree — the span a report site
  /// has open, so the sentence it prints is the projection of its own
  /// derivation rather than of whatever else the translation unit
  /// recorded. Empty when the subtree holds no declined span.
  static std::string projectionOf(const TraceSpan &Subtree);

  /// The projection template's `<operand construct>`: the spelling of a
  /// span covering the leaf's operand range exactly, else the spelling
  /// the decline site recorded, else the raw range.
  static std::string operandConstructFor(const TraceSpan &Subtree,
                                         const TraceSpan &Leaf);

  // --- the binding ledger ---

  /// Records Span as a derivation that produced Var's bound value, at
  /// source offset Offset — the offset of the WRITE, so a place written
  /// more than once keeps every write and the read picks the last one
  /// at-or-before its own offset.
  ///
  /// Within ONE offset the FIRST recording wins: this adapter's readers
  /// re-derive a local at every use, so the same write is offered many
  /// times in one run, and the first offer is the walk that produced the
  /// value rather than a repeat of it under a later reader.
  ///
  /// Span stays owned by the tree it was opened in; the ledger holds a
  /// pointer, and reclaiming COPIES the subtree into `chain` rather than
  /// moving nodes out of the main tree — a subtree that is also nested
  /// under an answered reader must keep standing where it is.
  void recordBinding(const clang::VarDecl *Var, const TraceSpan *Span,
                     unsigned Offset);

  /// Reclaims Var's recorded derivation into `chain`, then recursively
  /// reclaims any binding its own deepest declined leaf stops at.
  /// Nearest binding first. A Var already reclaimed in this trace is
  /// refused — that is the cycle rule, keyed by decl.
  ///
  /// ReadOffset is the source offset of the READ doing the reclaiming:
  /// a place written more than once reclaims the LAST write at or before
  /// it, which is the write whose value the read actually sees.
  void reclaimChain(const clang::VarDecl *Var, unsigned ReadOffset);

  /// The VarDecl a bare-name leaf names, paired with that leaf's own
  /// source offset — the read offset the next reclaim resolves against.
  /// Both are absent when the leaf named a real construct rather than a
  /// bare name: such a leaf already says what blocked.
  std::pair<const clang::VarDecl *, unsigned>
  bareNameBindingOf(const TraceSpan &Subtree) const;

  /// Registers the VarDecl a span's own range belongs to, so a
  /// bare-name leaf can be resolved back to a decl without re-parsing
  /// the construct text. Keyed by the span's range spelling; Offset is
  /// that read's own source offset.
  void noteNameRange(const std::string &Range, const clang::VarDecl *Var,
                     unsigned Offset);

  /// path:line:col-line:col for a source range, or "" when either end
  /// is not a file location.
  std::string rangeText(clang::SourceLocation Begin,
                        clang::SourceLocation End) const;
  /// The source spelling of one sub-expression, read through the Lexer.
  std::string constructText(clang::SourceLocation Begin,
                            clang::SourceLocation End) const;
  /// Free-standing form: the same spelling from an explicit context, so
  /// a decline renders identically whether or not a trace is installed.
  static std::string constructTextOf(clang::ASTContext &Context,
                                     const clang::Expr *Node);
  /// The shared body both spellings use: one line of source text, with
  /// interior whitespace collapsed.
  static std::string spellingOf(clang::ASTContext &Context,
                                clang::SourceLocation Begin,
                                clang::SourceLocation End);
  /// True when the range touches the requested line.
  bool touchesRequestedLine(clang::SourceLocation Begin,
                            clang::SourceLocation End) const;

private:
  /// The main file's buffer paired with the requested line's own text
  /// within it, or nothing when no such line exists.
  std::optional<std::pair<llvm::StringRef, llvm::StringRef>>
  requestedLineBuffer() const;

  /// A deep copy of Subtree. Ids are left empty — emission assigns every
  /// id in tree order, so a chained root's ids follow the main tree's
  /// without this copy having to reserve any.
  std::unique_ptr<TraceSpan> copyOfSubtree(const TraceSpan &Subtree);

  clang::ASTContext &Context;
  std::string Position;
  unsigned RequestedLine;
  bool Timed = false;
  std::unique_ptr<TraceSpan> Root;
  TraceSpan *Current = nullptr;
  /// How many refused dispatchers are currently on the stack.
  unsigned RefusedDepth = 0;

  /// The binding ledger. One entry per WRITE — a place written more than
  /// once keeps them all, and a read resolves to the last write at or
  /// before its own offset.
  struct BindingEntry {
    const clang::VarDecl *Var;
    const TraceSpan *Span;
    unsigned Offset;
  };
  std::vector<BindingEntry> Bindings;

  /// The ranges that spell a bare read of a local, each with that read's
  /// own source offset.
  struct NameRangeEntry {
    std::string Range;
    const clang::VarDecl *Var;
    unsigned Offset;
  };
  std::vector<NameRangeEntry> NameRanges;
  /// Reclaimed roots, nearest binding first — the document's `chain`.
  std::vector<std::unique_ptr<TraceSpan>> Chain;
  /// Every decl already reclaimed into Chain: the cycle rule, by decl.
  std::vector<const clang::VarDecl *> Reclaimed;
};

/// Rewrites an absolute path to one relative to the repository root, per
/// the specification's rule that `refinery.position` and
/// `refinery.range` are spelled repo-relative in the emitted document
/// whatever the adapter's internal form. The root is found by walking up
/// from the path for the directory holding `packages/tests`; a path
/// outside any such tree is returned unchanged, which is what keeps a
/// system header's own range spelled the only way it can be.
std::string repoRelativePath(llvm::StringRef Path);

/// Installs Trace as the active trace for the current thread for the
/// lifetime of the object. Nested installs are not expected; the outer
/// one is restored on destruction.
class ActiveTrace {
public:
  explicit ActiveTrace(DerivationTrace *Trace);
  ~ActiveTrace();
  ActiveTrace(const ActiveTrace &) = delete;
  ActiveTrace &operator=(const ActiveTrace &) = delete;

private:
  DerivationTrace *Previous;
};

/// The active trace for the current thread, or nullptr. Every seam's
/// first act; when it is nullptr the seam does nothing further.
DerivationTrace *activeTrace();

/// Opens a span on entry to a DISPATCH seam and closes it on return.
/// Costs one null test when no trace is active.
class SpanScope {
public:
  /// Name is the adapter-local reader id; Node supplies the span's own
  /// construct spelling and range.
  SpanScope(llvm::StringRef Name, const clang::Expr *Node);
  SpanScope(llvm::StringRef Name, clang::SourceLocation Begin,
            clang::SourceLocation End);
  ~SpanScope();
  SpanScope(const SpanScope &) = delete;
  SpanScope &operator=(const SpanScope &) = delete;

  /// Records the derived set or window on this span and marks it
  /// answered. A no-op when no span is open.
  void answered(llvm::StringRef DerivedSpelling);

  /// True when this scope actually opened a span.
  bool recording() const { return Span != nullptr; }

  /// Records this scope's span in the binding ledger as the derivation
  /// that produced Var's bound value. A no-op when no span is open or
  /// when Var already has a recorded derivation — first recording wins.
  void recordsBindingFor(const clang::VarDecl *Var);

private:
  void start(llvm::StringRef Name, clang::SourceLocation Begin,
             clang::SourceLocation End);

  DerivationTrace *Trace = nullptr;
  TraceSpan *Span = nullptr;
  /// True when the requested line refused this scope's span. The
  /// sub-walk still runs, so the scope holds the refusal open for its
  /// duration and releases it on destruction.
  bool Refused = false;
  /// Nanoseconds on the steady clock at entry, read only under timing.
  uint64_t StartedNs = 0;
};

/// Records a named gate refusal on the currently open span and returns
/// the projected sentence body — the text that goes after
/// "undetermined: ", by the specification's one template
///
///     <construct>: <gate> — <operand construct> held <held>
///
/// The sentence is identical with and without a trace installed: both
/// read the same three pieces off the same source. What tracing adds is
/// the recorded attributes, never different prose.
///
/// SiteExpr is the sub-expression the derivation is judging (the span's
/// own construct); OperandExpr is the sub-expression the premise failed
/// on. They are the same expression wherever a reader refuses on its
/// own root. Gate is the named premise (`chrono-duration-source-not-
/// literal`); HeldSpelling is what the operand carried at the failure,
/// in the checker's own set spelling.
std::string declineSpan(clang::ASTContext &Context, llvm::StringRef Gate,
                        const clang::Expr *SiteExpr,
                        const clang::Expr *OperandExpr,
                        llvm::StringRef HeldSpelling);

/// Records a `kernel.<op>` child span carrying the wire text both ways.
/// Called from the ONE ask chokepoint (KernelSeam), never per reader.
void recordKernelAsk(llvm::StringRef Symbol, const std::string &Question,
                     const std::optional<std::string> &Answer);

/// Records WHERE a value was last touched on the currently open span, as
/// refinery.last-touch = `<Kind> by <construct>  @<range>`. Kind is
/// exactly one of "written", "forgotten", "havocked" — the vocabulary a
/// disturbance walk (MapRead.cpp's lastWriteToKey/literalKeysOfLocalMap,
/// FlowingWindow.cpp's own equivalents) already sorts its own refusals
/// into: "havocked" for an opaque call that could have replaced the
/// container's contents, "written" for a direct write the walk chose not
/// to read (a variable-key subscript, a second write it cannot compare),
/// "forgotten" for anything else the walk drops on purpose (an
/// intervening erase/merge/iterator-yielding call, an address taken).
///
/// TouchStmt supplies both the construct spelling (DerivationTrace's own
/// spellingOf) and the range. A no-op with no trace installed, with no
/// span open (the decline is not inside a derivation this trace is
/// explaining), or with a null TouchStmt — the caller found no statement
/// to name, and the decline records nothing rather than an invented one.
void noteLastTouch(llvm::StringRef Kind, const clang::Stmt *TouchStmt);

/// Notes that NameExpr spells a bare read of Var, so a leaf landing on
/// that expression's range resolves back to the decl whose binding
/// derivation the chain should reclaim. A no-op with no trace installed.
void noteNameRangeOf(const clang::Expr *NameExpr, const clang::VarDecl *Var);

/// Reclaims the binding derivations behind a report site's own bare-name
/// leaves into the document's `chain`. Called by a reporting dispatcher
/// alongside projectedSentence: the sentence comes from the MAIN root's
/// deepest declined span and is untouched by this, while the chain adds
/// the derivation the read never walked. A no-op with no trace, and a
/// no-op when the leaf named a real construct rather than a bare name.
void reclaimBindingChain();

/// The same, for a leaf the caller already knows the decl of — the
/// bare-name case a judgment dispatcher recognizes structurally
/// (a DeclRefExpr flowing value) rather than by inspecting the leaf.
/// ReadExpr is that read, whose offset selects the last write at or
/// before it.
void reclaimBindingChainFor(const clang::VarDecl *Var,
                            const clang::Expr *ReadExpr);

/// The undetermined sentence body for a report site, given the sentence
/// that site would render on its own.
///
/// The specification makes the printed sentence the projection of the
/// trace's DEEPEST declined span, so that the two cannot drift. A
/// reader below the reporting dispatcher may have named a gate the
/// reporter does not know about — the instant-difference step under a
/// duration count is exactly that — and its span is deeper, so its
/// projection is the sentence. With no trace installed, or with no
/// deeper span than the reporter's own, the site's own sentence stands
/// unchanged, which is what keeps every already-adopted sentence
/// byte-identical.
std::string projectedSentence(const std::string &OwnSentence);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_DERIVATIONTRACE_H
