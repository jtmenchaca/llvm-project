//
// The three-rung read this file's own header names:
//
//   RUNG 1 — recognition (isExternalFunctionCall): a call whose
//   resolved callee has no body anywhere in its own redeclaration
//   chain and whose declaration sits outside the project root.
//
//   RUNG 2 — the manifest (ext.2): a sibling `<library>.manifest.json`
//   beside EntryDirectory, keyed by the callee's OWN LIBRARY name (the
//   declaring file's own basename minus extension, libraryNameOf
//   below), stating each function's entry contract as the RULED
//   cases-schema's own
//   Case union (docs/one-checker/fact-schema.md) — the SAME shape
//   FactExport.cpp writes for a return position, reused here for an
//   ENTRY position instead of inventing the PythonArgParser string
//   grammar binding_manifest.rs parses: the task's own instruction
//   prefers "the SAME schema as facts.json ... prefer the one ruled
//   schema" once a choice exists between the two. A call recognized
//   external with NO manifest row for its own name stays rung 1's
//   plain named decline.
//
//   RUNG 3 — the fact (ext.3): a `<qualified-name>.facts.json` sibling
//   (the SAME envelope FactExport.cpp's own producer writes, keyed by
//   the manifest's own `producer` field) seeds the call's return
//   window — read via functions.<producer>.return.cases[0]. A
//   manifest row with no such fact file names the missing producer
//   rather than answering a value, per python-c-extension-boundary.md's
//   ladder ("a manifest row with no C++ fact declines naming the
//   missing producer").
//
// A recognized-external call with a manifest row AND a producer fact
// is not this file's own DETERMINATION path (it does not itself seed
// the call's window into RefinedWindows.h's sink) — it is documented
// as READ, and left for the wiring unit (RefinedCheck.cpp, out of this
// lane's scope) to consume the returned Case the same way FactExport's
// own return.cases is consumed by the Python side today.
//
// BEFORE RUNG 1's PLAIN DECLINE, two shapes are read off the recognized
// call itself and never reach "unmodeled" naming at all:
//
//   A void return, or an UNCONSTRAINED double/float return (no
//   rfl::Validator wrapper), owes no window question — see
//   bodilessReturnOwesNoWindow, below. Both are fully-known declared
//   facts (the type IS the whole image, the same reading
//   bodilessDeclaredReturnWindow already gives an integer return); a
//   void call has no consumer to withhold a window from, and an
//   unconstrained float's own "whole image" (the NaN/+-infinity-
//   admitting binary64 domain) has no FINITE window to record.
//
//   A LambdaExpr argument at a std::function-typed parameter (the
//   callback-registration shape, register_slot's own fixture) has its
//   own body re-walked with this SAME three-rung ladder — see
//   walkCallbackArgument, below, and its own doc comment for the
//   measured clang RecursiveASTVisitor gap (TraverseLambdaExpr does
//   not descend into a lambda body by default) this routes around.
//
//===----------------------------------------------------------------------===//

#include "ExternalModule.h"
#include "CallResultWindow.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when Path (an absolute path, as every FunctionDecl::getLocation
/// resolves to once printed through the SourceManager) does not sit
/// under ProjectRoot — the "installed header, system header, or
/// extern "C" declaration with no in-project definition" test the
/// header names. An empty ProjectRoot never excludes anything (every
/// declaration reads as external, matching a resolver-less test entry
/// point's own honest floor — nothing to compare against).
bool locationIsOutsideProjectRoot(llvm::StringRef Path,
                                   llvm::StringRef ProjectRoot) {
  if (ProjectRoot.empty())
    return true;
  return !Path.starts_with(ProjectRoot);
}

/// True when every declaration in Callee's own redeclaration chain
/// carries no body — the resolved definition (if any) is found by
/// walking every redecl, not merely the first prototype the call
/// expression happens to reference (a function forward-declared then
/// defined later in the SAME translation unit is not external; only
/// FunctionDecl::hasBody() on the REDECLARATION CHAIN as a whole
/// answers that correctly, since hasBody() on a single earlier
/// prototype alone would read false even for an in-TU function).
bool noRedeclarationHasABody(const clang::FunctionDecl *Callee) {
  for (const clang::FunctionDecl *Redecl : Callee->redecls()) {
    if (Redecl->hasBody())
      return false;
  }
  return true;
}

} // namespace

bool isExternalFunctionCall(const clang::FunctionDecl *Callee,
                             llvm::StringRef ProjectRoot) {
  if (!Callee)
    return false;
  if (!noRedeclarationHasABody(Callee))
    return false;

  clang::ASTContext &Context = Callee->getASTContext();
  clang::SourceManager &SM = Context.getSourceManager();
  clang::SourceLocation Loc = SM.getSpellingLoc(Callee->getLocation());
  // The standard library and the SDK are the language's own surface —
  // other units model std::/C calls by their own spec clauses, and a
  // builtin has no module at all. Measured: without this exclusion
  // every std::move/std::locale::global/fscanf call in the corpus read
  // as an unmodeled external module. An external MODULE is a bodiless
  // declaration in a non-system header outside the project root.
  if (Loc.isInvalid() || SM.isInSystemHeader(Loc) ||
      Callee->getBuiltinID() != 0)
    return false;
  llvm::StringRef FilePath = SM.getFilename(Loc);
  if (FilePath.empty())
    return false;
  return locationIsOutsideProjectRoot(FilePath, ProjectRoot);
}

namespace {

/// The library name a manifest/fact pair is keyed by: the declaring
/// header's own basename, minus its extension ("torch/csrc/api.h" ->
/// "api") — mirrors binding_manifest.rs's own module-name keying
/// (`<module_name>.manifest.json`), restated for C++ since a header
/// has no Python-style import name to read instead. A declaration
/// with no location (a builtin) names itself "<builtin>", which no
/// real manifest file will ever match — every builtin call therefore
/// stays rung 1's plain named decline, never a false manifest hit.
std::string libraryNameOf(const clang::FunctionDecl *Callee) {
  clang::ASTContext &Context = Callee->getASTContext();
  clang::SourceManager &SM = Context.getSourceManager();
  llvm::StringRef FilePath =
      SM.getFilename(SM.getSpellingLoc(Callee->getLocation()));
  if (FilePath.empty())
    return "<builtin>";
  llvm::StringRef Stem = llvm::sys::path::stem(FilePath);
  return Stem.str();
}

/// One manifest ENTRY position, read straight off the ruled cases-
/// schema's own Case union (fact-schema.md) — a scalar
/// `{"sort":"number","set":{...}}`/`{"sort":"string","set":{...}}`
/// position, exactly FactExport.cpp's own entryRowJson shape reused
/// for reading instead of writing. Every entry in a manifest row is
/// judged in POSITIONAL order against the call's own arguments — a
/// manifest states no parameter NAME (unlike binding_manifest.rs's
/// PythonArgParser strings), since a C++ call's own argument list is
/// already positional and this schema carries no name field per
/// position.
struct ManifestEntryCase {
  std::string Sort; // "number" or "string" — the two sorts this reader judges
  llvm::json::Value SetWire; // the wire-format `set` object, re-serialized verbatim for the kernel ask
};

/// One function's manifest row: its own entry Cases, in positional
/// order, and the PRODUCER key naming the `<producer>.facts.json`
/// sibling ext.3 reads for its return. A row with a malformed Case
/// (missing "sort", or a "sort" this reader does not judge) is
/// dropped from ParsedManifest.Functions entirely — a row this reader
/// cannot fully parse is not a row it can partially trust, the same
/// "declines the WHOLE ... never a partial parse" rule
/// binding_manifest.rs's own parse_entry_contract keeps.
struct ManifestFunctionRow {
  std::vector<ManifestEntryCase> Entries;
  std::string Producer;
};

struct ParsedManifest {
  llvm::StringMap<ManifestFunctionRow> Functions;
};

/// Reads one entry position's Case object (fact-schema.md's union) —
/// answers std::nullopt for anything this reader's own two-sort scope
/// does not cover ("boolean"/"null"/"object", a sequence position, or
/// a malformed object with no "sort" string at all).
std::optional<ManifestEntryCase> parseEntryCase(const llvm::json::Value &V) {
  const llvm::json::Object *Obj = V.getAsObject();
  if (!Obj)
    return std::nullopt;
  const llvm::json::Value *SortV = Obj->get("sort");
  if (!SortV)
    return std::nullopt;
  std::optional<llvm::StringRef> Sort = SortV->getAsString();
  if (!Sort || (*Sort != "number" && *Sort != "string"))
    return std::nullopt;
  const llvm::json::Value *SetV = Obj->get("set");
  if (!SetV)
    return std::nullopt;
  return ManifestEntryCase{Sort->str(), *SetV};
}

/// Reads `<EntryDirectory>/<library>.manifest.json` — `std::nullopt`
/// when the file does not exist at all (no manifest is not an error;
/// it is rung 1's own plain decline territory, mirroring
/// binding_manifest.rs's own discover_manifest contract) OR
/// EntryDirectory is empty (a resolver-less test entry point). A
/// manifest file that DOES exist but is not readable/parseable JSON,
/// or whose top level is not an object, also answers std::nullopt —
/// this reader has no separate "manifest present but broken" signal
/// distinct from "no manifest," since either way rung 1's own named
/// decline is the honest statement (a broken manifest is not a
/// contract this checker can partially trust, same discipline
/// binding_manifest.rs's read_manifest keeps, restated here as a
/// nullopt rather than a Result<T, String> since this reader's own
/// caller has no separate "manifest broken" sentence to speak yet).
std::optional<ParsedManifest> readManifest(llvm::StringRef EntryDirectory,
                                            llvm::StringRef Library) {
  if (EntryDirectory.empty())
    return std::nullopt;
  llvm::SmallString<256> Path(EntryDirectory);
  llvm::sys::path::append(Path, (Library + ".manifest.json").str());
  if (!llvm::sys::fs::exists(Path))
    return std::nullopt;

  auto BufferOrError = llvm::MemoryBuffer::getFile(Path);
  if (!BufferOrError)
    return std::nullopt;
  llvm::Expected<llvm::json::Value> Parsed =
      llvm::json::parse((*BufferOrError)->getBuffer());
  if (!Parsed) {
    llvm::consumeError(Parsed.takeError());
    return std::nullopt;
  }
  const llvm::json::Object *Root = Parsed->getAsObject();
  if (!Root)
    return std::nullopt;

  ParsedManifest Manifest;
  for (const auto &KV : *Root) {
    const llvm::json::Object *Row = KV.second.getAsObject();
    if (!Row)
      continue;
    const llvm::json::Value *ProducerV = Row->get("producer");
    std::optional<llvm::StringRef> Producer =
        ProducerV ? ProducerV->getAsString() : std::nullopt;
    if (!Producer)
      continue;
    const llvm::json::Array *EntryArr = Row->getArray("entry");
    ManifestFunctionRow FunctionRow;
    FunctionRow.Producer = Producer->str();
    bool EveryEntryReads = true;
    if (EntryArr) {
      for (const llvm::json::Value &EntryV : *EntryArr) {
        std::optional<ManifestEntryCase> Case = parseEntryCase(EntryV);
        if (!Case) {
          EveryEntryReads = false;
          break;
        }
        FunctionRow.Entries.push_back(std::move(*Case));
      }
    }
    // A row whose own entry list this reader cannot fully parse is
    // dropped entirely — the same all-or-nothing rule FactExport.cpp's
    // own entry_rows applies on the write side, restated for reading:
    // a partially-read entry contract is not a contract this checker
    // can judge arguments against.
    if (!EveryEntryReads)
      continue;
    Manifest.Functions[KV.first] = std::move(FunctionRow);
  }
  return Manifest;
}

/// Reads `<EntryDirectory>/<producer>.facts.json` and answers the
/// return position's own first Case, when its sort is "number" — the
/// SAME envelope FactExport.cpp writes (fact-schema.md's ruled
/// envelope), so this reader is FactExport's own consumer twin,
/// restated in C++ rather than shared code, since the producer and
/// this consumer sit in two different translation units with no
/// shared library boundary between them (an in-process, link-time
/// consumer, per the task's own "you own the IN-PROCESS link-time
/// consumer" scoping — the popen-crossing ForeignEdge reader is a
/// different lane's own unit). std::nullopt for a missing file, an
/// unparseable file, or a return Case whose own sort is not "number"
/// (this reader's own floor, mirroring FactExport's own integer/float
/// scope — a string- or object-returning producer is a case this
/// reader does not yet consume).
std::optional<llvm::json::Value> readProducerReturnCase(
    llvm::StringRef EntryDirectory, llvm::StringRef Producer) {
  if (EntryDirectory.empty())
    return std::nullopt;
  llvm::SmallString<256> Path(EntryDirectory);
  llvm::sys::path::append(Path, (Producer + ".facts.json").str());
  if (!llvm::sys::fs::exists(Path))
    return std::nullopt;

  auto BufferOrError = llvm::MemoryBuffer::getFile(Path);
  if (!BufferOrError)
    return std::nullopt;
  llvm::Expected<llvm::json::Value> Parsed =
      llvm::json::parse((*BufferOrError)->getBuffer());
  if (!Parsed) {
    llvm::consumeError(Parsed.takeError());
    return std::nullopt;
  }
  const llvm::json::Object *Root = Parsed->getAsObject();
  if (!Root)
    return std::nullopt;
  // envelope identity: "refined":{"kind":"fact-artifact"}, no version
  // field — a mismatch here is the decline, independent of any other
  // field (fact-schema.md's own strict-parse rule).
  const llvm::json::Object *RefinedObj = Root->getObject("refined");
  if (!RefinedObj)
    return std::nullopt;
  std::optional<llvm::StringRef> Kind =
      RefinedObj->getString("kind");
  if (!Kind || *Kind != "fact-artifact")
    return std::nullopt;
  if (RefinedObj->get("version"))
    return std::nullopt; // the RETIRED v1 field's mere presence is the decline

  const llvm::json::Object *Functions = Root->getObject("functions");
  if (!Functions)
    return std::nullopt;
  const llvm::json::Object *FunctionRow = Functions->getObject(Producer);
  if (!FunctionRow)
    return std::nullopt;
  const llvm::json::Object *ReturnObj = FunctionRow->getObject("return");
  if (!ReturnObj)
    return std::nullopt;
  const llvm::json::Array *Cases = ReturnObj->getArray("cases");
  if (!Cases || Cases->empty())
    return std::nullopt;
  const llvm::json::Object *FirstCase = (*Cases)[0].getAsObject();
  if (!FirstCase)
    return std::nullopt;
  std::optional<llvm::StringRef> Sort = FirstCase->getString("sort");
  if (!Sort || *Sort != "number")
    return std::nullopt;
  return (*Cases)[0];
}

/// One call's own crossing-fit judge over ONE positional argument: the
/// argument's own WindowNarrowing.h-derived window (a bare parameter,
/// a local, or an integer literal — the same three shapes
/// returnStmtWindow already reads for a return position, reused here
/// for a call ARGUMENT), asked against the manifest Case's own wire
/// `set` via kernel_scalar_subset — the numeric twin of
/// binding_manifest.rs's own entry_crossing_fits, restated for a
/// statically-typed C++ argument rather than a dynamic AbstractValue
/// (a C++ call site has no runtime "Kind" to dispatch on; the
/// argument's own declared/derived window IS its crossing-fit
/// evidence). A string-sorted Case, or an argument this unit cannot
/// derive a window for (a call result, a field access, a compound
/// expression), is left UNJUDGED — never refused — matching
/// entry_crossing_fits' own "a kernel that cannot decide leaves the
/// crossing unjudged" posture.
///
/// EnclosingConditions is the call site's own enclosing-if THEN-branch
/// chain (the same ActiveConditions GuardedIndex.cpp's IndexCollector /
/// GuardedDivide.cpp's DivisionCollector track), applied to a bare
/// PARAMETER argument via narrowWindowByCondition exactly the way
/// GuardedIndex.cpp narrows an index's window before its own
/// containment check — a bare parameter's UNNARROWED declared-type
/// window was this reader's own bug (measured: calls_manifest_entry_
/// fits_no_producer's `maybe_bounded`, guarded to [0, 100], was read at
/// its full unguarded int32_t window and wrongly refused a manifest
/// Case its narrowed value actually fits inside). A local VarDecl
/// argument is unaffected (localVarWindowAtUse already folds any
/// single-level enclosing if-guard on ITS OWN reassignments internally,
/// per WindowNarrowing.h's own doc) — EnclosingConditions is applied to
/// the bare-parameter branch only.
std::optional<bool>
argumentCrossingFits(clang::ASTContext &Context,
                      const clang::CompoundStmt &Body,
                      const clang::Expr *Argument,
                      const ManifestEntryCase &Case, KernelSeam *Seam,
                      const std::vector<const clang::Expr *>
                          &EnclosingConditions) {
  if (!Seam || !Seam->IsLive())
    return std::nullopt;
  if (Case.Sort != "number")
    return std::nullopt; // this rung judges numeric crossings only; string crossings are read but not yet judged

  const clang::Expr *Value = Argument->IgnoreParenImpCasts();
  std::optional<SignedWindow> Window;
  if (const clang::ParmVarDecl *Param = signedParam(Value)) {
    Window = signedIntegerWindow(Context, Param->getType());
    if (Window) {
      for (const clang::Expr *Cond : EnclosingConditions)
        narrowWindowByCondition(Cond, Param, *Window);
    }
  } else if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Value)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
      if (Var->isLocalVarDecl())
        Window = localVarWindowAtUse(Context, Body, *Var, Ref->getBeginLoc());
  } else if (std::optional<int64_t> Literal = integerLiteralValue(Value)) {
    Window = SignedWindow{*Literal, *Literal};
  }
  if (!Window)
    return std::nullopt;

  std::string ArgumentWire = windowWire(Window->Lo, Window->Hi);
  std::string CaseWire;
  llvm::raw_string_ostream(CaseWire) << Case.SetWire;
  std::optional<std::string> Answer =
      Seam->Ask2("kernel_scalar_subset", ArgumentWire, CaseWire);
  if (!Answer)
    return std::nullopt;
  return Answer->find(R"("subset":true)") != std::string::npos;
}

/// True when Callee's declared return type owes NO window question at
/// all — a `void` return (no consumer position exists for a call this
/// checker never asks anything about the result of), an UNCONSTRAINED
/// double/float return carrying no rfl::Validator wrapper
/// (isBinaryFloatType accepts it, readDeclaredValidator on the return
/// type does not — a declared-refinement-typed float return is a
/// narrower construct DeclaredJudgment.cpp's own ladder reads, left
/// untouched here), or a raw POINTER return (isPointerType). A plain
/// double/float return's own "whole image" is the NaN/+-infinity-
/// admitting binary64 domain — the exact same "declared grade: the
/// type is the whole image" reading bodilessDeclaredReturnWindow
/// already states for a fixed-width signed integer return, restated
/// for the one other scalar sort this checker recognizes but has no
/// FINITE window to enclose (FloatWindow's own invariant is both
/// endpoints finite, so this domain is never RECORDED as one — there
/// is simply no bounded fact to name a missing manifest for, the same
/// way a void return has none).
///
/// A raw pointer return's own declared-grade fact is A11.seed.boundary's
/// own claim, stated verbatim: "a pointer from a foreign call (a C API)
/// is {null} ∪ {non-null} by the API's documentation — declared grade."
/// That fact is a NULLABILITY fact, not a numeric window — the pointer
/// carries no SignedWindow/FloatWindow this ladder's own sink could
/// ever record for it, and no consuming unit ever asks THIS ladder for
/// one: a dereference of the pointer is NullDereference.cpp's own
/// construct, and that unit derives the identical {null} ∪ {non-null}
/// declared grade STRUCTURALLY, at each dereference site, off the raw
/// AST (its own header: "a local initialized from a call result ...
/// derives unknown-null-state," which is already the same declared-
/// grade answer this comment states, then judged against the site's
/// own dominating guards) — it needs no recorded fact from this file at
/// all, external-call or otherwise. A pointer return therefore has
/// nothing left for THIS rung to name "unmodeled": whatever the pointer
/// crosses into, its own consumer already owns the judgment.
///
/// A call whose declared return type is neither void, a binary float,
/// nor a pointer (a class type, an unsigned/bool/other integer
/// FactExport/CallResultWindow do not model) still falls through to
/// this rung's plain named decline — this reader answers true only for
/// the three shapes that own no window question outright.
bool bodilessReturnOwesNoWindow(clang::ASTContext &Context,
                                 const clang::FunctionDecl *Callee) {
  clang::QualType ReturnType = Callee->getReturnType();
  if (ReturnType->isVoidType())
    return true;
  if (ReturnType->isPointerType())
    return true;
  if (!isBinaryFloatType(ReturnType))
    return false;
  // A Validator-wrapped float return is a narrower declared set than
  // "the plain binary64 domain" — DeclaredJudgment.cpp's own ladder
  // reads that construct; this reader only claims the UNWRAPPED case.
  return !readDeclaredValidator(Context, ReturnType, Callee->getSourceRange());
}

/// True when Type is `std::function<Signature>` — the one callback
/// vocabulary register_slot's own fixture states
/// (`std::function<void(int32_t)>`), read through the SPECIALIZED
/// TEMPLATE's own name (the same isStdOptionalRecord/isInStdNamespace
/// pattern ForeignEdge.cpp's own libc++-safe reader already applies to
/// std::optional, since libc++ wraps every std name in an inline
/// namespace and a literal "std::function" string comparison would
/// never match `std::__1::function<...>`).
bool isStdFunctionRecord(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return false;
  const auto *Spec =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Spec)
    return false;
  clang::ClassTemplateDecl *Template = Spec->getSpecializedTemplate();
  return Template && Template->isInStdNamespace() &&
         simpleName(Template) == "function";
}

/// Forward-declared: walkExternalCallsIn (below) calls this once per
/// LambdaExpr argument it finds at a std::function-typed parameter
/// position, and this function calls back into walkExternalCallsIn
/// over the lambda's own body — see this function's own definition,
/// after walkExternalCallsIn, for the full doc comment (why the walk
/// is needed, and what it does and does not reach).
void walkCallbackArgument(
    clang::ASTContext &Context, llvm::StringRef ProjectRoot,
    llvm::StringRef EntryDirectory, KernelSeam *Seam,
    const clang::Expr *Argument,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// Collects every CallExpr alongside its own enclosing-if THEN-branch
/// condition chain — the same ActiveConditions tracking
/// GuardedIndex.cpp's IndexCollector / GuardedDivide.cpp's
/// DivisionCollector use (TraverseIfStmt pushes the condition around
/// the THEN-branch traversal only, since the ELSE-branch runs with the
/// condition FALSE), so a call sitting inside `if (x >= 0 && x <= 100)
/// { f(x); }` carries that guard forward to argumentCrossingFits
/// instead of reading x's own full unguarded declared-type window.
/// Shared between the top-level walk (walkExternalCallsIn, over
/// Function's own body) and the lambda-argument re-entry
/// (walkCallbackArgument, over a std::function callback's own body) —
/// the SAME recognition applies inside a lambda body as at top level,
/// since a call is this unit's own construct regardless of which
/// CompoundStmt it is lexically written in.
struct CallCollector : public clang::RecursiveASTVisitor<CallCollector> {
  struct Found {
    const clang::CallExpr *Call;
    std::vector<const clang::Expr *> EnclosingConditions;
  };
  std::vector<Found> Calls;
  std::vector<const clang::Expr *> ActiveConditions;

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

  bool VisitCallExpr(clang::CallExpr *Call) {
    Calls.push_back({Call, ActiveConditions});
    return true;
  }
};

/// The ext.1–ext.3 ladder over every CallExpr CallCollector finds
/// inside Body, judged against ProjectRoot/EntryDirectory/Seam — the
/// walk checkExternalCalls itself ran directly before this function
/// existed, factored out so walkCallbackArgument (below) can re-run
/// the IDENTICAL ladder over a lambda callback's own body, which
/// Body's own top-level CallCollector traversal never reaches (see
/// walkCallbackArgument's own doc comment on why).
void walkExternalCallsIn(
    clang::ASTContext &Context, const clang::CompoundStmt &Body,
    llvm::StringRef ProjectRoot, llvm::StringRef EntryDirectory,
    KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  CallCollector Collector;
  Collector.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));

  for (const CallCollector::Found &Found : Collector.Calls) {
    const clang::CallExpr *Call = Found.Call;
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!isExternalFunctionCall(Callee, ProjectRoot))
      continue;

    std::string QualifiedName = Callee->getQualifiedNameAsString();
    // The corpus's own DECLARED OPAQUE sources (support/cpp/refined.h):
    // "an int/string the checker cannot read" — the declared return
    // type IS the value's whole image, so the call is determined to be
    // exactly that sort, and there is no blocked judgment here to name.
    // The value's consumers judge against the type's own window, the
    // same opaque tier the TS adapter keeps for its unreadNumber.
    if (simpleName(Callee) == "unread_number" ||
        simpleName(Callee) == "unread_string")
      continue;
    // A call whose declared return owes NO window question at all — a
    // void return (no consumer position exists to ask a window of, so
    // there is nothing this call's own missing manifest would leave
    // undetermined), or an unconstrained double/float return (the
    // type's own binary64 domain IS the whole image, the same
    // declared-grade reading a fixed-width integer gets below, but with
    // no FINITE window to actually RECORD — see
    // bodilessReturnOwesNoWindow's own doc). This call is not
    // "unmodeled"; it is a fully-known bodiless declared construct that
    // simply has no bounded fact for a missing manifest to withhold.
    if (bodilessReturnOwesNoWindow(Context, Callee))
      continue;
    // A bodiless callee whose declared return type still yields a
    // usable window (CallResultWindow.h's own bodilessDeclaredReturnWindow
    // — a fixed-width signed integer carrying no rfl::Validator wrapper)
    // is modeled at DECLARED grade: the type's full representable range
    // is the call's own result window, judged by whichever construction
    // site consumes it (DeclaredJudgment.cpp's own Transferred ladder
    // reads the identical construct). This rung's own "no model at all"
    // sentence is never owed for a call this checker CAN still seed a
    // window for — only a return type this reader has no window for at
    // all (void, a class type, a pointer, ...) keeps the plain named
    // decline below.
    if (bodilessDeclaredReturnWindow(Context, Call))
      continue;
    // A bodiless callee whose declared return carries its OWN
    // rfl::Validator (`Age crossed_from_fact_bounded(int32_t);`) states
    // a NARROWER set than the plain type range — the strongest declared
    // fact a bodiless callee can carry. bodilessDeclaredReturnWindow
    // deliberately declines it so DeclaredJudgment's Validator judges
    // own the reading; that decline must not then fall through to
    // "unmodeled", which says no model exists for a call whose contract
    // is fully spelled at its declaration. declaredValidatorReturnWindow
    // is the reader that answers it.
    if (declaredValidatorReturnWindow(Context, Call))
      continue;

    // A LambdaExpr argument at a std::function-typed parameter position
    // is a callback registration (register_slot's own shape) — the
    // lambda's own body is walked with THIS SAME ladder before this
    // call's own manifest/producer rungs run, so an external call
    // NESTED inside the callback is named the same way a top-level one
    // is, regardless of whether THIS call (register_slot itself) ever
    // resolves a manifest.
    unsigned ParamCount =
        std::min<unsigned>(Call->getNumArgs(), Callee->getNumParams());
    for (unsigned I = 0; I < ParamCount; ++I) {
      if (!isStdFunctionRecord(Callee->getParamDecl(I)
                                    ->getType()
                                    .getCanonicalType()
                                    ->getAsCXXRecordDecl()))
        continue;
      walkCallbackArgument(Context, ProjectRoot, EntryDirectory, Seam,
                           Call->getArg(I), Report);
    }

    std::string Library = libraryNameOf(Callee);
    std::optional<ParsedManifest> Manifest =
        readManifest(EntryDirectory, Library);
    if (!Manifest) {
      Report(Call->getBeginLoc(),
             "undetermined: unmodeled-external-call: " + QualifiedName);
      continue;
    }

    auto RowIt = Manifest->Functions.find(simpleName(Callee));
    if (RowIt == Manifest->Functions.end()) {
      // a manifest FILE exists for this library but states no row for
      // THIS function — the same plain named decline rung 1 states,
      // since this specific call still has no declared entry contract
      Report(Call->getBeginLoc(),
             "undetermined: unmodeled-external-call: " + QualifiedName);
      continue;
    }
    const ManifestFunctionRow &Row = RowIt->second;

    // ext.2: judge every positional argument this reader can pair
    // with a manifest Case against that Case's own wire set (narrowed
    // by the call's own enclosing if-guards, Found.EnclosingConditions)
    // — an argument past the manifest's own entry count, or a Case
    // this rung's numeric-only judge cannot ask about, is left
    // unjudged rather than refused (argumentCrossingFits' own
    // nullopt). THE LADDER: a proved-escaping argument fires and STOPS
    // this call right there — rung 3's own producer lookup is never
    // reached for a call whose own entry crossing is already refused,
    // the same "an escaping argument is the story; a downstream
    // missing-producer sentence would only restate a lesser problem"
    // shape binding_manifest.rs's own judge_manifest_call keeps
    // (there, the return decline is stated ALONGSIDE any entry fires
    // since Python's return binds nothing yet at all; here, rung 3 DOES
    // bind something once reached, so a call that never legally
    // crosses its OWN entry has nothing left to ask the producer
    // about).
    unsigned Count = std::min<unsigned>(Call->getNumArgs(), Row.Entries.size());
    bool AnyArgumentEscapes = false;
    for (unsigned I = 0; I < Count; ++I) {
      std::optional<bool> Fits = argumentCrossingFits(
          Context, Body, Call->getArg(I), Row.Entries[I], Seam,
          Found.EnclosingConditions);
      if (Fits && !*Fits) {
        AnyArgumentEscapes = true;
        Report(Call->getArg(I)->getBeginLoc(),
               "undetermined: manifest-entry-crossing-refused: " +
                   QualifiedName + " argument " + std::to_string(I) +
                   " escapes its declared " + Row.Entries[I].Sort +
                   " entry contract");
      }
    }
    if (AnyArgumentEscapes)
      continue;

    // ext.3: a producer fact for Row.Producer seeds the return — this
    // rung only READS it (readProducerReturnCase); wiring the found
    // Case into RefinedWindows.h's sink for THIS call site is the
    // wiring unit's own work (RefinedCheck.cpp, out of this lane).
    // No producer fact at all is the ladder's own third-rung named
    // decline: the manifest states the contract, but nothing exports
    // the value. Reached only when every judged argument fit (or was
    // left unjudged) above — the ladder's own next rung.
    if (!readProducerReturnCase(EntryDirectory, Row.Producer)) {
      Report(Call->getBeginLoc(),
             "undetermined: manifest-entry-names-no-producer: " +
                 QualifiedName + " (producer: " + Row.Producer + ")");
    }
  }
}

/// Walks a LambdaExpr argument passed to a `std::function<Signature>`
/// parameter, re-entering walkExternalCallsIn over the lambda's own
/// body — a callback registered with a framework is called BACK with
/// the framework's declared argument sets (this file's own header doc,
/// ext.1's "a function cannot cross a process edge" note), so an
/// external call sitting INSIDE the lambda's own body (a nested
/// register_slot, a nested foreign_lookup, ...) is this unit's own
/// construct exactly the way one sitting in the enclosing function's
/// own top-level body is, and must be recognized the same way.
///
/// MEASURED ROOT CAUSE this function exists to route around: clang's
/// own RecursiveASTVisitor::TraverseLambdaExpr (RecursiveASTVisitor.h,
/// "Walk only the visible parts of lambda expressions") does NOT
/// descend into a lambda's own body at all unless the visitor overrides
/// shouldVisitImplicitCode() to return true — the default walk visits
/// only the capture list and the explicitly-written parameter TypeLocs,
/// then stops (DEF_TRAVERSE_STMT(LambdaExpr, ...) in
/// clang/AST/RecursiveASTVisitor.h). EVERY RecursiveASTVisitor in this
/// checker (this file's own CallCollector included, and
/// DeclaredJudgment.cpp's ConstructionCollector, which runs its own
/// TU-wide TraverseDecl(TU) walk once per TU) inherits this same blind
/// spot: a construction site written INSIDE a lambda body — the
/// fixture's own `Person p{.age = code};` — is never visited by ANY
/// unit's ordinary traversal, regardless of how that lambda is reached
/// (passed to a std::function parameter, stored in a variable,
/// immediately invoked). Explicitly calling TraverseStmt on the
/// lambda's own body (rather than TraverseDecl/TraverseLambdaExpr,
/// which would re-trigger the same skip) is what actually reaches it —
/// exactly what this function does, over the lambda's own CompoundStmt
/// body, via walkExternalCallsIn.
///
/// THIS FUNCTION's OWN SCOPE: recognizes the callback-registration
/// shape and re-runs THIS FILE's own ext.1–ext.3 ladder over the
/// lambda's body, so a nested external call is named the same way a
/// top-level one is. JUDGING a non-call construction site inside the
/// lambda body (Person{.age = code} against Age's declared window) is
/// DeclaredJudgment.cpp's own construct, entirely out of this file's
/// scope — that unit's ConstructionCollector needs the IDENTICAL
/// explicit-TraverseStmt-into-the-lambda-body fix applied to ITS OWN
/// walk before the fixture's own `declared-refinement-containment-
/// refuted` sentence can fire inside a callback; this function cannot
/// reach into that unit's own collector from here, and the gap is
/// reported as a hook point rather than attempted.
void walkCallbackArgument(
    clang::ASTContext &Context, llvm::StringRef ProjectRoot,
    llvm::StringRef EntryDirectory, KernelSeam *Seam,
    const clang::Expr *Argument,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  const auto *Lambda =
      clang::dyn_cast<clang::LambdaExpr>(Argument->IgnoreParenImpCasts());
  if (!Lambda)
    return;
  const clang::CXXMethodDecl *CallOperator = Lambda->getCallOperator();
  if (!CallOperator || !CallOperator->hasBody())
    return;
  const auto *CallbackBody =
      clang::dyn_cast<clang::CompoundStmt>(CallOperator->getBody());
  if (!CallbackBody)
    return;
  walkExternalCallsIn(Context, *CallbackBody, ProjectRoot, EntryDirectory,
                     Seam, Report);
}

} // namespace

void checkExternalCalls(
    const clang::FunctionDecl *Function, llvm::StringRef ProjectRoot,
    llvm::StringRef EntryDirectory, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;
  clang::ASTContext &Context = Function->getASTContext();
  walkExternalCallsIn(Context, *Body, ProjectRoot, EntryDirectory, Seam,
                      Report);
}

} // namespace clang::tidy::refined
