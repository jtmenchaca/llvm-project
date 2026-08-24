//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "ForeignEdge.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include <cstdint>
#include <cstring>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/* ── cross.6: the fact envelope, read strictly ──────────────────────── */

/// The one envelope this consumer admits — the RULED cases schema
/// (docs/one-checker/fact-schema.md), the SAME (kind, no-version) gate
/// checkCompiledBinaryEnvelope/check_compiled_binary_envelope already
/// apply, restated here as a strict llvm::json read rather than a
/// std::any-style map walk. "language" is read but not restricted to
/// one value: this consumer is language-agnostic at the file-naming
/// layer (a popen'd target may be Python, TypeScript, or a compiled
/// C++ binary — the schema's own `language` field is what selects the
/// runtime-band pins a caller checks, and this unit does not check a
/// runtime band at all, since it has no per-language pins of its own to
/// compare against — see this file's own header comment on trust
/// grade).
const char *const ArtifactKind = "fact-artifact";

/// One admitted case: the RULED schema's own Case union, decoded down
/// to the two shapes this unit's cross.3/cross.4/cross.5 lowering
/// reads — a number window (Lo/Hi as double, wide enough to carry
/// either an integer or a floating return without a second decoder)
/// or the null sort (the absence arm). "string"/"boolean"/"object"
/// cases are recognized-and-declined by name: this unit's own return
/// lowering (checkForeignEdges' own return-cases walk, below) is
/// scoped to popen/fscanf's own numeric read, the same %lf/%d scan
/// cross.1 recognizes — a string/boolean/object return has no
/// scan-site shape this unit reads at all.
struct ForeignCase {
  enum class Sort { Number, String, Boolean, Null, Object, Unknown } CaseSort;
  double Lo = 0.0;
  double Hi = 0.0;
};

/// One entry position's own cases list — cross.2's own admitted-set
/// input. Only the scalar-number shape is read (element/sequence
/// positions are not a shape popen's own scalar argv/stdin write can
/// carry today, mirroring the Go consumer's own IsSequence split, minus
/// the sequence arm this unit does not yet build).
struct ForeignEntry {
  std::string Name;
  std::vector<ForeignCase> Cases;
};

/// One target function's whole exported fact, at the granularity this
/// unit reads it: the entry rows (cross.2) and the return cases
/// (cross.3/cross.4/cross.5). Provenance/stdoutPure are read by other
/// consumers (foreign_edge.go, foreign_edge.rs) but carry no premise
/// this unit discharges — popen/fscanf's own transport model has no
/// per-language stdout-purity flag to check beyond "the fscanf/fgets
/// call reads the SAME FILE* popen returned," which cross.1's own
/// recognition already requires structurally.
struct ForeignFunctionFact {
  std::string Name;
  std::vector<ForeignEntry> Entry;
  std::vector<ForeignCase> ReturnCases;
};

/// Reads one `{"sort": ..., "set": {...}}` Case into a ForeignCase.
/// "number"/"string" carry the kernel's own forms grammar under "set";
/// this unit reads only the WINDOW shape (an atLeast/atMost pair, the
/// one shape FactExport.cpp itself ever WRITES for a number case,
/// cross.6's own producer-consumer symmetry) — any other forms shape
/// (a oneOf, a difference, a union of several windows) is read as
/// Sort::Unknown, naming the construct this unit's own window-only
/// lowering does not attempt, rather than guessing at a narrower
/// window than the fact actually states.
ForeignCase readCase(const llvm::json::Object &CaseObj) {
  ForeignCase Result;
  llvm::StringRef Sort = CaseObj.getString("sort").value_or("");
  if (Sort == "boolean") {
    Result.CaseSort = ForeignCase::Sort::Boolean;
    return Result;
  }
  if (Sort == "null") {
    Result.CaseSort = ForeignCase::Sort::Null;
    return Result;
  }
  if (Sort == "object") {
    Result.CaseSort = ForeignCase::Sort::Object;
    return Result;
  }
  if (Sort != "number" && Sort != "string") {
    Result.CaseSort = ForeignCase::Sort::Unknown;
    return Result;
  }
  const llvm::json::Object *SetObj = CaseObj.getObject("set");
  const llvm::json::Array *Forms = SetObj ? SetObj->getArray("forms") : nullptr;
  if (!Forms || Forms->size() != 2) {
    Result.CaseSort = ForeignCase::Sort::Unknown;
    return Result;
  }
  std::optional<double> Lo, Hi;
  for (const llvm::json::Value &FormVal : *Forms) {
    const llvm::json::Object *Form = FormVal.getAsObject();
    if (!Form)
      continue;
    llvm::StringRef Kind = Form->getString("form").value_or("");
    const llvm::json::Object *A = Form->getObject("a");
    if (!A)
      continue;
    // {"num": N, "exp": E} — N * 2^E, the same dyadic pair
    // FactExport.cpp's own dyadicOfDouble writes (integer number cases
    // always carry exp 0; a float number case may carry a nonzero exp).
    std::optional<int64_t> Num = A->getInteger("num");
    std::optional<int64_t> Exp = A->getInteger("exp");
    if (!Num || !Exp)
      continue;
    double Value = static_cast<double>(*Num);
    if (*Exp > 0)
      Value *= static_cast<double>(int64_t(1) << *Exp);
    else if (*Exp < 0)
      Value /= static_cast<double>(int64_t(1) << (-*Exp));
    if (Kind == "atLeast")
      Lo = Value;
    else if (Kind == "atMost")
      Hi = Value;
  }
  if (!Lo || !Hi) {
    Result.CaseSort = ForeignCase::Sort::Unknown;
    return Result;
  }
  Result.CaseSort = Sort == "number" ? ForeignCase::Sort::Number : ForeignCase::Sort::String;
  Result.Lo = *Lo;
  Result.Hi = *Hi;
  return Result;
}

/// Reads a `"cases"` array off Obj, or an empty vector when absent/
/// malformed — the caller (readForeignFact, below) tests emptiness
/// itself and names it, so this stays a plain reader rather than
/// duplicating the decline sentence here.
std::vector<ForeignCase> readCases(const llvm::json::Object &Obj) {
  std::vector<ForeignCase> Result;
  const llvm::json::Array *Cases = Obj.getArray("cases");
  if (!Cases)
    return Result;
  for (const llvm::json::Value &CaseVal : *Cases) {
    if (const llvm::json::Object *CaseObj = CaseVal.getAsObject())
      Result.push_back(readCase(*CaseObj));
  }
  return Result;
}

/// Reads the whole fact file at FactPath (the ABSOLUTE path this
/// function actually opens), strict-parsed exactly as
/// checkCompiledBinaryEnvelope/check_compiled_binary_envelope already
/// gate: a "refined.kind" of "fact-artifact", NO "version" field
/// anywhere on that envelope, a "surface.calls" naming the one function
/// this fact is about, and that function's own "entry"/"return" rows.
/// Answers (fact, "") on a full, strict read, or (nullopt, reason)
/// naming the first field that failed — Reason's own two prefixes
/// ("foreign-edge-fact-missing" vs. "foreign-edge-fact-unreadable")
/// are how the caller tells "no file at all" apart from "a file that
/// failed the strict parse," mirroring the disk-existence check
/// ReadCompiledBinaryArtifact/read_compiled_binary_fact's own three-
/// rung ladder already applies.
///
/// DisplayPath is what every Reason SENTENCE states instead of
/// FactPath — the path RELATIVE TO THE CHECKED FILE's own directory
/// ("targets/level_ok.py.facts.json"), never the absolute path
/// FactPath itself carries. An absolute path is machine-specific (it
/// embeds this checkout's own filesystem location), so a fixture's own
/// `refined-cpp: expect-undetermined` marker could never state it
/// stably — the SAME reasoning ForeignFactPath's own doc states for why
/// TargetPath is resolved once, up front, at recognition time, applies
/// again here at the sentence layer: FactPath is what the OS needs,
/// DisplayPath is what a human (and a fixture marker) reads.
std::optional<ForeignFunctionFact> readForeignFact(llvm::StringRef FactPath,
                                                     llvm::StringRef DisplayPath,
                                                     std::string &Reason) {
  auto BufferOrErr = llvm::MemoryBuffer::getFile(FactPath);
  if (!BufferOrErr) {
    Reason = "foreign-edge-fact-missing: " + DisplayPath.str();
    return std::nullopt;
  }
  llvm::Expected<llvm::json::Value> Parsed =
      llvm::json::parse((*BufferOrErr)->getBuffer());
  if (!Parsed) {
    llvm::consumeError(Parsed.takeError());
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() + " is not readable JSON";
    return std::nullopt;
  }
  const llvm::json::Object *Root = Parsed->getAsObject();
  if (!Root) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() + " is not a JSON object";
    return std::nullopt;
  }
  const llvm::json::Object *Envelope = Root->getObject("refined");
  if (!Envelope) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() +
              R"( carries no "refined" envelope)";
    return std::nullopt;
  }
  if (Envelope->find("version") != Envelope->end()) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() +
              R"( states a "version" field, and the current schema states none — superseded shape)";
    return std::nullopt;
  }
  if (Envelope->getString("kind").value_or("") != ArtifactKind) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() +
              R"( states an unrecognized "refined.kind")";
    return std::nullopt;
  }
  const llvm::json::Object *Surface = Root->getObject("surface");
  if (!Surface) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() + " states no surface";
    return std::nullopt;
  }
  llvm::StringRef Calls = Surface->getString("calls").value_or("");
  if (Calls.empty()) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() + " states no surface.calls";
    return std::nullopt;
  }
  const llvm::json::Object *Functions = Root->getObject("functions");
  const llvm::json::Object *Row = Functions ? Functions->getObject(Calls) : nullptr;
  if (!Row) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() +
              " names " + Calls.str() + " as surface.calls but states no fact for it";
    return std::nullopt;
  }
  ForeignFunctionFact Fact;
  Fact.Name = Calls.str();
  const llvm::json::Array *EntryArr = Row->getArray("entry");
  if (EntryArr) {
    for (const llvm::json::Value &EntryVal : *EntryArr) {
      const llvm::json::Object *EntryObj = EntryVal.getAsObject();
      if (!EntryObj)
        continue;
      ForeignEntry Entry;
      Entry.Name = EntryObj->getString("name").value_or("").str();
      Entry.Cases = readCases(*EntryObj);
      Fact.Entry.push_back(std::move(Entry));
    }
  }
  const llvm::json::Object *ReturnObj = Row->getObject("return");
  if (!ReturnObj) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() +
              " states no return for " + Calls.str();
    return std::nullopt;
  }
  Fact.ReturnCases = readCases(*ReturnObj);
  if (Fact.ReturnCases.empty()) {
    Reason = "foreign-edge-fact-unreadable: " + DisplayPath.str() +
              " states an empty return cases list for " + Calls.str();
    return std::nullopt;
  }
  return Fact;
}

/* ── cross.1: recognizing the popen()-crossing call ─────────────────── */

/// One recognized popen()-crossing site: the popen call itself, the
/// literal target path read out of its command-line argument (both the
/// absolute form the fact file is actually opened at and the display
/// form — relative to the checked file's own directory — every
/// Report() sentence states instead), the scanned variable
/// fscanf/std::fscanf writes its result into (whose AddrOf argument is
/// the SAME variable this unit records a window for), and — when
/// present — one written outbound value (an argv-style literal the
/// command line itself carries beyond the interpreter/script words,
/// cross.2's own outbound leg).
struct ForeignPopenSite {
  const clang::CallExpr *PopenCall = nullptr;
  const clang::CallExpr *ScanCall = nullptr;
  const clang::VarDecl *ScannedVar = nullptr;
  std::string TargetPath;
  std::string DisplayTargetPath;
  clang::SourceLocation Loc;
};

/// The text a string-literal argument spells, or "" when Arg is not a
/// (possibly parenthesized/cast) StringLiteral — popen's own first
/// argument in every fixture row this unit reads is a plain literal,
/// mirroring foreignEdgeOf's own written-literal-only reading (no
/// computed command line is recognized, the same discipline
/// argvLiteralTextOf already states for the Go consumer).
std::string stringLiteralText(const clang::Expr *Arg) {
  if (!Arg)
    return "";
  const auto *Literal =
      clang::dyn_cast<clang::StringLiteral>(Arg->IgnoreParenImpCasts());
  if (!Literal)
    return "";
  return Literal->getString().str();
}

/// The target path a popen() command-line string names: the LAST
/// whitespace-separated word — "python3 ./targets/level_ok.py" names
/// "./targets/level_ok.py", and a bare compiled-binary command
/// ("./targets/cpp_level") names itself, mirroring the Go consumer's
/// own two-shape split (an interpreter word plus a script, or a bare
/// binary path) without needing a separate recognizer for each: the
/// LAST word is the thing that is actually EXECUTED (the interpreter,
/// when present, is the word before it) in every recognized row this
/// corpus states.
std::string targetPathOf(llvm::StringRef Command) {
  llvm::StringRef Trimmed = Command.trim();
  size_t LastSpace = Trimmed.rfind(' ');
  return (LastSpace == llvm::StringRef::npos ? Trimmed : Trimmed.substr(LastSpace + 1)).str();
}

/// The two spellings a resolved target path carries — the ABSOLUTE
/// form (what the OS actually opens) and the DISPLAY form (relative to
/// the checked file's own directory, what a Report() sentence or a
/// fixture's own `refined-cpp:` marker states) — kept as two separate
/// strings rather than one, since an absolute path is machine-specific
/// (it embeds this checkout's own filesystem location) and could never
/// be the stable spelling a marker states literally, the same
/// distinction ForeignFactPath's own doc comment states between the
/// resolved path it is HANDED and the string a caller displays.
struct ResolvedTargetPath {
  std::string Absolute;
  std::string Display;
};

/// Resolves TargetPath against the CHECKED FILE's own directory when it
/// is relative — a popen() argv literal is written relative to the
/// source file that names it, exactly the way `#include "..."` or a
/// relative writeFileSync path is; the process's own CWD at check time
/// is deployment, not the source's own location, so resolving against
/// it would make the checker's answer depend on where it happened to
/// be invoked from. Mirrors the Go consumer's own
/// resolveForeignScriptPath/resolveCompiledBinaryPath exactly
/// (foreign_edge.go: `filepath.Join(filepath.Dir(sourceFile.FileName()),
/// script)` for a relative script/binary path), restated here through
/// SourceManager's own main-file entry (getFilename off the popen
/// call's own location — always the file this TU's own PopenCollector
/// is walking, since a popen() found by this visitor is always written
/// directly in source, never through a macro expansion into another
/// file) and llvm::sys::path::parent_path/append rather than Go's
/// filepath.Dir/Join.
///
/// .Absolute is what MemoryBuffer::getFile actually opens (readForeignFact's
/// own FactPath parameter) — an already-absolute TargetPath is carried
/// through unchanged there (the same is_absolute short-circuit the Go
/// reader takes). .Display is TargetPath's OWN TEXT (the raw argv
/// literal a caller wrote, e.g. "./targets/level_ok.py") with
/// ".facts.json" NOT yet appended — the display form a fixture marker
/// states is always relative-to-the-checked-file by construction, since
/// that is exactly what the argv literal itself already spells; for an
/// already-absolute TargetPath, .Display is that same absolute string
/// (there is no shorter relative spelling to fall back to, mirroring
/// .Absolute's own no-op branch).
///
/// BOTH forms are passed through llvm::sys::path::remove_dots
/// (remove_dot_dot=false — only a leading "./" is ever produced here,
/// since TargetPath's own argv literal starts with one in every
/// recognized row; ".." is left alone, matching remove_dots' own
/// documented default and this reader's own no-invention discipline: it
/// resolves what the source SAYS, never guesses at an ancestor
/// traversal it did not write). Un-normalized, the ABSOLUTE join
/// produces a stray "/./" segment (`<dir>/syntax-coverage-cpp` +
/// "./targets/x.py" = `<dir>/syntax-coverage-cpp/./targets/x.py`) that
/// is still a VALID path (the OS reads it identically) but not the
/// stable spelling either form should state; remove_dots collapses both
/// to their one canonical form.
ResolvedTargetPath resolveTargetPath(clang::ASTContext &Context,
                                      clang::SourceLocation CallLoc,
                                      llvm::StringRef TargetPath) {
  llvm::SmallString<256> Display(TargetPath);
  llvm::sys::path::remove_dots(Display, /*remove_dot_dot=*/false);

  llvm::SmallString<256> Absolute;
  if (llvm::sys::path::is_absolute(TargetPath)) {
    Absolute = TargetPath;
  } else {
    llvm::StringRef SourceFile =
        Context.getSourceManager().getFilename(CallLoc);
    if (SourceFile.empty())
      return {TargetPath.str(), std::string(Display.str())};
    Absolute = llvm::sys::path::parent_path(SourceFile);
    llvm::sys::path::append(Absolute, TargetPath);
  }
  llvm::sys::path::remove_dots(Absolute, /*remove_dot_dot=*/false);
  return {std::string(Absolute.str()), std::string(Display.str())};
}

/// True when Callee names Name — a bare, unqualified call (popen,
/// pclose, fscanf are all free functions, never member calls), the same
/// by-name-only discipline writeFileSyncOf/foreignEdgeOf's own dispatch
/// applies: a same-named local shadow reads identically here, since
/// nothing in this recognizer's own scope needs the exclusivity a
/// resolvesTo-style check would buy. Reads the name through
/// DeclNames.h's simpleName rather than FunctionDecl::getName()
/// directly — getName() asserts on a non-simple-identifier name
/// (operator=, operator bool, a constructor/destructor, a literal
/// operator), and a CallExpr's own getDirectCallee() can resolve to
/// exactly such a decl (measured: an `operator=` call is a CallExpr
/// like any other) even though popen/pclose/fscanf themselves never
/// are — simpleName is the shared, crash-proof reader every other unit
/// in this directory already funnels a callee-name comparison through.
bool calleeNamed(const clang::CallExpr *Call, llvm::StringRef Name) {
  if (!Call)
    return false;
  return simpleName(Call->getDirectCallee()) == Name;
}

/// True when E (stripped of casts/parens) is `&Var` — the AddrOf shape
/// fscanf's own output-parameter argument takes.
const clang::VarDecl *addrOfVar(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *UO = clang::dyn_cast<clang::UnaryOperator>(E);
  if (!UO || UO->getOpcode() != clang::UO_AddrOf)
    return nullptr;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      UO->getSubExpr()->IgnoreParenImpCasts());
  return Ref ? clang::dyn_cast<clang::VarDecl>(Ref->getDecl()) : nullptr;
}

/// True when Call's callee argument (the FILE* position — argument 0
/// for fscanf(FILE*, fmt, ...)) reads the SAME DeclRefExpr Proc names —
/// the "reading THIS call's own popen stream" premise cross.1's own
/// recognition requires structurally, mirroring the carrier premise
/// fileCrossingOf applies to its own preceding-statement write (never
/// merely "some fscanf somewhere in this function").
bool readsSameStream(const clang::CallExpr *Call, const clang::VarDecl *Proc) {
  if (Call->getNumArgs() == 0)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getArg(0)->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == Proc;
}

/// Reads S as an fscanf(...) call — either a bare expression statement
/// (`std::fscanf(proc, "%lf", &level);`) or the LHS/RHS of a top-level
/// `==`/`!=` comparison forming an `if` condition
/// (`if (std::fscanf(proc, "%lf", &level) != 1) { ... }`, the shape
/// consume_from_python.cpp's own rows actually use, checking fscanf's
/// own return-count contract). Answers nullptr for any other shape.
const clang::CallExpr *fscanfCallIn(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(E))
    return calleeNamed(Call, "fscanf") ? Call : nullptr;
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(E);
  if (!Bin || (Bin->getOpcode() != clang::BO_EQ && Bin->getOpcode() != clang::BO_NE))
    return nullptr;
  if (const clang::CallExpr *Call = fscanfCallIn(Bin->getLHS()))
    return Call;
  return fscanfCallIn(Bin->getRHS());
}

/* ── cross.5: the std::optional<T> binding, read libc++-safely ──────── */

/// True when Record is a `std::optional<T>` specialization — read
/// through the SPECIALIZED TEMPLATE's own name (ClassTemplateSpecial-
/// izationDecl::getSpecializedTemplate(), a ClassTemplateDecl, whose
/// simpleName is "optional") plus isInStdNamespace() (DeclBase.h),
/// rather than getQualifiedNameAsString() == "std::optional" — libc++
/// wraps every std name in an inline namespace
/// (std::__1::optional<double>, measured on this checker's own
/// toolchain), and getQualifiedNameAsString() spells that inline
/// namespace segment literally, so the plain string comparison never
/// matches. isInStdNamespace() is the same "walk out through inline
/// namespaces to find the spelled std" reader IsoDatetimeOutput.cpp's
/// namesStdFormat already uses for an analogous libc++ hazard on a
/// free-function name; DeclNames.h's simpleName is the same
/// crash-proof name reader calleeNamed already funnels through,
/// applied here to the CLASS TEMPLATE's own NamedDecl rather than a
/// FunctionDecl.
bool isStdOptionalRecord(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return false;
  const auto *Spec =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Spec)
    return false;
  clang::ClassTemplateDecl *Template = Spec->getSpecializedTemplate();
  return Template && Template->isInStdNamespace() &&
         simpleName(Template) == "optional";
}

/// Peels E down to the DeclRefExpr it ultimately reads, through every
/// wrapper a COPY-INITIALIZED std::optional<T> local's own initializer
/// carries beyond plain casts/parens. `std::optional<double> result =
/// level;` is NOT a bare DeclRefExpr at the top: it is copy-
/// initialization through optional's own converting constructor
/// (`template<class U> constexpr optional(U&&)`), so the actual AST is
/// an ExprWithCleanups (when the constructor's own exception-safety
/// path needs one; not always present) wrapping a
/// MaterializeTemporaryExpr (binding the constructed optional's own
/// temporary) wrapping a CXXConstructExpr (the converting constructor
/// call itself, ONE argument) wrapping an ImplicitCastExpr (the actual
/// double-to-double no-op, or a derived-to-base-style conversion)
/// wrapping the DeclRefExpr to `level`. IgnoreParenImpCasts alone peels
/// only the LAST layer (a cast is not a constructor call, so
/// IgnoreParenImpCasts does not touch a CXXConstructExpr at all) — this
/// function additionally peels ExprWithCleanups/MaterializeTemporaryExpr
/// unconditionally and a CXXConstructExpr ONLY when it takes exactly
/// ONE argument (a converting constructor, never a multi-argument
/// constructor this reader has no business reading through — a
/// multi-arg construction is not "reads Var directly" by any reading),
/// recursing until no such wrapper remains.
const clang::Expr *peelToUnderlyingRead(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E))
    return peelToUnderlyingRead(Cleanups->getSubExpr());
  if (const auto *Materialize =
          clang::dyn_cast<clang::MaterializeTemporaryExpr>(E))
    return peelToUnderlyingRead(Materialize->getSubExpr());
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E)) {
    if (Construct->getNumArgs() == 1)
      return peelToUnderlyingRead(Construct->getArg(0));
    return E;
  }
  return E;
}

/// True when E, peeled through every cast/parens/converting-constructor
/// wrapper (peelToUnderlyingRead), is a DeclRefExpr naming Var — the
/// direct-read shape a `std::optional<double> result = level;`
/// initializer, or a bare `return level;`, takes over the scanned
/// scalar.
bool readsVar(const clang::Expr *E, const clang::VarDecl *Var) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(peelToUnderlyingRead(E));
  return Ref && Ref->getDecl() == Var;
}

/// Finds a `std::optional<T>` LOCAL whose own initializer reads
/// ScannedVar directly, declared ANYWHERE in Body's top-level statement
/// list at or after the statement containing ScanCall — the fixture's
/// own shape (`std::optional<double> result = level;`, three
/// statements after the fscanf): fscanf's own third argument is always
/// the AddrOf a PLAIN scalar (its own [cstdio.syn] contract takes a
/// `double*`, never a `std::optional<double>*`), so the optional
/// binding that actually represents the target's None/Some duality is
/// never the variable fscanf itself writes — it is assigned FROM that
/// scalar afterward, in the same straight-line body. Declines
/// (nullptr) when no such local exists anywhere after the scan: the
/// scanned scalar itself is then the only binding cross.5 has to judge
/// (ScannedVar's own type, unchanged from before this reader was
/// added).
const clang::VarDecl *optionalBindingAfterScan(const clang::CompoundStmt *Body,
                                                const clang::CallExpr *ScanCall,
                                                const clang::VarDecl *ScannedVar) {
  bool PastScan = false;
  for (const clang::Stmt *S : Body->body()) {
    if (!PastScan) {
      if (S->getSourceRange().fullyContains(ScanCall->getSourceRange()) ||
          S == ScanCall)
        PastScan = true;
      continue;
    }
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls()) {
      const auto *VD = clang::dyn_cast<clang::VarDecl>(D);
      if (!VD || !VD->hasInit())
        continue;
      if (!isStdOptionalRecord(
              VD->getType().getCanonicalType()->getAsCXXRecordDecl()))
        continue;
      if (readsVar(VD->getInit(), ScannedVar))
        return VD;
    }
  }
  return nullptr;
}

/// One RecursiveASTVisitor collecting every recognized popen()-crossing
/// site: a `FILE *proc = popen(<literal>, "r");` declaration, followed
/// somewhere later in the SAME top-level statement list by
/// `std::fscanf(proc, "%lf", &var);` (or the unqualified `fscanf`
/// spelling) reading that same proc — the shape both
/// consume_from_python.cpp rows and the new v-cross.cpp fixture (below)
/// state. Declines (collects nothing) for a popen() whose command line
/// is not a literal, or whose result is not bound to a plain
/// `FILE *` local, or whose stream is never read by a %lf-format
/// fscanf naming an AddrOf output — those shapes are simply not this
/// construct, the same "not this call" silence foreignEdgeOf's own
/// switch default already keeps.
class PopenCollector : public clang::RecursiveASTVisitor<PopenCollector> {
public:
  explicit PopenCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitCompoundStmt(clang::CompoundStmt *Body) {
    // Walk the STATEMENT LIST directly (not a general AST descent) so
    // "somewhere later in the same list" reads structurally, the same
    // sequential-list reading hasDominatingZeroGuard/localVarWindowAtUse
    // both already apply to their own constructs.
    std::vector<const clang::VarDecl *> OpenProcs;
    std::vector<ResolvedTargetPath> OpenTargets;
    std::vector<clang::SourceLocation> OpenLocs;
    std::vector<const clang::CallExpr *> OpenCalls;

    for (const clang::Stmt *S : Body->body()) {
      if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S)) {
        for (const clang::Decl *D : DS->decls()) {
          const auto *VD = clang::dyn_cast<clang::VarDecl>(D);
          if (!VD || !VD->hasInit())
            continue;
          const auto *Call = clang::dyn_cast<clang::CallExpr>(
              VD->getInit()->IgnoreParenImpCasts());
          if (!calleeNamed(Call, "popen"))
            continue;
          if (Call->getNumArgs() < 1)
            continue;
          std::string Command = stringLiteralText(Call->getArg(0));
          if (Command.empty())
            continue;
          OpenProcs.push_back(VD);
          OpenTargets.push_back(resolveTargetPath(
              Context, Call->getBeginLoc(), targetPathOf(Command)));
          OpenLocs.push_back(Call->getBeginLoc());
          OpenCalls.push_back(Call);
        }
        continue;
      }
      // Either a bare expression statement `std::fscanf(proc, "%lf",
      // &level);`, or the actual fixture shape `if (std::fscanf(proc,
      // "%lf", &level) != 1) { ... }` — fscanfCallIn reads both.
      const clang::CallExpr *ScanCall = nullptr;
      if (const auto *E = clang::dyn_cast<clang::Expr>(S)) {
        ScanCall = fscanfCallIn(E);
      } else if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
        if (If->getCond())
          ScanCall = fscanfCallIn(If->getCond());
      }
      if (!ScanCall || ScanCall->getNumArgs() < 3)
        continue;
      for (size_t I = 0; I < OpenProcs.size(); ++I) {
        if (OpenProcs[I] == nullptr)
          continue;
        if (!readsSameStream(ScanCall, OpenProcs[I]))
          continue;
        const clang::VarDecl *ScannedVar =
            addrOfVar(ScanCall->getArg(2));
        if (!ScannedVar)
          continue;
        Sites.push_back({OpenCalls[I], ScanCall, ScannedVar,
                          OpenTargets[I].Absolute, OpenTargets[I].Display,
                          OpenLocs[I]});
        // one recognized read consumes this popen() site — the fixture
        // never reads the same stream twice
        OpenProcs[I] = nullptr;
      }
    }
    return true;
  }

  std::vector<ForeignPopenSite> Sites;

private:
  clang::ASTContext &Context;
};

/* ── cross.2/cross.4: kernel-subset fit checks ───────────────────────── */

/// Asks the kernel seam whether Inner sits inside Outer
/// (kernel_scalar_subset), answering true only on a confirmed
/// `"subset":true` — a refused or unanswered ask answers false, the
/// SAME "no proof, no fit" reading GuardedDivide.cpp's own disjointness
/// ask and SwitchEnumWindow.cpp's own subset ask already give a refused
/// question (never a silent widen). Caller checks Seam->IsLive() itself
/// and reports the "kernel seam did not answer" undetermined sentence
/// before ever reaching this — this function's own false-on-refusal
/// answer is for the ask itself failing mid-flight, not for a dead
/// seam.
bool kernelConfirmsSubset(KernelSeam &Seam, const std::string &InnerWire,
                           const std::string &OuterWire) {
  std::optional<std::string> Answer =
      Seam.Ask2("kernel_scalar_subset", InnerWire, OuterWire);
  return Answer && Answer->find(R"("subset":true)") != std::string::npos;
}

/// V's own exact dyadic pair {Num, Exp} with V == Num * 2^Exp — the
/// same bit-exact decomposition FactExport.cpp's own dyadicOfDouble
/// reads off a finite IEEE-754 binary64 value, restated here (this
/// unit has no dependency on FactExport.cpp's anonymous-namespace
/// copy) since cross.4's own ceiling comparison needs to wire an exact
/// double bound (0.0, 0.5, ...) rather than truncate it to an integer.
struct Dyadic {
  int64_t Num;
  int64_t Exp;
};

Dyadic dyadicOfDouble(double V) {
  if (V == 0.0)
    return Dyadic{0, 0};
  uint64_t Bits = 0;
  static_assert(sizeof(Bits) == sizeof(V), "double is not 8 bytes");
  std::memcpy(&Bits, &V, sizeof(Bits));
  bool Negative = (Bits >> 63) != 0;
  uint64_t Biased = (Bits >> 52) & 0x7ffULL;
  int64_t Num = static_cast<int64_t>(Bits & 0xfffffffffffffULL);
  int64_t Exp;
  if (Biased == 0) {
    Exp = -1074;
  } else {
    Num += static_cast<int64_t>(1) << 52;
    Exp = static_cast<int64_t>(Biased) - 1075;
  }
  while (Num % 2 == 0 && Num != 0) {
    Num /= 2;
    Exp += 1;
  }
  if (Negative)
    Num = -Num;
  return Dyadic{Num, Exp};
}

/// The wire literal for a floating window [Lo, Hi] — the SAME
/// atLeast/atMost pair windowWire spells for an integer window, over
/// the exact dyadic decomposition of each finite double bound rather
/// than an {num, exp:0} integer pair. Lo/Hi must both be finite (this
/// unit's own callers — the guard-ceiling reader below and the crossed
/// fact's own number case — never produce a NaN/infinite bound).
std::string floatWindowWire(double Lo, double Hi) {
  Dyadic L = dyadicOfDouble(Lo);
  Dyadic H = dyadicOfDouble(Hi);
  std::string Wire;
  Wire += R"({"forms":[)";
  Wire += R"({"form":"atLeast","a":{"num":)" + std::to_string(L.Num) +
          R"(,"exp":)" + std::to_string(L.Exp) + "}},";
  Wire += R"({"form":"atMost","a":{"num":)" + std::to_string(H.Num) +
          R"(,"exp":)" + std::to_string(H.Exp) + "}}]}";
  return Wire;
}

/* ── cross.4: the guard-ceiling reader ───────────────────────────────── */

/// True when Then unconditionally leaves the function — the same
/// early-return shape GuardedDivide.cpp's own thenAlwaysReturns reads,
/// restated here (this unit has no dependency on that file's anonymous
/// namespace) since cross.4's own guard-ceiling reader needs the
/// identical "the branch always exits" premise: a guard whose THEN
/// branch does NOT always return leaves the post-guard continuation
/// window ambiguous (the guard's condition being false is not the only
/// way to reach the statement after it), so this reader declines
/// rather than guess.
bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then))
    return Compound->size() >= 1 &&
           clang::isa<clang::ReturnStmt>(*std::prev(Compound->body_end()));
  return false;
}

/// One `Var < L` / `Var > H` (or the mirrored spelling) leaf of a
/// ceiling-testing condition — the float-sort restatement of
/// applyFloatComparisonBound, narrowed to exactly the two opcodes
/// `level < 0.0 || level > 0.5` uses: `<` on the low side names the
/// value ESCAPING at L (so the admissible floor is L itself, `>=`
/// admissible), `>` on the high side names the value escaping above H
/// (so the admissible ceiling is H itself, `<=` admissible) — read
/// directly off the ESCAPE test rather than the admission test, since
/// that is the polarity `if (escapes) { return; }` actually states.
bool applyEscapeBound(const clang::Expr *Leaf, const clang::VarDecl *Var,
                       FloatWindow &Ceiling) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Leaf->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Bin->getLHS()->IgnoreParenImpCasts());
  const auto *Lit = clang::dyn_cast<clang::FloatingLiteral>(
      Bin->getRHS()->IgnoreParenImpCasts());
  if (!Ref || Ref->getDecl() != Var || !Lit)
    return false;
  double Bound = Lit->getValueAsApproximateDouble();
  if (Bin->getOpcode() == clang::BO_LT) {
    Ceiling.Lo = Bound;
    return true;
  }
  if (Bin->getOpcode() == clang::BO_GT) {
    Ceiling.Hi = Bound;
    return true;
  }
  return false;
}

/// True when S could reassign Var — a plain `Var = ...;`, a compound
/// assignment (`Var += ...`), or an increment/decrement on Var, read
/// the same peel-to-DeclRefExpr shape WindowNarrowing.cpp's own
/// foldBranchAssignments applies. Used to stop guardCeilingAfterScan's
/// forward walk at the first statement that could invalidate "the
/// guard's fall-through describes the SCANNED value's own window" —
/// an intervening plain call (pclose(proc), which touches Proc, never
/// Var) is safe to walk past; a statement that could reassign Var is
/// not.
bool mayAssignVar(const clang::Stmt *S, const clang::VarDecl *Var) {
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
    if (!BO->isAssignmentOp())
      return false;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == Var;
  }
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(S)) {
    if (!UO->isIncrementDecrementOp())
      return false;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        UO->getSubExpr()->IgnoreParenImpCasts());
    return Ref && Ref->getDecl() == Var;
  }
  return false;
}

/// Finds an early-return ceiling guard on ScannedVar — `if (level <
/// 0.0 || level > 0.5) { return failure; }` — among the statements
/// FOLLOWING ScanCall's own statement in Body's top-level statement
/// list, skipping any statement that cannot touch ScannedVar (a call
/// like `pclose(proc);`, which reads Proc and never Var — the fixture's
/// own too_narrow_call_fires row has exactly one such statement between
/// the scan and its own ceiling guard) rather than requiring strict
/// adjacency. Answers the admissible window the FALL-THROUGH (the
/// guard's condition being false) proves: [Lo, Hi] from the two
/// `||`-joined escape-bound leaves, when both are read and the THEN
/// branch always returns. Declines (std::nullopt) as soon as the walk
/// reaches a statement that MAY reassign ScannedVar before any guard is
/// found (mayAssignVar) — an intervening reassignment would make "the
/// guard describes the scanned value's own window" false, so the walk
/// stops rather than reading a stale guard past it — or when the list
/// ends with no qualifying guard found at all, or the first `if`
/// reached is not the two-leaf `||` escape-bound shape with an
/// always-returning THEN — the fixture's own too_narrow_call_fires row
/// is exactly the qualifying shape; fitting_call_determined carries no
/// such guard at all (Ceiling absent, cross.4 not asked, the crossed
/// fact's own window alone is recorded by cross.3).
std::optional<FloatWindow>
guardCeilingAfterScan(const clang::CompoundStmt *Body,
                       const clang::CallExpr *ScanCall,
                       const clang::VarDecl *ScannedVar) {
  const std::vector<clang::Stmt *> Stmts(Body->body_begin(), Body->body_end());
  bool PastScan = false;
  for (clang::Stmt *S : Stmts) {
    if (!PastScan) {
      if (S->getSourceRange().fullyContains(ScanCall->getSourceRange()) ||
          S == ScanCall)
        PastScan = true;
      continue;
    }
    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      if (If->getElse() || !If->getThen())
        return std::nullopt;
      const auto *Cond = clang::dyn_cast<clang::BinaryOperator>(
          If->getCond()->IgnoreParenImpCasts());
      if (!Cond || Cond->getOpcode() != clang::BO_LOr)
        return std::nullopt;
      FloatWindow Ceiling{-std::numeric_limits<double>::infinity(),
                           std::numeric_limits<double>::infinity()};
      bool LeftOk = applyEscapeBound(Cond->getLHS(), ScannedVar, Ceiling);
      bool RightOk = applyEscapeBound(Cond->getRHS(), ScannedVar, Ceiling);
      if (!LeftOk || !RightOk)
        return std::nullopt;
      if (!thenAlwaysReturns(If->getThen()))
        return std::nullopt;
      return Ceiling;
    }
    if (mayAssignVar(S, ScannedVar))
      return std::nullopt;
    // any other statement (pclose(proc);, an unrelated declaration,
    // ...) cannot touch ScannedVar in a way this reader must react to
    // — walk past it and keep looking for the guard.
  }
  return std::nullopt;
}

/* ── cross.3: recording the crossed window ───────────────────────────── */

/// Records the crossed [Lo, Hi] window at Site's scanned variable —
/// RefinedWindows.h's SignedWindow sink when the variable's own
/// declared type is a fixed-width signed integer (signedIntegerWindow
/// recognizes it), or FloatPremise.h's FloatWindow sink when it is
/// double/float (isBinaryFloatType) — the same sort-dispatch
/// FactExport.cpp's own numberCaseJson overload pair applies on the
/// PRODUCER side, mirrored here on the CONSUMER side. A scanned
/// variable of neither sort (an int the fact's own window does not fit
/// exactly, a non-arithmetic type, ...) records nothing — this unit's
/// own scan-site scope (a %lf format string reading a `double`, or an
/// integer scan reading a fixed-width int) already restricts which
/// variables reach this call, so an unreached sort here would be a
/// defect in that gate, not a case this function itself declines by
/// name.
void recordScannedWindow(const ForeignPopenSite &Site,
                          clang::ASTContext &Context, double Lo, double Hi) {
  clang::QualType T = Site.ScannedVar->getType();
  if (signedIntegerWindow(Context, T)) {
    recordRefinedWindow(Site.ScannedVar->getSourceRange(),
                         SignedWindow{static_cast<int64_t>(Lo),
                                      static_cast<int64_t>(Hi)},
                         T.getAsString());
    return;
  }
  if (isBinaryFloatType(T)) {
    recordRefinedFloatWindow(Site.ScannedVar->getSourceRange(),
                              FloatWindow{Lo, Hi}, T.getAsString());
  }
}

} // namespace

std::string ForeignFactPath(llvm::StringRef TargetPath) {
  return (TargetPath + ".facts.json").str();
}

void checkForeignEdges(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  clang::ASTContext &Context = Function->getASTContext();
  PopenCollector Collector(Context);
  Collector.TraverseStmt(const_cast<clang::CompoundStmt *>(Body));

  for (const ForeignPopenSite &Site : Collector.Sites) {
    // cross.6: read the sibling fact file — missing vs. unreadable are
    // told apart by readForeignFact's own two distinct Reason prefixes.
    std::string FactPath = ForeignFactPath(Site.TargetPath);
    std::string DisplayFactPath = ForeignFactPath(Site.DisplayTargetPath);
    std::string Reason;
    std::optional<ForeignFunctionFact> Fact =
        readForeignFact(FactPath, DisplayFactPath, Reason);
    if (!Fact) {
      Report(Site.Loc, "undetermined: " + Reason);
      continue;
    }

    // cross.3/cross.4/cross.5: the return cases determine what the
    // scanned variable's own window is. This unit's own scan-site scope
    // (a %lf format string) reads a `double` — a number-cased return is
    // the shape cross.3 lowers; a return that ALSO carries a null case
    // is cross.5's absence arm, judged against the scanned variable's
    // OWN declared type (std::optional<double> admits it; a bare
    // `double` local does not, since a %lf scan into a bare double has
    // no representation for "the target returned nothing").
    bool HasNull = false;
    bool HasNumber = false;
    double NumberLo = 0.0, NumberHi = 0.0;
    bool MultipleNumberCases = false;
    for (const ForeignCase &Case : Fact->ReturnCases) {
      if (Case.CaseSort == ForeignCase::Sort::Null) {
        HasNull = true;
        continue;
      }
      if (Case.CaseSort == ForeignCase::Sort::Number) {
        if (HasNumber) {
          // more than one present number case — the hull IS the union,
          // but this unit reads only a single window per fact
          // (cross.3's own scope, mirroring FactExport.cpp's own
          // hull-on-write); union them here the same way, rather than
          // decline outright, since a union of windows is still a
          // window this unit's own subset asks can state.
          NumberLo = std::min(NumberLo, Case.Lo);
          NumberHi = std::max(NumberHi, Case.Hi);
          MultipleNumberCases = true;
          continue;
        }
        HasNumber = true;
        NumberLo = Case.Lo;
        NumberHi = Case.Hi;
        continue;
      }
      // a string/boolean/object present case: this unit's own popen/
      // fscanf %lf scope has no lowering for it — declined by name
      // below once every case has been walked, so a mixed
      // number-and-object return still names the unread arm rather
      // than silently dropping it.
      Report(Site.Loc,
             "undetermined: foreign-edge-return-sort-not-derived: " +
                 Fact->Name +
                 " states a return case this unit's popen/fscanf scan "
                 "does not lower (string/boolean/object)");
      HasNumber = false;
      break;
    }
    (void)MultipleNumberCases;
    if (!HasNumber && !HasNull) {
      continue; // the decline above already reported this site
    }
    if (!HasNumber && HasNull) {
      Report(Site.Loc,
             "undetermined: foreign-edge-return-sort-not-derived: " +
                 Fact->Name +
                 " states a return of null alone — no number case for "
                 "this unit's %lf scan to bind a window from");
      continue;
    }

    // cross.5: the absence arm. The BINDING that actually represents
    // the target's None/Some duality decides the verdict —
    // std::optional<T> admits the null case (determined fitting, no
    // report); a bare scalar refuses it (determined fire). fscanf's
    // own third argument is always a plain scalar's AddrOf ([cstdio.
    // syn]'s own contract — never a std::optional<T>*), so the
    // representing binding is not always Site.ScannedVar itself:
    // optionalBindingAfterScan looks forward in the same statement
    // list for a std::optional<T> local assigned directly FROM the
    // scanned scalar (the fixture's own `std::optional<double> result
    // = level;` shape) and, when found, judges THAT binding's type
    // instead — the scanned scalar's own type is the fallback only
    // when no such forward flow exists.
    const clang::VarDecl *OptionalBinding =
        optionalBindingAfterScan(Body, Site.ScanCall, Site.ScannedVar);
    const clang::VarDecl *RepresentingVar =
        OptionalBinding ? OptionalBinding : Site.ScannedVar;
    const clang::CXXRecordDecl *ScannedRecord =
        RepresentingVar->getType().getCanonicalType()->getAsCXXRecordDecl();
    bool ScannedIsOptional = isStdOptionalRecord(ScannedRecord);
    if (HasNull && !ScannedIsOptional) {
      Report(Site.Loc,
             "foreign-edge-absence-refused: " + Fact->Name +
                 " states a null return case, and the scanned binding "
                 "declares no std::optional<T> to represent it");
      continue;
    }
    // HasNull && ScannedIsOptional: determined fitting for that arm —
    // no report; the number arm (the has_value()==true case) still
    // proceeds through cross.3/cross.4 below over NumberLo/NumberHi.

    // cross.2: the OUTBOUND leg. Recognized here as a second literal
    // argument on the SAME popen() command line beyond the interpreter/
    // script words this unit already consumed for TargetPath — the
    // fixture corpus's own popen rows carry no such literal (the two
    // v-cross.cpp/consume_from_python.cpp shapes both read stdout only,
    // no argv-scalar/stdin write), so this unit's own outbound leg is
    // UNCONDITIONALLY the "no outbound channel" no-fire case today: no
    // value crosses OUT through popen's own argv-only interface in any
    // recognized row, so there is nothing here to fit-check or fire on
    // — mirrored on execFileSyncEdgeOf's own "no payload, no second
    // argv element" branch (fileCrossingOf), which is likewise not a
    // decline. A future row writing a literal into the command string
    // (or into the target's stdin before the popen call) is this
    // unit's own stated remainder for cross.2's fire path — the
    // fit-check machinery (kernelConfirmsSubset) already exists above
    // for cross.4 and is the same call cross.2's outbound ask would
    // make once such a row is recognized.

    // cross.4: a too-narrow declared return fires. Two independent
    // sources of a caller-side ceiling apply, tried in turn — an
    // early-return GUARD reading the scanned variable's own bounds
    // right after the scan (consume_from_python.cpp's own
    // too_narrow_call_designed_to_fire shape: `if (level < 0.0 || level
    // > 0.5) { return failure; }` immediately following the fscanf,
    // mirroring hasDominatingZeroGuard's own "statement immediately
    // following the construct" reading, restated for a two-sided
    // ceiling rather than a single excluded value) OR a declared
    // rfl::Validator<T, C...> (DeclaredRefinement.h::
    // readDeclaredValidator, C++'s own declared-refinement notation),
    // when the scanned binding carries one instead. This detection
    // runs REGARDLESS of the seam's own liveness — a found ceiling
    // with a dead seam is undetermined (the premise exists but cannot
    // be asked), never silently skipped the way "no ceiling at all"
    // is.
    std::optional<FloatWindow> Ceiling =
        guardCeilingAfterScan(Body, Site.ScanCall, Site.ScannedVar);
    if (!Ceiling) {
      std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
          Context, Site.ScannedVar->getType(), Site.ScannedVar->getSourceRange());
      if (Declared) {
        std::optional<SignedWindow> DeclaredWindow;
        for (const DeclaredConstraint &C : Declared->Constraints) {
          if (const auto *Bound = std::get_if<NumericBound>(&C)) {
            if (!DeclaredWindow)
              DeclaredWindow = SignedWindow{INT64_MIN, INT64_MAX};
            int64_t Threshold =
                Bound->Threshold +
                (Bound->Open
                     ? (Bound->BoundSide == NumericBound::Side::Lower ? 1 : -1)
                     : 0);
            if (Bound->BoundSide == NumericBound::Side::Lower)
              DeclaredWindow->Lo = std::max(DeclaredWindow->Lo, Threshold);
            else
              DeclaredWindow->Hi = std::min(DeclaredWindow->Hi, Threshold);
          }
        }
        if (DeclaredWindow)
          Ceiling = FloatWindow{static_cast<double>(DeclaredWindow->Lo),
                                 static_cast<double>(DeclaredWindow->Hi)};
      }
    }
    if (Ceiling) {
      if (!Seam || !Seam->IsLive()) {
        Report(Site.Loc,
               "undetermined: foreign-edge-return-too-narrow-not-derived: "
               "the kernel seam did not answer (the scanned binding states "
               "a ceiling, but the too-narrow premise could not be asked)");
        continue;
      }
      std::string CrossedWire = floatWindowWire(NumberLo, NumberHi);
      std::string CeilingWire = floatWindowWire(Ceiling->Lo, Ceiling->Hi);
      if (!kernelConfirmsSubset(*Seam, CrossedWire, CeilingWire)) {
        Report(Site.Loc,
               "foreign-edge-return-too-narrow: " + Fact->Name +
                   "'s crossed return does not sit inside the scanned "
                   "binding's own stated ceiling");
        continue;
      }
    }

    recordScannedWindow(Site, Context, NumberLo, NumberHi);
  }
}

} // namespace clang::tidy::refined
