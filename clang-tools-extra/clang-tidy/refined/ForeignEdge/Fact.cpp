#include "ForeignEdge/Internal.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/MemoryBuffer.h"
#include <optional>
#include <string>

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

} // namespace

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

} // namespace clang::tidy::refined
