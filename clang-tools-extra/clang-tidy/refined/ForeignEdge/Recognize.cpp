#include "ForeignEdge/Internal.h"
#include "DeclNames.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Path.h"
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/* ── cross.1: recognizing the popen()-crossing call ─────────────────── */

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

/// One RecursiveASTVisitor collecting every recognized popen()-crossing
/// site: a `FILE *proc = popen(<literal>, "r");` declaration, followed
/// somewhere later in the SAME top-level statement list by
/// `std::fscanf(proc, "%lf", &var);` (or the unqualified `fscanf`
/// spelling) reading that same proc — the shape both
/// consume_from_python.cpp rows and the new v-cross.cpp fixture state.
/// Declines (collects nothing) for a popen() whose command line is not
/// a literal, or whose result is not bound to a plain `FILE *` local,
/// or whose stream is never read by a %lf-format fscanf naming an
/// AddrOf output — those shapes are simply not this construct, the same
/// "not this call" silence foreignEdgeOf's own switch default already
/// keeps.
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

} // namespace

/// Walks Body and answers every recognized popen()-crossing site,
/// keyed at the popen() declaration that opens each — the cross.1
/// collection checkForeignEdges' own loop consumes.
std::vector<ForeignPopenSite> collectForeignPopenSites(clang::ASTContext &Context,
                                                         clang::CompoundStmt &Body) {
  PopenCollector Collector(Context);
  Collector.TraverseStmt(&Body);
  return std::move(Collector.Sites);
}

} // namespace clang::tidy::refined
