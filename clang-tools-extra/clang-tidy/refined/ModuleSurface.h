//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The module-surface unit: surface.d's own row — "imports, re-exports,
// dynamic import, cross-file summaries" — restated for C++'s own
// module vocabulary, per this checker's own single-translation-unit
// scope (clang-tidy compiles and checks one TU per invocation,
// scripts/cppsyntax-coverage-report.ts's own per-file loop). C++ has
// no `import`/`export` statement in the TypeScript/module sense this
// checker reads: the analogous surface is `namespace`/`using`
// ([namespace.def]/[namespace.udecl]/[namespace.udir], declarations.tex
// line 8433/8878/8664) for IN-TU organization, and `#include` +
// separate compilation for CROSS-TU value flow — a construct
// ExternalModule.h already names (a header-declared, not-locally-
// defined function is exactly the "no fact/manifest" cross-TU boundary
// that unit's own doc comment states).
//
// THIS UNIT'S OWN FINDING, stated plainly rather than half-built: a
// namespace/using construct changes NAME LOOKUP, never the DECLARATION
// a name resolves to ([namespace.udecl] line 8908: "names the set of
// declarations found by lookup" — the SAME declaration a fully-
// qualified name would find). clang's own Sema resolves every
// namespace-qualified name, every `using`-declared alias, and every
// `using namespace`-opened name down to the identical Decl* before any
// refined/ check module's own AST walk ever runs — CallResultWindow.cpp,
// WindowNarrowing.h, and every other reader in this directory already
// read THROUGH a namespace-qualified DeclRefExpr/CallExpr exactly as
// they read an unqualified one, with no special-casing needed.
//
// NO DIAGNOSTIC IS EVER OWED FOR A NAMESPACE/USING CONSTRUCT ITSELF —
// unlike LanguageSurface.h's own "recognized: ..." messages (a
// permanent, never-marker-covered fire under scripts/cppsyntax-
// coverage-report.ts's own kindOfMessage split: any message not
// starting with "undetermined:" counts as a fire, so a bare
// recognition with no attached judgment left unread would only ever
// add noise to the TOTAL line, never resolve to a determined-or-
// undetermined verdict). This unit therefore performs no AST walk and
// exposes no Report callback: recognizeModuleSurface below is a pure
// QUERY function other tooling (a future coverage census, a doc
// generator) can call to confirm a namespace/using shape is present,
// with no diagnostic side effect — the determination this unit states
// is that nothing downstream needs fixing, not a fact to relay through
// the diagnostic channel every other unit in this directory uses for
// an open question.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_MODULESURFACE_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_MODULESURFACE_H

#include <string>
#include <vector>

namespace clang {
class TranslationUnitDecl;
} // namespace clang

namespace clang::tidy::refined {

/// One recognized namespace/using construct: Kind is
/// "namespace-definition", "using-declaration", or "using-directive";
/// Name is the namespace's own name ("anonymous" for an unnamed
/// namespace), the using-declared target's name, or the nominated
/// namespace's own qualified name, respectively.
struct ModuleSurfaceEntry {
  std::string Kind;
  std::string Name;
};

/// Every NamespaceDecl/UsingDecl/UsingDirectiveDecl found anywhere in
/// TU, as a plain census with NO diagnostic side effect (see this
/// header's own file comment for why: a recognition with nothing left
/// undetermined is not a verdict this checker's binary discipline
/// reports through Report()). Exposed for tooling that wants to
/// confirm the shape is present (a coverage census, a doc generator)
/// without adding a permanent unmarked fire to the ordinary
/// clang-tidy diagnostic stream every ordinary corpus run reads.
std::vector<ModuleSurfaceEntry>
recognizeModuleSurface(const clang::TranslationUnitDecl *TU);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_MODULESURFACE_H
