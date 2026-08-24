//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "ModuleSurface.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"

namespace clang::tidy::refined {

namespace {

class ModuleSurfaceCollector
    : public clang::RecursiveASTVisitor<ModuleSurfaceCollector> {
public:
  bool VisitNamespaceDecl(clang::NamespaceDecl *NS) {
    Entries.push_back({"namespace-definition", NS->isAnonymousNamespace()
                                                     ? "anonymous"
                                                     : NS->getNameAsString()});
    return true;
  }

  bool VisitUsingDecl(clang::UsingDecl *Using) {
    Entries.push_back({"using-declaration", Using->getNameAsString()});
    return true;
  }

  bool VisitUsingDirectiveDecl(clang::UsingDirectiveDecl *Directive) {
    const clang::NamespaceDecl *Nominated = Directive->getNominatedNamespace();
    Entries.push_back(
        {"using-directive",
         Nominated ? Nominated->getQualifiedNameAsString() : "<unresolved>"});
    return true;
  }

  std::vector<ModuleSurfaceEntry> Entries;
};

} // namespace

std::vector<ModuleSurfaceEntry>
recognizeModuleSurface(const clang::TranslationUnitDecl *TU) {
  ModuleSurfaceCollector Collector;
  Collector.TraverseDecl(const_cast<clang::TranslationUnitDecl *>(TU));
  return Collector.Entries;
}

} // namespace clang::tidy::refined
