//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Registers RefinedCheck with the ClangTidyModuleRegistry, the same
// registry ParsedAST.cpp:571-576 walks to build its process-lifetime
// AllCTFactories, and the registry standalone clang-tidy's
// ClangTidyASTConsumerFactory reads identically. Mirrors
// clang-tidy/misc/MiscTidyModule.cpp's own shape.
//
//===----------------------------------------------------------------------===//

#include "../ClangTidy.h"
#include "../ClangTidyModule.h"
#include "RefinedCheck.h"

namespace clang::tidy {
namespace refined {
namespace {

class RefinedModule : public ClangTidyModule {
public:
  void addCheckFactories(ClangTidyCheckFactories &CheckFactories) override {
    CheckFactories.registerCheck<RefinedCheck>("refined-check");
  }
};

} // namespace
} // namespace refined

// Register the RefinedModule using this statically initialized variable.
static ClangTidyModuleRegistry::Add<refined::RefinedModule>
    X("refined-module", "Adds the RefinedCpp refinement check.");

// This anchor is used to force the linker to link in the generated object
// file and thus register the RefinedModule.
volatile int RefinedModuleAnchorSource = 0; // NOLINT(misc-use-internal-linkage)

} // namespace clang::tidy
