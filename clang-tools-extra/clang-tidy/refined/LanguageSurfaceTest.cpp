//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// checkTemplateInstantiationCalls used to report "undetermined:
// template-instantiation-not-read" unconditionally for every consumed
// call to a function-template instantiation, with no check for whether
// CallResultWindow.h's own exported callResultWindowOf could already
// summarize the same call (A10.sink.invariant/A10.xfer.generic/
// A10.xfer.rest, e2e corpus) or for whether the instantiated return
// type was ever a sort any refined/ unit models at all (A6.edge.process/
// A6.seed.boundary/A6.seed.literal's std::istream& parse-stand-in
// chain). This file is written beside that fix (LanguageSurface.cpp,
// TemplateInstantiationCallCollector::VisitCallExpr) per
// TESTING-TENETS.md's "WRITE one ... named
// Test<IdWithDotsAsUnderscores>_<What>" — not run by this lane; the
// orchestrator runs every gate.
//
//===----------------------------------------------------------------------===//

#include "CallResultWindow.h"
#include "LanguageSurface.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclBase.h"
#include "clang/Tooling/Tooling.h"
#include "llvm/Support/Casting.h"
#include "gtest/gtest.h"
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace {

struct RecordedDiagnostic {
  std::string Message;
};

/// Runs checkTemplateInstantiationCalls over every function body in Code
/// and returns every diagnostic it reported, in traversal order — the
/// same "build an AST, call the check directly, read back Report's own
/// calls" shape this directory's checks are already written to support
/// (each check takes a Report callback rather than owning a
/// clang-tidy::ClangTidyCheck of its own).
std::vector<RecordedDiagnostic> runOnCode(llvm::StringRef Code) {
  std::vector<RecordedDiagnostic> Diagnostics;
  auto AST = clang::tooling::buildASTFromCode(Code);
  if (!AST)
    return Diagnostics;

  auto Report = [&](clang::SourceLocation, llvm::StringRef Message) {
    Diagnostics.push_back({Message.str()});
  };

  for (clang::Decl *D :
       AST->getASTContext().getTranslationUnitDecl()->decls()) {
    auto *FD = clang::dyn_cast<clang::FunctionDecl>(D);
    if (!FD || !FD->hasBody() || FD->isTemplateInstantiation())
      continue;
    checkTemplateInstantiationCalls(FD, Report);
  }
  return Diagnostics;
}

/// A10.sink.invariant/A10.xfer.generic's own shape: a consumed call to
/// `identity<int32_t>` — instantiated body `return x;`, a bare
/// parameter, CallResultWindow.h's own recognized single-return shape.
/// Before the fix this reported "template-instantiation-not-read"
/// unconditionally; after the fix, callResultWindowOf succeeds on the
/// SAME call, so this axis owes nothing.
TEST(LanguageSurfaceTest,
     TestA10_xfer_generic_TemplateInstantiationCallsStaySilentWhenCallResultWindowSummarizes) {
  llvm::StringRef Code = R"cpp(
    template <class T> T identity(T x) { return x; }
    struct Holder { int age; };
    Holder wrap(int x) {
      Holder h{identity(x)};
      return h;
    }
  )cpp";
  std::vector<RecordedDiagnostic> Diagnostics = runOnCode(Code);
  for (const RecordedDiagnostic &Diagnostic : Diagnostics)
    EXPECT_EQ(Diagnostic.Message.find("template-instantiation-not-read"),
              std::string::npos)
        << "identity(x)'s instantiated body is a bare-parameter single "
           "return, already read by callResultWindowOf; this axis should "
           "report nothing for it";
}

/// A6.edge.process/A6.seed.boundary/A6.seed.literal's own shape: a
/// consumed call to a template instantiation whose INSTANTIATED return
/// type is a reference (std::istream&), not a fixed-width signed
/// integer — never a construct CallResultWindow.h's own isJudgeableCallee-
/// style gate would even ask a window of. The fix's return-type gate
/// should silence this the same way, without callResultWindowOf ever
/// being consulted (a reference return has no signedIntegerWindow at
/// all).
TEST(LanguageSurfaceTest,
     TestA6_edge_process_TemplateInstantiationCallsStaySilentForNonIntegerReturn) {
  llvm::StringRef Code = R"cpp(
    template <class T> T &identity_ref(T &x) { return x; }
    void consume(int &is) {
      int &r = identity_ref(is);
      (void)r;
    }
  )cpp";
  std::vector<RecordedDiagnostic> Diagnostics = runOnCode(Code);
  for (const RecordedDiagnostic &Diagnostic : Diagnostics)
    EXPECT_EQ(Diagnostic.Message.find("template-instantiation-not-read"),
              std::string::npos)
        << "identity_ref's instantiated return type is a reference, not "
           "a fixed-width signed integer; no refined/ unit ever asks a "
           "window of it, so this axis owes no diagnostic";
}

/// A10.xfer.rest's own shape: a consumed call to `count_rest(1, 2, 3)`
/// whose instantiated body is `return sizeof...(args);` — a
/// SizeOfPackExpr, which CallResultWindow.cpp's own substitute() has no
/// case for. callResultWindowOf correctly declines, so this axis's own
/// named remainder still fires — the fix's two silences (return-type
/// gate, callResultWindowOf) are NOT a general suppression of this
/// message, only a narrowing to calls CallResultWindow.h truly cannot
/// already summarize.
TEST(LanguageSurfaceTest,
     TestA10_xfer_rest_TemplateInstantiationCallsStillReportsWhenCallResultWindowDeclines) {
  llvm::StringRef Code = R"cpp(
    template <class... Args> int count_rest(Args... args) {
      return sizeof...(args);
    }
    struct Holder { int age; };
    Holder wrap() {
      Holder h{count_rest(1, 2, 3)};
      return h;
    }
  )cpp";
  std::vector<RecordedDiagnostic> Diagnostics = runOnCode(Code);
  bool Found = false;
  for (const RecordedDiagnostic &Diagnostic : Diagnostics)
    if (Diagnostic.Message.find("template-instantiation-not-read") !=
        std::string::npos)
      Found = true;
  EXPECT_TRUE(Found) << "count_rest's instantiated body (sizeof...(args)) "
                        "is outside substitute()'s recognized shapes; "
                        "callResultWindowOf declines, so this axis's own "
                        "named remainder is still owed";
}

} // namespace
} // namespace clang::tidy::refined
