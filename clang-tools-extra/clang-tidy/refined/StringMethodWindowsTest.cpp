//
// constantSizeArg used to read a find-family call's `pos` argument with
// integerLiteralValue alone, whose own IgnoreParenImpCasts does not peel
// a CXXDefaultArgExpr. Measured (`pnpm cpp:ast:dump ... A3.xfer.search
// .cpp`, find_literal_inside): `s.find("z")` arrives with TWO arguments
// -- the needle, and a CXXDefaultArgExpr > ImplicitCastExpr
// <IntegralCast> > IntegerLiteral 0 for the `pos` position
// [string.find] declares as `size_type pos = 0`. So every find call
// written WITHOUT an explicit pos (the ordinary spelling) failed the
// `Receiver && Needle && Pos` gate in stringMethodResultWindow and fell
// to the position-or-npos hull [-1, INT64_MAX], even with the receiver
// and needle both literal -- a fully-known construction answered with a
// hull instead of its own exact value, which then escaped every narrow
// declared window it flowed into (A3.xfer.search's find_literal_inside
// and find_empty_needle_inside, e2e corpus).
//
// This file is written beside that fix (StringMethodWindows.cpp,
// constantSizeArg) per TESTING-TENETS.md's "WRITE one ... named
// Test<IdWithDotsAsUnderscores>_<What>" -- not run by this lane; the
// orchestrator runs every gate.
//
//===----------------------------------------------------------------------===//

#include "StringMethodWindows.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclBase.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Frontend/ASTUnit.h"
#include "clang/Tooling/Tooling.h"
#include "llvm/Support/Casting.h"
#include "gtest/gtest.h"
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace {

/// Every CXXMemberCallExpr in Code, in traversal order -- the same
/// node stringMethodResultWindow itself takes.
struct MemberCallCollector
    : public clang::RecursiveASTVisitor<MemberCallCollector> {
  std::vector<const clang::CXXMemberCallExpr *> Calls;
  bool VisitCXXMemberCallExpr(clang::CXXMemberCallExpr *Call) {
    Calls.push_back(Call);
    return true;
  }
};

/// The window stringMethodResultWindow answers for the LAST member call
/// in Code -- the fixture bodies below each end on the call under test.
std::optional<SignedWindow> lastCallWindow(llvm::StringRef Code,
                                           std::unique_ptr<clang::ASTUnit> &AST) {
  AST = clang::tooling::buildASTFromCodeWithArgs(Code, {"-std=c++17"});
  if (!AST)
    return std::nullopt;
  MemberCallCollector Collector;
  Collector.TraverseDecl(AST->getASTContext().getTranslationUnitDecl());
  if (Collector.Calls.empty())
    return std::nullopt;
  return stringMethodResultWindow(Collector.Calls.back());
}

/// A3.xfer.search's own find_literal_inside: `"z".find("z")` on a
/// literal-initialized receiver with a literal needle and NO written
/// pos. [string.find]/1: find returns the lowest xpos such that the
/// match holds -- here 0, the receiver's own first (and only) position.
/// The answer owed is the EXACT singleton {0}, never the hull.
TEST(StringMethodWindowsTest,
     TestA3_xfer_search_DefaultedPosReadsFindExactly) {
  llvm::StringRef Code = R"cpp(
    #include <string>
    void body() {
      std::string s = "z";
      auto i = s.find("z");
      (void)i;
    }
  )cpp";
  std::unique_ptr<clang::ASTUnit> AST;
  std::optional<SignedWindow> Window = lastCallWindow(Code, AST);
  ASSERT_TRUE(Window.has_value());
  EXPECT_EQ(Window->Lo, 0)
      << R"("z".find("z") is exactly {0}; a low bound below 0 means the )"
         "defaulted pos argument was not read and the call fell to the "
         "position-or-npos hull";
  EXPECT_EQ(Window->Hi, 0)
      << R"("z".find("z") is exactly {0}; an unbounded high bound means )"
         "the defaulted pos argument was not read";
}

/// A3.xfer.search's own find_empty_needle_inside: `"AB".find("")`.
/// [string.find]/1's condition is vacuous for an empty needle, so the
/// lowest satisfying xpos is 0 -- the empty needle matches at the start
/// of every haystack. Exercised separately from the singleton-receiver
/// row above because the empty needle is the boundary case a
/// byte-comparison loop written the wrong way returns npos for.
TEST(StringMethodWindowsTest,
     TestA3_xfer_search_EmptyNeedleFindsPositionZero) {
  llvm::StringRef Code = R"cpp(
    #include <string>
    void body() {
      std::string s = "AB";
      auto i = s.find("");
      (void)i;
    }
  )cpp";
  std::unique_ptr<clang::ASTUnit> AST;
  std::optional<SignedWindow> Window = lastCallWindow(Code, AST);
  ASSERT_TRUE(Window.has_value());
  EXPECT_EQ(Window->Lo, 0)
      << R"("AB".find("") is exactly {0} -- the empty needle matches at )"
         "the start of every haystack";
  EXPECT_EQ(Window->Hi, 0)
      << R"("AB".find("") is exactly {0}; an unbounded high bound means )"
         "the defaulted pos argument was not read";
}

/// The other direction, so the fix above is a widening rather than a
/// general claim that every find answers a singleton: an UNREAD receiver
/// (a parameter) still carries [string.find]'s whole image -- a
/// non-negative position, or the npos sentinel this window folds to -1.
/// A3.xfer.search's own find_outside is this shape, and -1 is what puts
/// the flowing set outside Wide's [0, 200].
TEST(StringMethodWindowsTest,
     TestA3_xfer_search_UnreadReceiverKeepsNposInTheImage) {
  llvm::StringRef Code = R"cpp(
    #include <string>
    void body(const std::string &s) {
      auto i = s.find("z");
      (void)i;
    }
  )cpp";
  std::unique_ptr<clang::ASTUnit> AST;
  std::optional<SignedWindow> Window = lastCallWindow(Code, AST);
  ASSERT_TRUE(Window.has_value());
  EXPECT_EQ(Window->Lo, -1)
      << "an unread receiver's find can answer npos, folded to -1 here; a "
         "low bound of 0 would drop the sentinel and admit the value into "
         "every non-negative declared window";
  EXPECT_GT(Window->Hi, 200)
      << "an unread receiver's find has no upper bound narrower than "
         "size_type's own, so it escapes Wide's [0, 200]";
}

} // namespace
} // namespace clang::tidy::refined
