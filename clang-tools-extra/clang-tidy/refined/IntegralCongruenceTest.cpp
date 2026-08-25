//
// integralConversionWindow reads [conv.integral] p3 at a written cast:
// "the result is the unique value of the destination type that is
// congruent to the source integer modulo 2^N, where N is the width of
// the destination type" (specifications/cpp/source/expressions.tex
// lines 1013-1018). This file is written beside the fix that made the
// numeric transfer apply that rule instead of carrying a source value
// straight past a narrowing cast (A7.xfer.typed's own
// `static_cast<uint8_t>(300)`, which reported {300} where the clause
// determines {44}) — per TESTING-TENETS.md's "WRITE one ... named
// Test<IdWithDotsAsUnderscores>_<What>"; not run by this lane, the
// orchestrator runs every gate.
//
//===----------------------------------------------------------------------===//

#include "IntegralCongruence.h"
#include "clang/AST/ASTContext.h"
#include "clang/Tooling/Tooling.h"
#include "gtest/gtest.h"
#include <memory>
#include <optional>
#include <vector>

namespace clang::tidy::refined {
namespace {

/// One AST to borrow an ASTContext from — integralConversionWindow reads
/// only the destination QualType's own width and signedness, so any
/// translation unit declaring the fixed-width types serves.
std::unique_ptr<clang::ASTUnit> typesUnit() {
  return clang::tooling::buildASTFromCodeWithArgs(
      "#include <cstdint>\n"
      "uint8_t u8; int8_t i8; uint16_t u16; int16_t i16;\n"
      "int32_t i32; uint32_t u32; int64_t i64; uint64_t u64;\n",
      {"-std=c++20"});
}

/// The declared type of the global named Name in Unit.
clang::QualType typeNamed(clang::ASTUnit &Unit, llvm::StringRef Name) {
  for (clang::Decl *D : Unit.getASTContext().getTranslationUnitDecl()->decls())
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(D))
      if (Var->getName() == Name)
        return Var->getType();
  return clang::QualType();
}

/// The exact value list a window carries, or an empty vector when it
/// carries only a hull.
std::vector<int64_t> exactOf(const std::optional<SignedWindow> &Window) {
  if (!Window || !Window->Exact)
    return {};
  return *Window->Exact;
}

TEST(A7_xfer_typed_IntegralConversion, NarrowingToUnsignedIsCongruentModulo) {
  std::unique_ptr<clang::ASTUnit> Unit = typesUnit();
  ASSERT_TRUE(Unit);
  clang::ASTContext &Context = Unit->getASTContext();

  // The row's own value: 300 narrowed to uint8_t is 300 mod 256 = 44,
  // the ONE value [conv.integral] p3 names — an exact set, not a hull.
  SignedWindow Source{300, 300, std::vector<int64_t>{300}};
  std::optional<SignedWindow> Image =
      integralConversionWindow(Context, Source, typeNamed(*Unit, "u8"));
  ASSERT_TRUE(Image);
  EXPECT_EQ(44, Image->Lo);
  EXPECT_EQ(44, Image->Hi);
  EXPECT_EQ(std::vector<int64_t>{44}, exactOf(Image));
}

TEST(A7_xfer_typed_IntegralConversion, NarrowingToSignedWrapsToNegative) {
  std::unique_ptr<clang::ASTUnit> Unit = typesUnit();
  ASSERT_TRUE(Unit);
  clang::ASTContext &Context = Unit->getASTContext();

  // 200 narrowed to int8_t: the residue 200 sits at or past the
  // destination's own sign bit (128), so the congruent value in
  // int8_t's range is 200 - 256 = -56. [basic.fundamental]'s mandated
  // two's-complement representation is what makes this the clause's own
  // unique answer rather than an implementation choice.
  SignedWindow Source{200, 200, std::vector<int64_t>{200}};
  std::optional<SignedWindow> Image =
      integralConversionWindow(Context, Source, typeNamed(*Unit, "i8"));
  ASSERT_TRUE(Image);
  EXPECT_EQ(-56, Image->Lo);
  EXPECT_EQ(-56, Image->Hi);
  EXPECT_EQ(std::vector<int64_t>{-56}, exactOf(Image));
}

TEST(A7_xfer_typed_IntegralConversion, FittingWindowCrossesUnchanged) {
  std::unique_ptr<clang::ASTUnit> Unit = typesUnit();
  ASSERT_TRUE(Unit);
  clang::ASTContext &Context = Unit->getASTContext();

  // A window already inside the destination's range: the congruence is
  // the identity, and the scatter survives with it. This is the shape
  // every widening `static_cast<int32_t>(size())` in the corpus takes,
  // and the reason the fix does not disturb those rows.
  SignedWindow Source{0, 150, std::vector<int64_t>{0, 150}};
  std::optional<SignedWindow> Image =
      integralConversionWindow(Context, Source, typeNamed(*Unit, "i32"));
  ASSERT_TRUE(Image);
  EXPECT_EQ(0, Image->Lo);
  EXPECT_EQ(150, Image->Hi);
  EXPECT_EQ((std::vector<int64_t>{0, 150}), exactOf(Image));
}

TEST(A7_xfer_typed_IntegralConversion, ScatterReducesMemberByMember) {
  std::unique_ptr<clang::ASTUnit> Unit = typesUnit();
  ASSERT_TRUE(Unit);
  clang::ASTContext &Context = Unit->getASTContext();

  // A fully-known source set stays fully known: each member gets its own
  // congruent value (300 -> 44, 256 -> 0, 511 -> 255), sorted and
  // deduplicated. A determinable construction owes its exact set.
  SignedWindow Source{256, 511, std::vector<int64_t>{300, 256, 511}};
  std::optional<SignedWindow> Image =
      integralConversionWindow(Context, Source, typeNamed(*Unit, "u8"));
  ASSERT_TRUE(Image);
  EXPECT_EQ((std::vector<int64_t>{0, 44, 255}), exactOf(Image));
  EXPECT_EQ(0, Image->Lo);
  EXPECT_EQ(255, Image->Hi);
}

TEST(A7_xfer_typed_IntegralConversion, WideningToSixtyFourBitIsIdentity) {
  std::unique_ptr<clang::ASTUnit> Unit = typesUnit();
  ASSERT_TRUE(Unit);
  clang::ASTContext &Context = Unit->getASTContext();

  // A 64-bit destination this int64 representation cannot state a full
  // range for is still a WIDENING conversion for any window it carries:
  // the congruence is the identity and the window crosses unchanged,
  // rather than the whole conversion going unread.
  SignedWindow Source{0, 200, std::vector<int64_t>{0, 200}};
  std::optional<SignedWindow> Image =
      integralConversionWindow(Context, Source, typeNamed(*Unit, "u64"));
  ASSERT_TRUE(Image);
  EXPECT_EQ(0, Image->Lo);
  EXPECT_EQ(200, Image->Hi);
}

} // namespace
} // namespace clang::tidy::refined
