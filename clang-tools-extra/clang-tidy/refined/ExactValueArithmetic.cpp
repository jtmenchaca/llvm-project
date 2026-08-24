//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "ExactValueArithmetic.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <limits>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Every enumerator EnumDecl declares, read via EnumDecl::enumerators()
/// with each value taken from getInitVal() — the same read
/// EnumeratorSet.cpp's own (file-local) declaredEnumerators performs;
/// restated here since that helper is not exposed across files for
/// four lines of AST reading.
std::vector<int64_t> declaredEnumeratorValues(const clang::EnumDecl &Enum) {
  std::vector<int64_t> Values;
  for (const clang::EnumConstantDecl *EC : Enum.enumerators())
    Values.push_back(EC->getInitVal().getExtValue());
  return Values;
}

/// Peels casts/parens down to a DeclRefExpr naming a ParmVarDecl of
/// unscoped enum type, alongside that type's own EnumDecl — the
/// operand shape this unit reads (enum.1's closed-list value set,
/// distinct from a plain fixed-width integer parameter's window).
const clang::EnumDecl *enumOperand(const clang::Expr *E,
                                   const clang::ParmVarDecl *&OutParam) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      E->IgnoreParenImpCasts());
  if (!Ref)
    return nullptr;
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
  if (!Param)
    return nullptr;
  const auto *EnumTy = Param->getType()->getAs<clang::EnumType>();
  if (!EnumTy || EnumTy->getDecl()->isScoped())
    return nullptr;
  OutParam = Param;
  return EnumTy->getDecl();
}

bool addOverflows(int64_t A, int64_t B) {
  if (B > 0)
    return A > std::numeric_limits<int64_t>::max() - B;
  if (B < 0)
    return A < std::numeric_limits<int64_t>::min() - B;
  return false;
}
bool subOverflows(int64_t A, int64_t B) {
  if (B < 0)
    return A > std::numeric_limits<int64_t>::max() + B;
  if (B > 0)
    return A < std::numeric_limits<int64_t>::min() + B;
  return false;
}
bool mulOverflows(int64_t A, int64_t B) {
  if (A == 0 || B == 0)
    return false;
  if (A == -1 && B == std::numeric_limits<int64_t>::min())
    return true;
  if (B == -1 && A == std::numeric_limits<int64_t>::min())
    return true;
  return (A * B) / B != A;
}

/// The pointwise cross-product {x op y : x in ValuesA, y in ValuesB},
/// folded directly to its own [min, max] hull — arith.3's own
/// "pointwise dispatcher applied over sets" shape, computed locally
/// (both operand lists are already fully known compile-time constants,
/// so no kernel ask is needed to enumerate their cross-product).
/// Declines (returns std::nullopt) the instant any single pointwise
/// combination would overflow int64's own exact-endpoint encoding.
std::optional<SignedWindow>
pointwiseHull(const std::vector<int64_t> &ValuesA,
             const std::vector<int64_t> &ValuesB,
             clang::BinaryOperatorKind Op) {
  bool Any = false;
  int64_t Min = 0, Max = 0;
  for (int64_t A : ValuesA) {
    for (int64_t B : ValuesB) {
      int64_t Result;
      switch (Op) {
      case clang::BO_Add:
        if (addOverflows(A, B))
          return std::nullopt;
        Result = A + B;
        break;
      case clang::BO_Sub:
        if (subOverflows(A, B))
          return std::nullopt;
        Result = A - B;
        break;
      case clang::BO_Mul:
        if (mulOverflows(A, B))
          return std::nullopt;
        Result = A * B;
        break;
      default:
        return std::nullopt;
      }
      if (!Any) {
        Min = Max = Result;
        Any = true;
      } else {
        Min = std::min(Min, Result);
        Max = std::max(Max, Result);
      }
    }
  }
  if (!Any)
    return std::nullopt;
  return SignedWindow{Min, Max};
}

struct ExactValueSite {
  const clang::BinaryOperator *Site;
  std::vector<int64_t> ValuesA;
  std::vector<int64_t> ValuesB;
};

class ExactValueCollector
    : public clang::RecursiveASTVisitor<ExactValueCollector> {
public:
  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    clang::BinaryOperatorKind Op = BO->getOpcode();
    if (Op != clang::BO_Add && Op != clang::BO_Sub && Op != clang::BO_Mul)
      return true;

    const clang::ParmVarDecl *ParamA = nullptr;
    const clang::ParmVarDecl *ParamB = nullptr;
    const clang::EnumDecl *EnumA = enumOperand(BO->getLHS(), ParamA);
    const clang::EnumDecl *EnumB = enumOperand(BO->getRHS(), ParamB);
    if (!EnumA || !EnumB || EnumA != EnumB)
      return true;

    Sites.push_back({BO, declaredEnumeratorValues(*EnumA),
                     declaredEnumeratorValues(*EnumB)});
    return true;
  }

  std::vector<ExactValueSite> Sites;
};

} // namespace

void checkExactValueArithmetic(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  ExactValueCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const ExactValueSite &Found : Collector.Sites) {
    std::optional<SignedWindow> Hull = pointwiseHull(
        Found.ValuesA, Found.ValuesB, Found.Site->getOpcode());
    if (!Hull) {
      Report(Found.Site->getBeginLoc(),
             "undetermined: exact-value-arithmetic-precision-not-derived "
             "(the pointwise result set overflows int64's own "
             "exact-endpoint encoding)");
      continue;
    }
    recordRefinedWindow(Found.Site->getSourceRange(), *Hull,
                        Found.Site->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
