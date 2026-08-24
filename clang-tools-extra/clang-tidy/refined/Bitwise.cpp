//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "Bitwise.h"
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
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when T (canonical) is a fixed-width UNSIGNED integer type whose
/// width fits inside 63 bits — one bit short of int64_t's own 64-bit
/// range, so [0, 2^Width - 1] stays exactly representable as a
/// SignedWindow's int64 Hi with no wraparound (uint64_t's own top value
/// would overflow int64_t's positive range at Width==64). Width is
/// written out on a match.
bool isNarrowUnsignedInteger(clang::ASTContext &Context, clang::QualType T,
                             unsigned &Width) {
  T = T.getCanonicalType();
  if (!T->isIntegerType() || T->isBooleanType() ||
      !T->isUnsignedIntegerType())
    return false;
  Width = Context.getIntWidth(T);
  return Width != 0 && Width < 64;
}

/// Peels casts/parens down to a DeclRefExpr naming a fixed-width
/// unsigned integer ParmVarDecl, with that parameter's own type
/// window [0, 2^Width - 1] — the operand shape this unit reads.
const clang::ParmVarDecl *unsignedParam(clang::ASTContext &Context,
                                        const clang::Expr *E,
                                        int64_t &Hi) {
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
  if (!Ref)
    return nullptr;
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
  if (!Param)
    return nullptr;
  unsigned Width = 0;
  if (!isNarrowUnsignedInteger(Context, Param->getType(), Width))
    return nullptr;
  Hi = (int64_t(1) << Width) - 1;
  return Param;
}

/// The smallest value 2^k - 1 that is >= V — "one past the highest bit
/// either operand's own Hi could ever set," the OR/XOR enclosure this
/// file's own doc comment derives. V is always >= 0 here (both
/// operands are unsigned windows), so this terminates within Width+1
/// iterations at most.
int64_t nextPow2MinusOne(int64_t V) {
  int64_t Bound = 0;
  while (Bound < V)
    Bound = (Bound << 1) | 1;
  return Bound;
}

struct BitwiseSite {
  const clang::BinaryOperator *Site;
  int64_t HiA;
  int64_t HiB;
};

class BitwiseCollector : public clang::RecursiveASTVisitor<BitwiseCollector> {
public:
  explicit BitwiseCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    clang::BinaryOperatorKind Op = BO->getOpcode();
    if (Op != clang::BO_And && Op != clang::BO_Or && Op != clang::BO_Xor)
      return true;

    int64_t HiA = 0, HiB = 0;
    if (!unsignedParam(Context, BO->getLHS(), HiA) ||
        !unsignedParam(Context, BO->getRHS(), HiB))
      return true;

    Sites.push_back({BO, HiA, HiB});
    return true;
  }

  std::vector<BitwiseSite> Sites;

private:
  clang::ASTContext &Context;
};

} // namespace

void checkBitwiseWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  BitwiseCollector Collector(Function->getASTContext());
  Collector.TraverseStmt(Function->getBody());

  for (const BitwiseSite &Found : Collector.Sites) {
    int64_t Hi;
    switch (Found.Site->getOpcode()) {
    case clang::BO_And:
      // AND: every result bit needs BOTH operand bits set, so the
      // result can never exceed the smaller operand's own bound.
      Hi = std::min(Found.HiA, Found.HiB);
      break;
    case clang::BO_Or:
    case clang::BO_Xor:
      // OR/XOR: the result's highest reachable bit is bounded by the
      // smallest power-of-two-minus-one exceeding both operands' own
      // bounds.
      Hi = nextPow2MinusOne(std::max(Found.HiA, Found.HiB));
      break;
    default:
      continue;
    }
    recordRefinedWindow(Found.Site->getSourceRange(), SignedWindow{0, Hi},
                        Found.Site->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
