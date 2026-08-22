//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>

namespace clang::tidy::refined {

std::optional<SignedWindow> signedIntegerWindow(clang::ASTContext &Context,
                                                 clang::QualType T) {
  T = T.getCanonicalType();
  if (!T->isIntegerType() || T->isBooleanType() || !T->isSignedIntegerType())
    return std::nullopt;

  unsigned Width = Context.getIntWidth(T);
  if (Width == 0 || Width > 64)
    return std::nullopt;

  int64_t Hi = Width == 64 ? INT64_MAX : (int64_t(1) << (Width - 1)) - 1;
  int64_t Lo = Width == 64 ? INT64_MIN : -(int64_t(1) << (Width - 1));
  return SignedWindow{Lo, Hi};
}

const clang::ParmVarDecl *signedParam(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  return clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
}

std::optional<int64_t> integerLiteralValue(const clang::Expr *E) {
  const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E->IgnoreParenImpCasts());
  if (!IL)
    return std::nullopt;
  return IL->getValue().getSExtValue();
}

bool applyComparisonBound(const clang::Expr *Cond,
                          const clang::ParmVarDecl *Param,
                          SignedWindow &Window) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;

  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();

  // Normalize to `param <op> literal` — the mirrored spelling states
  // the same bound with the comparison reversed.
  std::optional<int64_t> Bound;
  if (signedParam(LHS) == Param) {
    Bound = integerLiteralValue(RHS);
  } else if (signedParam(RHS) == Param) {
    Bound = integerLiteralValue(LHS);
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  if (!Bound)
    return false;

  switch (Op) {
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Bound + 1);
    return true;
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Bound);
    return true;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Bound - 1);
    return true;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Bound);
    return true;
  default:
    return false;
  }
}

bool narrowWindowByCondition(const clang::Expr *Cond,
                             const clang::ParmVarDecl *Param,
                             SignedWindow &Window) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    bool Left = narrowWindowByCondition(Bin->getLHS(), Param, Window);
    bool Right = narrowWindowByCondition(Bin->getRHS(), Param, Window);
    return Left || Right;
  }
  return applyComparisonBound(Cond, Param, Window);
}

std::string windowWire(int64_t Lo, int64_t Hi) {
  std::string Wire;
  Wire += R"({"forms":[)";
  Wire += R"({"form":"atLeast","a":{"num":)" + std::to_string(Lo) + R"(,"exp":0}},)";
  Wire += R"({"form":"atMost","a":{"num":)" + std::to_string(Hi) + R"(,"exp":0}},)";
  Wire += R"({"form":"integer"}]})";
  return Wire;
}

std::string oneOfWire(int64_t Value) {
  return oneOfWire(std::vector<int64_t>{Value});
}

std::string oneOfWire(const std::vector<int64_t> &Values) {
  std::string Wire;
  Wire += R"({"forms":[{"form":"oneOf","w":[)";
  for (std::size_t I = 0; I < Values.size(); ++I) {
    if (I != 0)
      Wire += ",";
    Wire += R"({"num":)" + std::to_string(Values[I]) + R"(,"exp":0})";
  }
  Wire += "]}]}";
  return Wire;
}

std::string windowMinusOneOfWire(int64_t Lo, int64_t Hi,
                                  const std::vector<int64_t> &Values) {
  std::string Wire;
  Wire += R"({"forms":[{"form":"difference","A":)";
  Wire += windowWire(Lo, Hi);
  Wire += R"(,"B":)";
  Wire += oneOfWire(Values);
  Wire += "}]}";
  return Wire;
}

} // namespace clang::tidy::refined
