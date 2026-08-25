//
// Private Interfaces for Transfer.cpp's arm Modules — not for Numeric
// consumers; include Transfer.h instead.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRANSFERARMS_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_NUMERIC_TRANSFERARMS_H

#include "DeclaredJudgment/Numeric/Transfer.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"

namespace clang::tidy::refined {
namespace declared_judgment {

TransferredImage transferCall(clang::ASTContext &Context,
                              const ConstructionSite &Site,
                              const clang::CallExpr *Call,
                              const OperandWindowFn &operandWindow);

std::optional<SignedWindow>
transferTernary(clang::ASTContext &Context, const ConstructionSite &Site,
                const clang::ConditionalOperator *Ternary,
                const OperandWindowFn &operandWindow);

std::optional<SignedWindow>
transferValueOr(clang::ASTContext &Context, const ConstructionSite &Site,
                const clang::CXXMemberCallExpr *Member);

std::optional<SignedWindow>
transferUnaryMinus(const clang::UnaryOperator *Neg,
                   const OperandWindowFn &operandWindow);

std::optional<SignedWindow>
transferBinary(clang::ASTContext &Context, const ConstructionSite &Site,
               const clang::BinaryOperator *Bin,
               const OperandWindowFn &operandWindow);

std::optional<SignedWindow>
transferSubscript(const clang::Expr *Root,
                  const OperandWindowFn &operandWindow);

std::optional<SignedWindow>
transferStringByte(clang::ASTContext &Context, const ConstructionSite &Site,
                   const clang::Expr *Root,
                   const OperandWindowFn &operandWindow);

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
