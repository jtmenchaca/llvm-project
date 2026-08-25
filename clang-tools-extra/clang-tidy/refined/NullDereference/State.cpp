#include "NullDereference/State.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"

namespace clang::tidy::refined {
namespace null_dereference {

bool isRawPointerVar(const clang::ValueDecl *Var) {
  clang::QualType T = Var->getType().getCanonicalType();
  return T->isPointerType() && !T->isMemberPointerType();
}

const clang::ValueDecl *pointerVar(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E);
  if (!Ref)
    return nullptr;
  const auto *Var = clang::dyn_cast<clang::ValueDecl>(Ref->getDecl());
  if (!Var || !isRawPointerVar(Var))
    return nullptr;
  return Var;
}

bool isNullPointerConstantExpr(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (clang::isa<clang::CXXNullPtrLiteralExpr>(E))
    return true;
  if (clang::isa<clang::GNUNullExpr>(E))
    return true;
  if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E))
    return IL->getValue() == 0;
  return false;
}

bool isArrayDecayParam(const clang::ValueDecl *Var) {
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Var);
  return Param && Param->getOriginalType()->isArrayType();
}

bool isArgvParam(const clang::ValueDecl *Var) {
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Var);
  if (!Param || Param->getName() != "argv")
    return false;
  clang::QualType T = Param->getType().getCanonicalType();
  if (T->isPointerType() && T->getPointeeType()->isPointerType())
    return T->getPointeeType()->getPointeeType()->isCharType();
  return false;
}

const clang::ValueDecl *addressOfTargetVar(const clang::Expr *E) {
  const auto *UO =
      clang::dyn_cast<clang::UnaryOperator>(E->IgnoreParenImpCasts());
  if (!UO || UO->getOpcode() != clang::UO_AddrOf)
    return nullptr;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      UO->getSubExpr()->IgnoreParenImpCasts());
  return Ref ? Ref->getDecl() : nullptr;
}

bool isEverAssignedInnerBlockAddress(const clang::CompoundStmt &Body,
                                     const clang::ValueDecl &Var) {
  for (const clang::Stmt *S : Body.body()) {
    const auto *Inner = clang::dyn_cast<clang::CompoundStmt>(S);
    if (!Inner)
      continue;
    for (const clang::Stmt *InnerS : Inner->body()) {
      const auto *Expr = clang::dyn_cast<clang::Expr>(InnerS);
      if (!Expr)
        continue;
      const auto *BO = clang::dyn_cast<clang::BinaryOperator>(
          Expr->IgnoreParenImpCasts());
      if (!BO || BO->getOpcode() != clang::BO_Assign)
        continue;
      if (pointerVar(BO->getLHS()) != &Var)
        continue;
      const clang::ValueDecl *Target = addressOfTargetVar(BO->getRHS());
      if (!Target)
        continue;
      const auto *TargetVar = clang::dyn_cast<clang::VarDecl>(Target);
      if (!TargetVar || !TargetVar->isLocalVarDecl())
        continue;
      for (const clang::Stmt *DeclS : Inner->body())
        if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(DeclS))
          for (const clang::Decl *D : DS->decls())
            if (D == TargetVar)
              return true;
    }
  }
  return false;
}

std::optional<bool> arrayDecayOffsetInBounds(const clang::Expr *E) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(E);
  if (!Bin || Bin->getOpcode() != clang::BO_Add)
    return std::nullopt;
  const clang::Expr *ArrSide = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *OffsetSide = Bin->getRHS()->IgnoreParenImpCasts();
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(ArrSide);
  if (!Ref) {
    // `k + arr` (addition commutes at the source level) — try the
    // mirrored operand order.
    std::swap(ArrSide, OffsetSide);
    Ref = clang::dyn_cast<clang::DeclRefExpr>(ArrSide);
  }
  if (!Ref)
    return std::nullopt;
  const auto *Param = clang::dyn_cast<clang::ParmVarDecl>(Ref->getDecl());
  if (!Param || !isArrayDecayParam(Param))
    return std::nullopt;
  const auto *ArrayType = clang::dyn_cast<clang::ConstantArrayType>(
      Param->getOriginalType().getCanonicalType());
  if (!ArrayType)
    return std::nullopt;
  const auto *OffsetLiteral = clang::dyn_cast<clang::IntegerLiteral>(OffsetSide);
  if (!OffsetLiteral)
    return std::nullopt;
  // The literal's APInt and the array size's APInt carry different
  // bit widths (the literal its own type's, the size 64), and APInt
  // comparison asserts on mismatched widths — compare through plain
  // 64-bit values instead, declining the (unreachable for these
  // types) wider-than-64-bit case.
  const llvm::APInt &Offset = OffsetLiteral->getValue();
  const llvm::APInt &Size = ArrayType->getSize();
  if (Offset.getActiveBits() > 64 || Size.getActiveBits() > 64)
    return std::nullopt;
  return Offset.getZExtValue() < Size.getZExtValue();
}

bool isNonNullConstructorExpr(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(E))
    return Unary->getOpcode() == clang::UO_AddrOf;
  if (clang::isa<clang::CXXNewExpr>(E))
    return true;
  return arrayDecayOffsetInBounds(E) == true;
}

NullState stateOfInitializer(const clang::Expr *RHS) {
  if (isNullPointerConstantExpr(RHS))
    return NullState::Null;
  if (isNonNullConstructorExpr(RHS))
    return NullState::NonNull;
  return NullState::Unknown;
}

NullState localVarNullStateAtUse(const clang::CompoundStmt &Body,
                                 const clang::VarDecl &Var,
                                 clang::SourceLocation UseLoc,
                                 clang::SourceManager &SM) {
  NullState State = Var.hasInit() ? stateOfInitializer(Var.getInit())
                                   : NullState::Unknown;

  for (const clang::Stmt *S : Body.body()) {
    if (!SM.isBeforeInTranslationUnit(S->getBeginLoc(), UseLoc))
      continue;
    const auto *E = clang::dyn_cast<clang::Expr>(S);
    if (!E)
      continue;
    const auto *BinOp = clang::dyn_cast<clang::BinaryOperator>(
        E->IgnoreParenImpCasts());
    if (!BinOp || BinOp->getOpcode() != clang::BO_Assign)
      continue;
    if (pointerVar(BinOp->getLHS()) != &Var)
      continue;
    State = stateOfInitializer(BinOp->getRHS());
  }
  return State;
}

} // namespace null_dereference
} // namespace clang::tidy::refined
