#include "DeclaredJudgment/Numeric/TransferArms.h"
#include "DeclaredJudgment/FlowFacts/FunctionIdentity.h"
#include "CallResultWindow.h"
#include "clang/AST/Expr.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cmath>
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {

TransferredImage transferCall(clang::ASTContext &Context,
                              const ConstructionSite &Site,
                              const clang::CallExpr *Call,
                              const OperandWindowFn &operandWindow) {
  TransferredImage Out;
  Out.Window = declaredValidatorReturnWindow(Context, Call);
  if (Out.Window)
    return Out;

  if (const clang::FunctionDecl *Callee = Call->getDirectCallee()) {
    std::string CalleeName = Callee->getQualifiedNameAsString();
    if ((CalleeName == "std::abs" || CalleeName == "abs" ||
         CalleeName == "std::labs") &&
        Call->getNumArgs() == 1) {
      if (std::optional<SignedWindow> Operand =
              operandWindow(Call->getArg(0))) {
        int64_t HiMagnitude =
            std::max(std::llabs(Operand->Lo), std::llabs(Operand->Hi));
        int64_t LoMagnitude =
            (Operand->Lo <= 0 && Operand->Hi >= 0)
                ? 0
                : std::min(std::llabs(Operand->Lo), std::llabs(Operand->Hi));
        Out.Window = SignedWindow{LoMagnitude, HiMagnitude};
        return Out;
      }
    }
  }

  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  std::string CalleeName = Callee ? Callee->getQualifiedNameAsString() : "";
  if ((CalleeName == "std::max" || CalleeName == "std::min") &&
      Call->getNumArgs() == 2) {
    std::optional<SignedWindow> A = operandWindow(Call->getArg(0));
    std::optional<SignedWindow> B = operandWindow(Call->getArg(1));
    if (A && B) {
      if (CalleeName == "std::max")
        Out.Window =
            SignedWindow{std::max(A->Lo, B->Lo), std::max(A->Hi, B->Hi)};
      else
        Out.Window =
            SignedWindow{std::min(A->Lo, B->Lo), std::min(A->Hi, B->Hi)};
      return Out;
    }
  } else if (CalleeName == "std::clamp" && Call->getNumArgs() == 3) {
    std::optional<int64_t> Lo =
        integerLiteralValue(Call->getArg(1)->IgnoreParenImpCasts());
    std::optional<int64_t> Hi =
        integerLiteralValue(Call->getArg(2)->IgnoreParenImpCasts());
    if (Lo && Hi && *Lo <= *Hi) {
      SignedWindow Clamped{*Lo, *Hi};
      if (std::optional<SignedWindow> V = operandWindow(Call->getArg(0))) {
        Clamped.Lo = std::clamp(V->Lo, *Lo, *Hi);
        Clamped.Hi = std::clamp(V->Hi, *Lo, *Hi);
      }
      Out.Window = Clamped;
      return Out;
    }
  }

  if (const clang::FunctionDecl *DirectCallee = Call->getDirectCallee()) {
    Out.Window =
        callResultWindowThroughCallee(Context, DirectCallee, Call, operandWindow);
    if (Out.Window)
      return Out;
  }

  const clang::Expr *CalleeExpr = Call->getCallee()->IgnoreParenImpCasts();
  if (const auto *CalleeRef = clang::dyn_cast<clang::DeclRefExpr>(CalleeExpr)) {
    if (const clang::FunctionDecl *Identified = guardedFunctionIdentity(
            CalleeRef->getDecl(), Site.EnclosingConditions)) {
      Out.Window =
          callResultWindowThroughCallee(Context, Identified, Call, operandWindow);
      if (Out.Window)
        return Out;
    }
    // No dominating identity guard — a function-pointer local whose own
    // initializer fixes the identity for its lifetime answers the same
    // body ([conv.func]); A10.sink.ret's `int32_t (*f)(int32_t) =
    // identity;` is that shape.
    if (const clang::FunctionDecl *Initialized =
            initializedFunctionIdentity(CalleeRef->getDecl(), Site.Body)) {
      Out.Window =
          callResultWindowThroughCallee(Context, Initialized, Call, operandWindow);
      if (Out.Window)
        return Out;
    }
  }

  if (std::optional<BodilessReturnWindow> Bodiless =
          bodilessDeclaredReturnWindow(Context, Call)) {
    Out.Window = Bodiless->Window;
    Out.TypeName = Bodiless->TypeName;
  }
  return Out;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
