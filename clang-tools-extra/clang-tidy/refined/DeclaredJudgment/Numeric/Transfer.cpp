#include "DeclaredJudgment/Numeric/Transfer.h"
#include "DeclaredJudgment/Numeric/Boolean.h"
#include "DeclaredJudgment/Numeric/TransferArms.h"
#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "DeclaredJudgment/FlowFacts/GuardNaming.h"
#include "DeclaredJudgment/FlowFacts/LoopWindows.h"
#include "DeclaredJudgment/FlowFacts/SingleAssignment.h"
#include "DeclNames.h"
#include "IntegralCongruence.h"
#include "StringMethodWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/Casting.h"
#include <functional>
#include <optional>
#include <utility>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

TransferredImage computeTransferred(clang::ASTContext &Context,
                                    const ConstructionSite &Site,
                                    const clang::Expr *Root) {
  std::function<TransferredImage(const clang::Expr *)> compute;
  // Declared ahead of operandWindow so the boolean arm can hand its own
  // integer-operand sub-question (a `!x` over an int, [conv.bool]) back
  // to the full ladder without a forward reference.
  OperandWindowFn operandWindow;
  OperandWindowFn readOperand = [&](const clang::Expr *Operand)
      -> std::optional<SignedWindow> {
    Operand = Operand->IgnoreParenImpCasts();
    if (std::optional<int64_t> Literal = integerLiteralValue(Operand))
      return SignedWindow{*Literal, *Literal, std::vector<int64_t>{*Literal}};
    // A BOOL operand carries the {0} / {1} / {0, 1} set [conv.prom]/6
    // gives it. Read before the local/parameter arms below: those key on
    // signedIntegerWindow, which declines bool by name, so a bool local
    // and a bool parameter both answered nothing here and every operator
    // over them went undetermined.
    if (isBooleanValued(Operand))
      if (std::optional<SignedWindow> Boolean =
              booleanWindow(Context, Site, Operand, operandWindow))
        return Boolean;
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Operand))
      if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
        if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var) &&
            Site.Body) {
          if (std::optional<SignedWindow> Direct = localVarWindowAtUse(
                  Context, *Site.Body, *Var, Operand->getBeginLoc()))
            return Direct;
          if (Var->hasInit() && isSingleAssignmentLocal(*Var, *Site.Body) &&
              !localNamedInAnyCondition(*Var, Site.EnclosingConditions) &&
              compute)
            return compute(Var->getInit()->IgnoreParenImpCasts()).Window;
          return std::nullopt;
        }
    return flowingWindow(Context, Operand, Site.EnclosingConditions,
                         Site.EnclosingCaseArms, Site.Body);
  };
  operandWindow = readOperand;

  compute = [&](const clang::Expr *R) -> TransferredImage {
    TransferredImage Out;
    // A BOOL-VALUED root — `!b`, `a && b`, `true != f`, a bare bool
    // name — carries the two-point set [conv.prom]/6 names, before any
    // integer arm below is consulted. The integer arms peel implicit
    // casts, so a bool under an IntegralCast would otherwise reach them
    // as a shape none of them reads.
    //
    // Read through the WRITTEN casts as well as the implicit ones:
    // `static_cast<int>(!b)` is a CXXStaticCastExpr whose own type is
    // int, which IgnoreParenImpCasts leaves in place, so the bool
    // underneath is invisible to every arm that peels implicit casts
    // only. The cast itself needs no reduction here — a bool's two
    // values, 0 and 1, are representable in every integer destination
    // and in binary64 alike, so the set crosses unchanged.
    if (isBooleanValued(R->IgnoreParenCasts())) {
      Out.Window =
          booleanWindow(Context, Site, R->IgnoreParenCasts(), operandWindow);
      if (Out.Window)
        return Out;
    }
    if (const auto *Call =
            clang::dyn_cast<clang::CallExpr>(R->IgnoreParenImpCasts())) {
      Out = transferCall(Context, Site, Call, operandWindow);
      if (Out.Window)
        return Out;
    }
    if (const auto *Ternary = clang::dyn_cast<clang::ConditionalOperator>(
            R->IgnoreParenImpCasts())) {
      Out.Window = transferTernary(Context, Site, Ternary, operandWindow);
      if (Out.Window)
        return Out;
    }
    if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(
            R->IgnoreParenImpCasts())) {
      Out.Window = transferValueOr(Context, Site, Member);
      if (Out.Window)
        return Out;
    }
    if (const auto *Neg =
            clang::dyn_cast<clang::UnaryOperator>(R->IgnoreParens())) {
      Out.Window = transferUnaryMinus(Neg, operandWindow);
      if (Out.Window)
        return Out;
    }
    if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
            R->IgnoreParenImpCasts())) {
      Out.Window = transferBinary(Context, Site, Bin, operandWindow);
      if (Out.Window)
        return Out;
    }
    Out.Window = transferSubscript(R, operandWindow);
    if (Out.Window)
      return Out;
    // `s.size()` / the find family on a std::string receiver
    // ([string.capacity], [string.find]): StringMethodWindows.h's own
    // stringMethodResultWindow, which already answers both the
    // literal-receiver case (an exact length or an exact found index)
    // and the unknown-receiver case (size_type's own non-negative
    // range; a find's own position-or-npos range).
    //
    // Read through IgnoreParenCasts rather than IgnoreParenImpCasts:
    // a size_type result reaches an int32_t/double declared position
    // through a written `static_cast`, which is a CXXStaticCastExpr —
    // an EXPLICIT cast IgnoreParenImpCasts leaves in place, so the
    // arms above never see the member call underneath it. This is the
    // same read transferStringByte takes just below, for the same
    // reason its own comment states. The explicit cast's own value is
    // the operand's value here: every recognized result is a
    // size_type, and both destinations (int32_t via [conv.integral],
    // double via [conv.fpint]'s inverse) carry these magnitudes
    // unchanged, so the window crosses the cast as it stands.
    if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
            R->IgnoreParenCasts())) {
      // A `.size()` receiver a counted loop appended one literal to is
      // fully known: the loop's own trip count times the literal's byte
      // count, enumerated to the exact scatter. Read BEFORE
      // stringMethodResultWindow, whose non-literal-receiver arm answers
      // size_type's whole non-negative range for exactly this receiver —
      // a true statement, but a hull where the construction owes its
      // set, so it would swallow the tighter answer if consulted first.
      if (Site.Body) {
        const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
        if (Method && simpleName(Method) == "size" &&
            MemberCall->getNumArgs() == 0) {
          if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                  MemberCall->getImplicitObjectArgument()
                      ->IgnoreParenImpCasts())) {
            if (const auto *Receiver =
                    clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
              if (Receiver->isLocalVarDecl()) {
                Out.Window = appendLoopStringLengthAt(
                    Context, *Site.Body, *Receiver,
                    MemberCall->getBeginLoc(), Site.EnclosingConditions,
                    Site.EnclosingCaseArms);
                if (Out.Window)
                  return Out;
              }
            }
          }
        }
      }
      Out.Window = stringMethodResultWindow(MemberCall);
      if (Out.Window)
        return Out;
    }
    Out.Window = transferStringByte(Context, Site, R, operandWindow);
    if (Out.Window)
      return Out;

    // A bare NAME as the whole flowing value, read through any written
    // cast. Measured (`pnpm cpp:ast:dump ... A3.xfer.length.cpp`,
    // size_outside and emoji_size_outside): `static_cast<int32_t>(n)`
    // and `static_cast<double>(n)` arrive as CXXStaticCastExpr over a
    // DeclRefExpr naming a local, and an EXPLICIT cast is left in place
    // by IgnoreParenImpCasts — so every arm above, each of which peels
    // only implicit casts, looks straight past the name underneath and
    // this ladder answered nothing for a value that is simply a local.
    // operandWindow already reads exactly this shape (a local's window
    // at the use, then its single-assignment initializer through this
    // same ladder); it was reachable only as an OPERAND of one of the
    // arms above, never as the root.
    //
    // The written cast is not crossed for free. An explicit cast to an
    // INTEGER type applies [conv.integral] p3 — "the result is the
    // unique value of the destination type that is congruent to the
    // source integer modulo 2^N" (specifications/cpp/source/
    // expressions.tex lines 1013-1018) — so the name's own window is
    // read THROUGH that conversion, not carried past it. When the
    // window already fits the destination the conversion is the
    // identity and the window crosses unchanged, which is the shape
    // every widening `static_cast<int32_t>(n)` in the corpus takes; a
    // narrowing one (`static_cast<uint8_t>(300)`) reduces, giving the
    // clause's own unique value {44}. A cast to a NON-integer
    // destination (the `static_cast<double>(n)` this arm also serves)
    // carries the operand's magnitudes unchanged, [conv.fpint]'s
    // inverse, and needs no reduction.
    if (const auto *Ref =
            clang::dyn_cast<clang::DeclRefExpr>(R->IgnoreParenCasts())) {
      if (clang::isa<clang::VarDecl>(Ref->getDecl())) {
        Out.Window = operandWindow(Ref);
        if (Out.Window) {
          // The written casts, collected outermost-first while peeling
          // and then applied in reverse — the INNERMOST conversion
          // happens first, and a two-cast spelling like
          // `static_cast<int32_t>(static_cast<unsigned>(d))` reduces in
          // that order or reports a different set than the program
          // computes.
          std::vector<clang::QualType> Destinations;
          for (const clang::Expr *Layer = R->IgnoreParens();
               const auto *Cast =
                   clang::dyn_cast<clang::ExplicitCastExpr>(Layer);
               Layer = Cast->getSubExpr()->IgnoreParens())
            Destinations.push_back(Cast->getType());
          for (auto Dest = Destinations.rbegin(); Dest != Destinations.rend();
               ++Dest) {
            if (!(*Dest)->isIntegerType() || (*Dest)->isBooleanType())
              continue;
            std::optional<SignedWindow> Converted =
                integralConversionWindow(Context, *Out.Window, *Dest);
            if (!Converted)
              return TransferredImage{};
            Out.Window = Converted;
          }
        }
      }
    }
    return Out;
  };

  return compute(Root);
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
