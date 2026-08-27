#include "DeclaredJudgment/FlowFacts/DurationCount.h"
#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclNames.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// The `std::chrono::duration<Rep, Period>` specialization a type IS, or
/// nullptr. Every duration alias (milliseconds, seconds, minutes) is
/// that one template ([time.syn]'s own synopsis declares them as alias
/// templates over it), so the canonical type resolves straight through
/// the alias to the specialization.
///
/// The record's OWN name is what decides it, never the printed
/// spelling: a `time_point<Clock, Duration>` prints its own Duration
/// argument inside its spelling, so a substring test for "duration<"
/// admitted every time_point and then handed back the TIME_POINT's
/// specialization — whose first template argument is the Clock, not a
/// Rep — for the caller to read a count window off.
const clang::ClassTemplateSpecializationDecl *
durationSpecialization(clang::QualType T) {
  clang::QualType Canonical =
      T.getCanonicalType().getNonReferenceType().getUnqualifiedType();
  const clang::CXXRecordDecl *Record = Canonical->getAsCXXRecordDecl();
  if (!Record || Record->getName() != "duration")
    return nullptr;
  return clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
}

/// True when Named is assigned, incremented, or passed by non-const
/// reference anywhere in Body. A duration written between the guard and
/// the use is a different value at the two reads, and the guard carries
/// nothing across — read over the WHOLE body rather than between two
/// points, which is the conservative reading (a write anywhere withholds
/// the window rather than risking a stale one).
bool isWrittenIn(const clang::Stmt *S, const clang::ValueDecl *Named) {
  if (!S)
    return false;
  if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S))
    if (Assign->isAssignmentOp() &&
        namedValue(Assign->getLHS()) == Named)
      return true;
  if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(S))
    if (Unary->isIncrementDecrementOp() &&
        namedValue(Unary->getSubExpr()) == Named)
      return true;
  if (const auto *OpCall = clang::dyn_cast<clang::CXXOperatorCallExpr>(S)) {
    clang::OverloadedOperatorKind Op = OpCall->getOperator();
    bool Writes = Op == clang::OO_Equal || Op == clang::OO_PlusEqual ||
                  Op == clang::OO_MinusEqual || Op == clang::OO_StarEqual ||
                  Op == clang::OO_SlashEqual || Op == clang::OO_PercentEqual ||
                  Op == clang::OO_PlusPlus || Op == clang::OO_MinusMinus;
    if (Writes && OpCall->getNumArgs() >= 1 &&
        namedValue(OpCall->getArg(0)) == Named)
      return true;
  }
  // A call taking the duration by non-const reference can rewrite it.
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
    if (const clang::FunctionDecl *Callee = Call->getDirectCallee()) {
      unsigned Count = std::min<unsigned>(Call->getNumArgs(),
                                          Callee->getNumParams());
      for (unsigned I = 0; I < Count; ++I) {
        clang::QualType ParamType = Callee->getParamDecl(I)->getType();
        if (!ParamType->isLValueReferenceType())
          continue;
        if (ParamType->getPointeeType().isConstQualified())
          continue;
        if (namedValue(Call->getArg(I)) == Named)
          return true;
      }
    }
  }
  for (const clang::Stmt *Child : S->children())
    if (isWrittenIn(Child, Named))
      return true;
  return false;
}

/// True when E is `Duration.count()` for the SAME named duration.
bool isSameCountRead(const clang::Expr *E, const clang::ValueDecl *Duration) {
  return Duration && durationCountTarget(E) == Duration;
}

} // namespace

const clang::ValueDecl *durationCountTarget(const clang::Expr *E) {
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      peelReadWrappersAndCasts(E));
  if (!Call || Call->getNumArgs() != 0)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "count")
    return nullptr;
  const clang::Expr *Receiver = Call->getImplicitObjectArgument();
  if (!durationSpecialization(Receiver->getType()))
    return nullptr;
  return namedValue(Receiver);
}

std::optional<SignedWindow>
durationCountWindow(clang::ASTContext &Context,
                    const clang::ValueDecl *Duration,
                    const std::vector<GuardFact> &EnclosingConditions,
                    const clang::CompoundStmt *Body) {
  if (!Duration)
    return std::nullopt;

  // The count's own seed is Rep's full range — [time.duration.general]
  // stores the count in Rep, and [time.duration.observer] returns
  // exactly that stored value, so an unguarded count is every value Rep
  // holds. Read off the specialization's FIRST template argument through
  // the one signedIntegerWindow the rest of the tree reads any integer
  // type's window with.
  const clang::ClassTemplateSpecializationDecl *Specialization =
      durationSpecialization(Duration->getType());
  if (!Specialization || Specialization->getTemplateArgs().size() < 1 ||
      Specialization->getTemplateArgs()[0].getKind() !=
          clang::TemplateArgument::Type)
    return std::nullopt;
  std::optional<SignedWindow> Window = signedIntegerWindow(
      Context, Specialization->getTemplateArgs()[0].getAsType());
  if (!Window)
    return std::nullopt;

  // A written receiver makes the guard's read and this one two different
  // values. Withhold rather than carry a stale bound across.
  if (Body && isWrittenIn(Body, Duration))
    return std::nullopt;

  foldGuards(EnclosingConditions,
             [&](const clang::Expr *E) {
               return isSameCountRead(E, Duration);
             },
             *Window);
  return Window;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
