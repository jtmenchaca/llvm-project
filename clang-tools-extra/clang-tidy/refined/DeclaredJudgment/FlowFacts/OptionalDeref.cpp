#include "DeclaredJudgment/FlowFacts/OptionalDeref.h"
#include "DeclaredRefinement.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <functional>
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {

bool isOptionalRecordType(clang::QualType QT) {
  const clang::CXXRecordDecl *Record = QT.getCanonicalType()
                                           .getNonReferenceType()
                                           ->getAsCXXRecordDecl();
  return Record && Record->getQualifiedNameAsString() == "std::optional";
}

namespace {

bool isDerefOfOptional(const clang::Expr *E, const clang::ValueDecl *Opt) {
  return optionalDerefTarget(E) == Opt;
}

/// Peels the wrappers a class-typed read arrives under: parens and
/// implicit casts, plus ExprWithCleanups and MaterializeTemporaryExpr,
/// neither of which IgnoreParenImpCasts passes. Loops, since they nest.
const clang::Expr *peelReadWrappers(const clang::Expr *E) {
  for (;;) {
    const clang::Expr *Start = E;
    E = E->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E))
      E = Cleanups->getSubExpr();
    else if (const auto *Materialize =
                 clang::dyn_cast<clang::MaterializeTemporaryExpr>(E))
      E = Materialize->getSubExpr();
    if (E == Start)
      return E;
  }
}

bool applyDerefComparisonBound(const clang::Expr *Cond,
                               const clang::ValueDecl *Opt,
                               SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<int64_t> Literal;
  bool DerefOnLeft = false;
  if (isDerefOfOptional(Bin->getLHS(), Opt)) {
    Literal = integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    DerefOnLeft = true;
  } else if (isDerefOfOptional(Bin->getRHS(), Opt)) {
    Literal = integerLiteralValue(Bin->getLHS()->IgnoreParenImpCasts());
  }
  if (!Literal)
    return false;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  if (!DerefOnLeft) {
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  switch (Op) {
  case clang::BO_GE:
    Window.Lo = std::max(Window.Lo, *Literal);
    return true;
  case clang::BO_GT:
    Window.Lo = std::max(Window.Lo, *Literal + 1);
    return true;
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Literal);
    return true;
  case clang::BO_LT:
    Window.Hi = std::min(Window.Hi, *Literal - 1);
    return true;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Literal);
    Window.Hi = std::min(Window.Hi, *Literal);
    return true;
  default:
    return false;
  }
}

} // namespace

bool optionalGuardProvesPresent(const clang::Expr *Cond,
                                const clang::ValueDecl *Opt) {
  Cond = Cond->IgnoreParenImpCasts();
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Cond))
    if (Ref->getDecl() == Opt)
      return true;
  if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(Cond)) {
    const clang::CXXMethodDecl *Method = Member->getMethodDecl();
    if (Method) {
      const bool IsHasValue = Method->getNameAsString() == "has_value";
      const bool IsOperatorBool =
          clang::isa<clang::CXXConversionDecl>(Method) &&
          Method->getReturnType()->isBooleanType();
      if (IsHasValue || IsOperatorBool) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Member->getImplicitObjectArgument()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == Opt)
          return true;
      }
    }
  }
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Cond);
  if (Bin && Bin->getOpcode() == clang::BO_LAnd)
    return optionalGuardProvesPresent(Bin->getLHS(), Opt) ||
           optionalGuardProvesPresent(Bin->getRHS(), Opt);
  return false;
}

bool optionalPresenceNotEstablished(
    const clang::ValueDecl *Opt,
    const std::vector<GuardFact> &EnclosingConditions) {
  if (!Opt)
    return false;
  for (const GuardFact &Fact : EnclosingConditions) {
    // A TRUE fact proving presence directly — `opt`/`opt.has_value()`
    // (or an `&&` conjunct) held true.
    if (Fact.Truth && optionalGuardProvesPresent(Fact.Cond, Opt))
      return false;
    // A FALSE fact whose condition is presence's own negation —
    // `if (!opt.has_value()) {...} else { ...HERE... }` records
    // {!opt.has_value(), Truth=false} for the else-arm, and
    // [optional.observe]'s exact gate makes that arm's opt present the
    // same way a TRUE has_value() fact would.
    if (!Fact.Truth) {
      const auto *Not = clang::dyn_cast<clang::UnaryOperator>(
          Fact.Cond->IgnoreParenImpCasts());
      if (Not && Not->getOpcode() == clang::UO_LNot &&
          optionalGuardProvesPresent(Not->getSubExpr(), Opt))
        return false;
    }
    // The symmetric direction — a FALSE fact whose condition is
    // presence's own DIRECT gate proves ABSENCE, not presence
    // (`if (opt.has_value()) {...} else { ...HERE... }` records
    // {opt.has_value(), Truth=false}). Absence is still "not
    // established present," so this branch reports nothing; it exists
    // only so the reader is not mistaken for an omission.
  }
  return true;
}

const clang::ValueDecl *optionalDerefTarget(const clang::Expr *E) {
  // ExprWithCleanups / MaterializeTemporaryExpr wrap a class-typed
  // full-expression near-universally; IgnoreParenImpCasts does not pass
  // either, so a deref feeding a construction site arrives buried under
  // one when the peel stops at casts alone. Loop, since they nest.
  for (;;) {
    const clang::Expr *Start = E;
    E = E->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E))
      E = Cleanups->getSubExpr();
    else if (const auto *Materialize =
                 clang::dyn_cast<clang::MaterializeTemporaryExpr>(E))
      E = Materialize->getSubExpr();
    if (E == Start)
      break;
  }
  // `*opt` — an OVERLOADED operator*, so a CXXOperatorCallExpr, not the
  // UnaryOperator a raw pointer's `*p` is.
  if (const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(E)) {
    if (Call->getOperator() != clang::OO_Star || Call->getNumArgs() != 1)
      return nullptr;
    const clang::Expr *Receiver = Call->getArg(0);
    if (!isOptionalRecordType(Receiver->IgnoreParenImpCasts()->getType()))
      return nullptr;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        Receiver->IgnoreParenImpCasts());
    return Ref ? clang::dyn_cast<clang::ValueDecl>(Ref->getDecl()) : nullptr;
  }
  // `opt.value()` — [optional.observe] line 4514-4518 states it as
  // `has_value() ? val : throw bad_optional_access()`, so on the path
  // where it returns at all it names the SAME contained object `*opt`
  // does, and carries the same window.
  if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(E)) {
    const clang::CXXMethodDecl *Method = Member->getMethodDecl();
    if (!Method || Method->getNameAsString() != "value")
      return nullptr;
    const clang::Expr *Receiver = Member->getImplicitObjectArgument();
    if (!isOptionalRecordType(Receiver->IgnoreParenImpCasts()->getType()))
      return nullptr;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        Receiver->IgnoreParenImpCasts());
    return Ref ? clang::dyn_cast<clang::ValueDecl>(Ref->getDecl()) : nullptr;
  }
  return nullptr;
}

/// The type a std::optional<T> name contains — T. Read from the
/// SUGARED spelling first (`std::optional<Age>`'s own written argument,
/// which keeps the `Age` alias readDeclaredValidator recognizes) and
/// only then from the canonical specialization, since canonicalization
/// strips the alias down to the bare `rfl::Validator<...>` spelling.
static std::optional<clang::QualType>
containedTypeOf(const clang::ValueDecl *Opt) {
  clang::QualType Declared = Opt->getType().getNonReferenceType();
  if (const auto *Specialized =
          Declared->getAs<clang::TemplateSpecializationType>())
    if (Specialized->template_arguments().size() > 0 &&
        Specialized->template_arguments()[0].getKind() ==
            clang::TemplateArgument::Type)
      return Specialized->template_arguments()[0].getAsType();
  const auto *Specialization =
      clang::dyn_cast_or_null<clang::ClassTemplateSpecializationDecl>(
          Declared.getCanonicalType()->getAsCXXRecordDecl());
  if (!Specialization || Specialization->getTemplateArgs().size() == 0)
    return std::nullopt;
  const clang::TemplateArgument &Contained =
      Specialization->getTemplateArgs()[0];
  if (Contained.getKind() != clang::TemplateArgument::Type)
    return std::nullopt;
  return Contained.getAsType();
}

std::optional<SignedWindow>
optionalDerefWindow(clang::ASTContext &Context, const clang::ValueDecl *Opt,
                    const std::vector<GuardFact> &EnclosingConditions) {
  std::optional<clang::QualType> Contained = containedTypeOf(Opt);
  if (!Contained)
    return std::nullopt;
  clang::QualType ContainedType = *Contained;
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, ContainedType);
  if (!Window) {
    // The contained type may itself be a DECLARED refinement —
    // `std::optional<Age>` is the C++ spelling of an optional carrying
    // a refined set, and after a presence guard the contained value is
    // exactly that set. Read it the same way flowingWindow reads a
    // Validator-typed parameter.
    if (std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
            Context, ContainedType, Opt->getSourceRange()))
      if (!Declared->UnderlyingType.isNull() &&
          Declared->UnderlyingType->isIntegerType())
        Window = declaredNumericWindow(Context, Declared->UnderlyingType,
                                       Declared->Constraints);
  }
  if (!Window)
    return std::nullopt;
  std::function<void(const clang::Expr *)> Fold =
      [&](const clang::Expr *E) {
        const auto *B =
            clang::dyn_cast<clang::BinaryOperator>(E->IgnoreParenImpCasts());
        if (B && B->getOpcode() == clang::BO_LAnd) {
          Fold(B->getLHS());
          Fold(B->getRHS());
          return;
        }
        applyDerefComparisonBound(E, Opt, *Window);
      };
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth)
      Fold(Fact.Cond);
  return Window;
}

bool isProvablyEmptyOptionalLocal(const clang::ValueDecl *Var) {
  const auto *Local = clang::dyn_cast_or_null<clang::VarDecl>(Var);
  if (!Local || !Local->isLocalVarDecl() ||
      !isOptionalRecordType(Local->getType()))
    return false;
  if (!Local->hasInit())
    return false;
  const clang::Expr *Init = peelReadWrappers(Local->getInit());
  const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init);
  if (!Construct)
    return false;
  // ZERO arguments: optional()'s default constructor. ONE argument that
  // is std::nullopt: optional(nullopt_t). [optional.ctor] gives both
  // "*this does not contain a value".
  if (Construct->getNumArgs() == 0)
    return true;
  if (Construct->getNumArgs() != 1)
    return false;
  const clang::Expr *Arg = peelReadWrappers(Construct->getArg(0));
  // The nullopt_t argument is itself a copy construction of the global
  // std::nullopt constant; peel a single-argument copy-like construct.
  if (const auto *Copy = clang::dyn_cast<clang::CXXConstructExpr>(Arg))
    if (Copy->getNumArgs() == 1)
      Arg = peelReadWrappers(Copy->getArg(0));
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Arg);
  if (!Ref)
    return false;
  const auto *Nullopt = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  return Nullopt && Nullopt->getQualifiedNameAsString() == "std::nullopt";
}

OptionalArrowRead optionalArrowTarget(const clang::Expr *E) {
  for (;;) {
    const clang::Expr *Start = E;
    E = E->IgnoreParenImpCasts();
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E))
      E = Cleanups->getSubExpr();
    else if (const auto *Materialize =
                 clang::dyn_cast<clang::MaterializeTemporaryExpr>(E))
      E = Materialize->getSubExpr();
    if (E == Start)
      break;
  }
  const auto *Member = clang::dyn_cast<clang::MemberExpr>(E);
  if (!Member || !Member->isArrow())
    return {};
  const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(
      Member->getBase()->IgnoreParenImpCasts());
  if (!Call || Call->getOperator() != clang::OO_Arrow ||
      Call->getNumArgs() != 1)
    return {};
  // The receiver's own record is NOT restricted to std::optional. A
  // container iterator's `it->second` is the identical two-node shape —
  // a MemberExpr over the receiver's own operator->() call — measured on
  // e2e/membership/A5.seed.conversion's own map_find_inside. This reader
  // answers what values the MEMBER can hold, which is the member's own
  // declared type narrowed by guards naming the same read, and that is
  // the same fact for either receiver. Whether the receiver is safe to
  // dereference at all is a separate question, owned by
  // OptionalNarrowing.cpp for an optional and by NullDereference.cpp's
  // own not-end guard reading for an iterator.
  const clang::Expr *Receiver = Call->getArg(0)->IgnoreParenImpCasts();
  if (!Receiver->getType().getCanonicalType().getNonReferenceType()
           ->getAsCXXRecordDecl())
    return {};
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Receiver);
  if (!Ref)
    return {};
  return OptionalArrowRead{clang::dyn_cast<clang::ValueDecl>(Ref->getDecl()),
                           Member->getMemberDecl()};
}

namespace {

/// The CXXOperatorCallExpr(OO_Star) E peels to, over a NAMED class
/// receiver; nullptr otherwise.
const clang::CXXOperatorCallExpr *starCallOf(const clang::Expr *E) {
  const auto *Call =
      clang::dyn_cast<clang::CXXOperatorCallExpr>(peelReadWrappers(E));
  if (!Call || Call->getOperator() != clang::OO_Star ||
      Call->getNumArgs() != 1)
    return nullptr;
  const clang::Expr *Receiver = Call->getArg(0)->IgnoreParenImpCasts();
  if (!Receiver->getType().getCanonicalType().getNonReferenceType()
           ->getAsCXXRecordDecl())
    return nullptr;
  return clang::isa<clang::DeclRefExpr>(Receiver) ? Call : nullptr;
}

} // namespace

const clang::ValueDecl *overloadedStarTarget(const clang::Expr *E) {
  const clang::CXXOperatorCallExpr *Call = starCallOf(E);
  if (!Call)
    return nullptr;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getArg(0)->IgnoreParenImpCasts());
  return clang::dyn_cast<clang::ValueDecl>(Ref->getDecl());
}

namespace {

/// True when E is `*Receiver` for the SAME named receiver.
bool isSameStarRead(const clang::Expr *E, const clang::ValueDecl *Receiver) {
  return Receiver && overloadedStarTarget(E) == Receiver;
}

bool applyStarComparisonBound(const clang::Expr *Cond,
                              const clang::ValueDecl *Receiver,
                              SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<int64_t> Literal;
  bool ReadOnLeft = false;
  if (isSameStarRead(Bin->getLHS(), Receiver)) {
    Literal = integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    ReadOnLeft = true;
  } else if (isSameStarRead(Bin->getRHS(), Receiver)) {
    Literal = integerLiteralValue(Bin->getLHS()->IgnoreParenImpCasts());
  }
  if (!Literal)
    return false;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  if (!ReadOnLeft) {
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  switch (Op) {
  case clang::BO_GE: Window.Lo = std::max(Window.Lo, *Literal); return true;
  case clang::BO_GT: Window.Lo = std::max(Window.Lo, *Literal + 1); return true;
  case clang::BO_LE: Window.Hi = std::min(Window.Hi, *Literal); return true;
  case clang::BO_LT: Window.Hi = std::min(Window.Hi, *Literal - 1); return true;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Literal);
    Window.Hi = std::min(Window.Hi, *Literal);
    return true;
  default:
    return false;
  }
}

} // namespace

std::optional<SignedWindow>
overloadedStarWindow(clang::ASTContext &Context, const clang::Expr *Read,
                     const clang::ValueDecl *Receiver,
                     const std::vector<GuardFact> &EnclosingConditions) {
  const clang::CXXOperatorCallExpr *Call = starCallOf(Read);
  if (!Call || !Receiver)
    return std::nullopt;
  // operator*() answers a REFERENCE to the element
  // ([iterator.requirements.general]); the values it can hold are the
  // referenced type's own.
  clang::QualType Element =
      Call->getType().getNonReferenceType().getUnqualifiedType();
  std::optional<SignedWindow> Window = signedIntegerWindow(Context, Element);
  if (!Window) {
    if (std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
            Context, Element, Receiver->getSourceRange()))
      if (!Declared->UnderlyingType.isNull() &&
          Declared->UnderlyingType->isIntegerType())
        Window = declaredNumericWindow(Context, Declared->UnderlyingType,
                                       Declared->Constraints);
  }
  if (!Window)
    return std::nullopt;
  std::function<void(const clang::Expr *)> Fold =
      [&](const clang::Expr *E) {
        const auto *B =
            clang::dyn_cast<clang::BinaryOperator>(E->IgnoreParenImpCasts());
        if (B && B->getOpcode() == clang::BO_LAnd) {
          Fold(B->getLHS());
          Fold(B->getRHS());
          return;
        }
        applyStarComparisonBound(E, Receiver, *Window);
      };
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth)
      Fold(Fact.Cond);
  return Window;
}

namespace {

/// True when E is `Read.Opt->Read.Member` — the same optional AND the
/// same member, so a guard about one member says nothing about another.
bool isSameArrowRead(const clang::Expr *E, const OptionalArrowRead &Read) {
  OptionalArrowRead Other = optionalArrowTarget(E);
  return Other.Opt && Other.Opt == Read.Opt && Other.Member == Read.Member;
}

bool applyArrowComparisonBound(const clang::Expr *Cond,
                               const OptionalArrowRead &Read,
                               SignedWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;
  std::optional<int64_t> Literal;
  bool ReadOnLeft = false;
  if (isSameArrowRead(Bin->getLHS(), Read)) {
    Literal = integerLiteralValue(Bin->getRHS()->IgnoreParenImpCasts());
    ReadOnLeft = true;
  } else if (isSameArrowRead(Bin->getRHS(), Read)) {
    Literal = integerLiteralValue(Bin->getLHS()->IgnoreParenImpCasts());
  }
  if (!Literal)
    return false;
  clang::BinaryOperatorKind Op = Bin->getOpcode();
  if (!ReadOnLeft) {
    switch (Op) {
    case clang::BO_LT: Op = clang::BO_GT; break;
    case clang::BO_GT: Op = clang::BO_LT; break;
    case clang::BO_LE: Op = clang::BO_GE; break;
    case clang::BO_GE: Op = clang::BO_LE; break;
    default: break;
    }
  }
  switch (Op) {
  case clang::BO_GE: Window.Lo = std::max(Window.Lo, *Literal); return true;
  case clang::BO_GT: Window.Lo = std::max(Window.Lo, *Literal + 1); return true;
  case clang::BO_LE: Window.Hi = std::min(Window.Hi, *Literal); return true;
  case clang::BO_LT: Window.Hi = std::min(Window.Hi, *Literal - 1); return true;
  case clang::BO_EQ:
    Window.Lo = std::max(Window.Lo, *Literal);
    Window.Hi = std::min(Window.Hi, *Literal);
    return true;
  default:
    return false;
  }
}

} // namespace

std::optional<SignedWindow>
optionalArrowWindow(clang::ASTContext &Context, const OptionalArrowRead &Read,
                    const std::vector<GuardFact> &EnclosingConditions) {
  if (!Read.Opt || !Read.Member)
    return std::nullopt;
  const auto *Field = clang::dyn_cast<clang::ValueDecl>(Read.Member);
  if (!Field)
    return std::nullopt;
  // A map's mapped value reads as `const int` through a const_iterator;
  // the values it can hold are the unqualified type's own.
  clang::QualType MemberType =
      Field->getType().getNonReferenceType().getUnqualifiedType();
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, MemberType);
  if (!Window) {
    if (std::optional<DeclaredRefinement> Declared = readDeclaredValidator(
            Context, MemberType, Field->getSourceRange()))
      if (!Declared->UnderlyingType.isNull() &&
          Declared->UnderlyingType->isIntegerType())
        Window = declaredNumericWindow(Context, Declared->UnderlyingType,
                                       Declared->Constraints);
  }
  if (!Window)
    return std::nullopt;
  std::function<void(const clang::Expr *)> Fold =
      [&](const clang::Expr *E) {
        const auto *B =
            clang::dyn_cast<clang::BinaryOperator>(E->IgnoreParenImpCasts());
        if (B && B->getOpcode() == clang::BO_LAnd) {
          Fold(B->getLHS());
          Fold(B->getRHS());
          return;
        }
        applyArrowComparisonBound(E, Read, *Window);
      };
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth)
      Fold(Fact.Cond);
  return Window;
}

std::optional<SignedWindow>
optionalContentWindowOf(const clang::Expr *Cond, const clang::ValueDecl *Opt,
                        SignedWindow Base) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_LOr)
    return std::nullopt;
  const auto *Not = clang::dyn_cast<clang::UnaryOperator>(
      Bin->getLHS()->IgnoreParenImpCasts());
  if (!Not || Not->getOpcode() != clang::UO_LNot)
    return std::nullopt;
  const auto *HasCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
      Not->getSubExpr()->IgnoreParenImpCasts());
  if (!HasCall || !HasCall->getMethodDecl() ||
      HasCall->getMethodDecl()->getNameAsString() != "has_value")
    return std::nullopt;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      HasCall->getImplicitObjectArgument()->IgnoreParenImpCasts());
  if (!Ref || Ref->getDecl() != Opt)
    return std::nullopt;
  bool AnyRead = false;
  std::function<void(const clang::Expr *)> Fold =
      [&](const clang::Expr *E) {
        const auto *B =
            clang::dyn_cast<clang::BinaryOperator>(E->IgnoreParenImpCasts());
        if (B && B->getOpcode() == clang::BO_LAnd) {
          Fold(B->getLHS());
          Fold(B->getRHS());
          return;
        }
        if (applyDerefComparisonBound(E, Opt, Base))
          AnyRead = true;
      };
  Fold(Bin->getRHS());
  if (!AnyRead)
    return std::nullopt;
  return Base;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
