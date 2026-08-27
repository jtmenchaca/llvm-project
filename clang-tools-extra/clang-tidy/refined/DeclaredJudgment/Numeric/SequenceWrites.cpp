#include "DeclaredJudgment/Numeric/SequenceWrites.h"
#include "DeclaredJudgment/FlowFacts/MapRead.h"
#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include "llvm/Support/MathExtras.h"
#include <algorithm>
#include <cstdint>
#include <functional>
#include <iterator>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

/// Peels the wrappers a callable argument arrives under on its way to the
/// LambdaExpr underneath — the temporary materialization and the
/// one-argument conversion construction a lambda passed by value picks
/// up. The same peel allOfElementWindow (TransferOps.cpp) takes to reach
/// a predicate.
const clang::Expr *peelCallable(const clang::Expr *E) {
  const clang::Expr *Cursor = E->IgnoreParenImpCasts();
  for (int Steps = 0; Steps < 6; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Cursor)) {
      Cursor = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Materialize =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Cursor)) {
      Cursor = Materialize->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Bound =
            clang::dyn_cast<clang::CXXBindTemporaryExpr>(Cursor)) {
      Cursor = Bound->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor);
        Construct && Construct->getNumArgs() == 1) {
      Cursor = Construct->getArg(0)->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  return Cursor;
}

/// One lambda reduced to the pair this file reads it as: its single
/// parameter, and the single expression its body returns. Parameter is
/// nullptr when the callable is not that shape — a named function (no
/// body to read here), a multi-statement body, or a arity other than one.
struct SingleReturnLambda {
  const clang::ParmVarDecl *Parameter = nullptr;
  const clang::Expr *Returned = nullptr;
};

SingleReturnLambda readSingleReturnLambda(const clang::Expr *Callable) {
  const auto *Lambda = clang::dyn_cast<clang::LambdaExpr>(peelCallable(Callable));
  if (!Lambda)
    return {};
  const clang::CXXMethodDecl *Operator = Lambda->getCallOperator();
  if (!Operator || Operator->getNumParams() != 1 || !Operator->hasBody())
    return {};
  const auto *Compound =
      clang::dyn_cast<clang::CompoundStmt>(Operator->getBody());
  if (!Compound || Compound->size() != 1)
    return {};
  const auto *Return = clang::dyn_cast<clang::ReturnStmt>(Compound->body_front());
  if (!Return || !Return->getRetValue())
    return {};
  SingleReturnLambda Out;
  Out.Parameter = Operator->getParamDecl(0);
  Out.Returned = Return->getRetValue();
  return Out;
}

/// The window an expression computes when its ONE free name — Parameter
/// — ranges over Source. Every other name makes the expression one this
/// does not read: a capture, a global, or a second parameter would each
/// need its own window, and guessing one states a set the program does
/// not prove.
///
/// The arithmetic itself is not re-derived here. The expression is walked
/// with the parameter answering Source, and each operator applies the
/// same interval rule the arithmetic transfer arms already use — which is
/// what makes `x * 2` over [0, 150] answer [0, 300] and `x + 10` answer
/// [10, 160].
///
/// Reads the shapes an affine map over one element is written in:
///   - the parameter itself, and `x.value_` (a refined element's stored
///     value, whose set is the element's own);
///   - an integer literal;
///   - `<expr> * literal`, `literal * <expr>`, `<expr> + <expr>`,
///     `<expr> - <expr>`, and unary minus;
///   - a written or implicit cast around any of them.
/// Anything else declines, which is the gate the header names.
std::optional<SignedWindow> imageOverElement(const clang::Expr *E,
                                             const clang::ParmVarDecl *Parameter,
                                             const SignedWindow &Source) {
  const clang::Expr *Bare = E->IgnoreParenCasts();

  // The parameter itself — the element's own set.
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Bare))
    return Ref->getDecl() == Parameter ? std::optional<SignedWindow>(Source)
                                       : std::nullopt;

  // `x.value_` — a refined element read through its stored field. The
  // field's own value is the element's value, so the set is the same one
  // the element carries.
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Bare)) {
    if (!Member->isArrow())
      if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
              Member->getBase()->IgnoreParenImpCasts()))
        if (Ref->getDecl() == Parameter)
          return Source;
    return std::nullopt;
  }

  if (std::optional<int64_t> Literal = integerLiteralValue(Bare))
    return SignedWindow{*Literal, *Literal, std::vector<int64_t>{*Literal}};

  if (const auto *Neg = clang::dyn_cast<clang::UnaryOperator>(Bare);
      Neg && Neg->getOpcode() == clang::UO_Minus) {
    if (std::optional<SignedWindow> Operand =
            imageOverElement(Neg->getSubExpr(), Parameter, Source))
      return SignedWindow{-Operand->Hi, -Operand->Lo};
    return std::nullopt;
  }

  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Bare);
  if (!Bin)
    return std::nullopt;
  std::optional<SignedWindow> Left =
      imageOverElement(Bin->getLHS(), Parameter, Source);
  std::optional<SignedWindow> Right =
      imageOverElement(Bin->getRHS(), Parameter, Source);
  if (!Left || !Right)
    return std::nullopt;

  // Addition and subtraction are monotone in each operand, so the
  // endpoints of the result are reached at the endpoints of the operands.
  if (Bin->getOpcode() == clang::BO_Add ||
      Bin->getOpcode() == clang::BO_Sub) {
    int64_t Lo = 0;
    int64_t Hi = 0;
    const bool Overflowed =
        Bin->getOpcode() == clang::BO_Add
            ? (llvm::AddOverflow(Left->Lo, Right->Lo, Lo) ||
               llvm::AddOverflow(Left->Hi, Right->Hi, Hi))
            : (llvm::SubOverflow(Left->Lo, Right->Hi, Lo) ||
               llvm::SubOverflow(Left->Hi, Right->Lo, Hi));
    if (Overflowed)
      return std::nullopt;
    return SignedWindow{Lo, Hi};
  }

  // Multiplication's extremes are among the four corner products — the
  // same enumeration the arithmetic transfer's own multiply arm performs,
  // and the one that answers [0, 300] for [0, 150] times {2}.
  if (Bin->getOpcode() == clang::BO_Mul) {
    int64_t Corners[4] = {0, 0, 0, 0};
    if (llvm::MulOverflow(Left->Lo, Right->Lo, Corners[0]) ||
        llvm::MulOverflow(Left->Lo, Right->Hi, Corners[1]) ||
        llvm::MulOverflow(Left->Hi, Right->Lo, Corners[2]) ||
        llvm::MulOverflow(Left->Hi, Right->Hi, Corners[3]))
      return std::nullopt;
    return SignedWindow{*std::min_element(Corners, Corners + 4),
                        *std::max_element(Corners, Corners + 4)};
  }
  return std::nullopt;
}

/// True when Arg is `Container.begin()` — the output iterator a transform
/// writes through when it fills the container from its start. A
/// `back_inserter` or an offset iterator writes somewhere this reader
/// does not follow.
bool isBeginOf(const clang::Expr *Arg, const clang::VarDecl &Container) {
  const auto *MemberCall =
      clang::dyn_cast<clang::CXXMemberCallExpr>(Arg->IgnoreParenImpCasts());
  if (!MemberCall || MemberCall->getNumArgs() != 0)
    return false;
  const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
  if (!Method || !Method->getIdentifier() || Method->getName() != "begin")
    return false;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      MemberCall->getImplicitObjectArgument()->IgnoreParenImpCasts());
  return Ref && Ref->getDecl() == &Container;
}

/// True when some statement strictly after AfterLoc and before UseLoc can
/// change what Container holds, ignoring Exempt (the writing statement
/// itself). The same question TransferOps.cpp's writtenBetween asks of a
/// fill; kept here rather than shared because this one has no permutation
/// exemption to make — a transform's image and a filter's survivor set
/// are per-position claims a reorder would move.
bool disturbedAfter(const clang::Stmt &Body, const clang::VarDecl &Container,
                    const clang::Stmt *Exempt, clang::SourceLocation AfterLoc,
                    clang::SourceLocation UseLoc,
                    const clang::SourceManager &SM) {
  bool Disturbed = false;
  std::function<void(const clang::Stmt *)> scan = [&](const clang::Stmt *S) {
    if (!S || Disturbed)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    const bool After = S != Exempt && S->getBeginLoc().isValid() &&
                       AfterLoc.isValid() &&
                       SM.isBeforeInTranslationUnit(AfterLoc, S->getBeginLoc());
    if (After) {
      auto names = [&](const clang::Expr *E) {
        const auto *Ref =
            clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
        return Ref && Ref->getDecl() == &Container;
      };
      if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
        // A subscript READ is not a disturbance: `v[0]` used as a value
        // only reads the element, even though the non-const overload
        // returns a mutable reference — the write spelling is an
        // assignment whose LHS is that subscript, counted by the
        // assignment arms below. Counting the bare read here disqualified
        // a transform by the very read being derived.
        const auto *AsOperator = clang::dyn_cast<clang::CXXOperatorCallExpr>(Call);
        const bool SubscriptRead =
            AsOperator && AsOperator->getOperator() == clang::OO_Subscript;
        // An algorithm that only reads the range leaves what the write
        // put there exactly where it is. Named through algorithmCalleeName
        // so the ranges spelling — a niebloid whose callee decl carries no
        // identifier — is recognized alongside the plain one.
        const bool ReadOnly = isReadOnlyAlgorithm(algorithmCalleeName(Call));
        if (!SubscriptRead && !ReadOnly) {
          for (const clang::Expr *Arg : Call->arguments()) {
            const clang::Expr *Peeled = Arg->IgnoreParenImpCasts();
            if (names(Peeled))
              Disturbed = true;
            if (const auto *Iter =
                    clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled))
              if (names(Iter->getImplicitObjectArgument()))
                Disturbed = true;
          }
        }
        // A class-typed element's `v[i] = x` is an `operator=` CALL whose
        // first argument is the subscript — the BinaryOperator arm below
        // never sees it, so it is counted here.
        if (AsOperator && AsOperator->getOperator() == clang::OO_Equal &&
            AsOperator->getNumArgs() == 2) {
          if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(
                  AsOperator->getArg(0)->IgnoreParenImpCasts());
              Sub && Sub->getOperator() == clang::OO_Subscript &&
              Sub->getNumArgs() == 2 && names(Sub->getArg(0)))
            Disturbed = true;
        }
      }
      if (const auto *MemberCall =
              clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
        const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
        if (Method && names(MemberCall->getImplicitObjectArgument()) &&
            (!Method->getIdentifier() ||
             !isConstSequenceReader(Method->getName())))
          Disturbed = true;
      }
      if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
          Assign && Assign->isAssignmentOp()) {
        const clang::Expr *LHS = Assign->getLHS()->IgnoreParenImpCasts();
        if (const auto *Sub = clang::dyn_cast<clang::CXXOperatorCallExpr>(LHS);
            Sub && Sub->getOperator() == clang::OO_Subscript &&
            Sub->getNumArgs() == 2 && names(Sub->getArg(0)))
          Disturbed = true;
      }
    }
    for (const clang::Stmt *Child : S->children())
      scan(Child);
  };
  scan(&Body);
  return Disturbed;
}

/// The containers whose written contents are being derived right now.
/// A transform's source is itself read through the construction reader,
/// which can reach another write, whose source can reach back — two
/// containers each written from the other have no set to state, and
/// following the chain would not terminate. A container already on this
/// list answers nothing, which ends the walk at the point the cycle
/// closes rather than anywhere arbitrary.
std::vector<const clang::VarDecl *> &derivationsInFlight() {
  static std::vector<const clang::VarDecl *> InFlight;
  return InFlight;
}

/// Puts one container on that list for as long as its own derivation
/// runs, and takes it off however the derivation leaves.
class DerivationInFlight {
public:
  explicit DerivationInFlight(const clang::VarDecl &Container) {
    derivationsInFlight().push_back(&Container);
  }
  ~DerivationInFlight() { derivationsInFlight().pop_back(); }
  DerivationInFlight(const DerivationInFlight &) = delete;
  DerivationInFlight &operator=(const DerivationInFlight &) = delete;

  static bool alreadyRunning(const clang::VarDecl &Container) {
    const std::vector<const clang::VarDecl *> &InFlight = derivationsInFlight();
    return std::find(InFlight.begin(), InFlight.end(), &Container) !=
           InFlight.end();
  }
};

/// The element set of the range a transform or a loop reads FROM. The
/// source is usually a parameter, whose declared element type is the
/// honest bound on every element ([basic.fundamental], and a declared
/// refinement's own window when the element type carries one) — no
/// statement in this body established its contents, so nothing narrower
/// is proved. A local source reads through the construction reader
/// instead, which states what it was built with.
std::optional<SignedWindow>
sourceElementSet(clang::ASTContext &Context, const clang::Expr *Source,
                 const OperandWindowFn &operandWindow,
                 const clang::CompoundStmt *EnclosingBody,
                 clang::SourceLocation UseLoc,
                 const std::vector<GuardFact> &EnclosingConditions) {
  // A local built from a braced list, a fill, an iota — the construction
  // reader states its elements, and does so having already settled the
  // write question its own way.
  if (std::optional<SequenceElements> Constructed = sequenceElementWindow(
          Source, operandWindow, EnclosingBody, UseLoc, EnclosingConditions))
    if (std::optional<SignedWindow> Set = elementSetOf(*Constructed))
      return Set;

  // Peeled through the READ WRAPPERS, not merely the implicit casts. A
  // source handed to a range adaptor — the `v` in `v |
  // std::views::filter(pred)` — reaches `operator|` through a forwarding
  // reference, and the argument node carries the temporary-materialization
  // and same-type copy-construction layers that binding introduces.
  // IgnoreParenImpCasts strips none of those, so the name underneath was
  // invisible here and a FILTERED loop over a parameter source derived
  // nothing at all — even where a universal guard in scope states every
  // element of it. peelReadWrappers is the one peel every other reader in
  // this tree takes for exactly this question.
  const auto *Ref = clang::dyn_cast_or_null<clang::DeclRefExpr>(
      peelReadWrappers(Source));
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::ValueDecl>(Ref->getDecl());
  if (!Var)
    return std::nullopt;
  // Only a PARAMETER's declared element type still speaks: a local's
  // contents are the construction's business, which the reader above
  // already answered or declined.
  if (!clang::isa<clang::ParmVarDecl>(Var))
    return std::nullopt;

  clang::QualType Declared = Var->getType().getNonReferenceType();
  const clang::CXXRecordDecl *Record =
      Declared.getCanonicalType()->getAsCXXRecordDecl();
  if (!Record)
    return std::nullopt;
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  clang::QualType Element;
  if (const auto *Sugared = Declared->getAs<clang::TemplateSpecializationType>();
      Sugared && Sugared->template_arguments().size() > 0 &&
      Sugared->template_arguments()[0].getKind() ==
          clang::TemplateArgument::Type) {
    Element = Sugared->template_arguments()[0].getAsType();
  } else if (Specialization && Specialization->getTemplateArgs().size() > 0 &&
             Specialization->getTemplateArgs()[0].getKind() ==
                 clang::TemplateArgument::Type) {
    Element = Specialization->getTemplateArgs()[0].getAsType();
  }
  if (Element.isNull())
    return std::nullopt;

  clang::QualType Bare = Element.getNonReferenceType().getUnqualifiedType();
  std::optional<SignedWindow> DeclaredWindow = signedIntegerWindow(Context, Bare);
  if (!DeclaredWindow) {
    if (std::optional<DeclaredRefinement> Refined =
            readDeclaredValidator(Context, Bare, Var->getSourceRange()))
      if (!Refined->UnderlyingType.isNull() &&
          Refined->UnderlyingType->isIntegerType())
        DeclaredWindow = declaredNumericWindow(Context, Refined->UnderlyingType,
                                               Refined->Constraints);
  }
  if (!DeclaredWindow)
    return std::nullopt;
  // A UNIVERSAL guard in scope — `all_of(v, pred)`, or the same statement
  // written as a flag loop — states a bound on EVERY element of the
  // source, which is a bound on every value the write copies out of it.
  // Without it the source contributed only its declared element type, so
  // a container filled from a guarded parameter carried the whole int32_t
  // sort into the sink and refused values the guard already proved.
  if (std::optional<SignedWindow> Universal = universalElementGuardWindow(
          Var, *DeclaredWindow, EnclosingConditions, EnclosingBody))
    return Universal;
  return DeclaredWindow;
}

/// The source range and predicate a range-for's own range expression
/// names: `src` on its own, or `src | std::views::filter(pred)`.
/// Predicate is null for the unfiltered spelling.
struct LoopSource {
  const clang::Expr *Range = nullptr;
  const clang::Expr *Predicate = nullptr;
};

LoopSource readLoopSource(const clang::Expr *RangeExpr) {
  const clang::Expr *Bare = peelCallable(RangeExpr);
  // `src | std::views::filter(pred)` — the pipe is an overloaded
  // operator|, whose left argument is the source range and whose right is
  // the filter adaptor closure holding the predicate.
  if (const auto *Pipe = clang::dyn_cast<clang::CXXOperatorCallExpr>(Bare);
      Pipe && Pipe->getOperator() == clang::OO_Pipe &&
      Pipe->getNumArgs() == 2) {
    LoopSource Out;
    Out.Range = Pipe->getArg(0);
    // The adaptor's own argument is the predicate: `views::filter(pred)`
    // is a call whose single argument is the callable the view applies.
    const clang::Expr *Adaptor = peelCallable(Pipe->getArg(1));
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Adaptor);
        Call && Call->getNumArgs() >= 1)
      Out.Predicate = Call->getArg(Call->getNumArgs() - 1);
    // The closure may instead hold the predicate as its own stored
    // member, reached through the construction that built it.
    if (!Out.Predicate)
      if (const auto *Construct =
              clang::dyn_cast<clang::CXXConstructExpr>(Adaptor);
          Construct && Construct->getNumArgs() >= 1)
        Out.Predicate = Construct->getArg(Construct->getNumArgs() - 1);
    return Out;
  }
  LoopSource Out;
  Out.Range = Bare;
  return Out;
}

/// The container a `out.push_back(x)` statement appends to, together with
/// the expression it appends — or a null Container when S is not that
/// shape.
struct PushBack {
  const clang::VarDecl *Container = nullptr;
  const clang::Expr *Value = nullptr;
};

PushBack readPushBack(const clang::Stmt *S) {
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(S);
  // An append takes at least one argument. `emplace_back` takes the
  // element's CONSTRUCTOR arguments rather than the element
  // ([vector.modifiers]: it appends one object direct-initialized from
  // them), so a pair element is appended as `entries.emplace_back(k, v)`
  // — two arguments for one appended element. Requiring exactly one
  // rejected that spelling, and with it every count over a vector of
  // pairs: A8.xfer.entries' own `entries.size()`, although the loop
  // appends exactly one entry per element the map yields.
  //
  // Value is left null for the multi-argument form. It names no single
  // appended expression, so the ELEMENT readers correctly derive nothing
  // from it; the COUNT does not depend on which value landed, only on
  // one landing per iteration, which every argument count states alike.
  if (!Call || Call->getNumArgs() < 1)
    return {};
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !Method->getIdentifier())
    return {};
  llvm::StringRef Name = Method->getName();
  if (Name != "push_back" && Name != "emplace_back")
    return {};
  if (Call->getNumArgs() > 1) {
    if (Name != "emplace_back")
      return {};
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        Call->getImplicitObjectArgument()->IgnoreParenImpCasts());
    if (!Ref)
      return {};
    PushBack Multi;
    Multi.Container = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    return Multi;
  }
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
      Call->getImplicitObjectArgument()->IgnoreParenImpCasts());
  if (!Ref)
    return {};
  PushBack Out;
  Out.Container = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  Out.Value = Call->getArg(0);
  return Out;
}

/// The accumulation loop before UseLoc that fills Container — a range-for
/// whose body is one `Container.push_back(<the loop variable>)`. Null
/// when no such loop is found.
struct AccumulationLoop {
  const clang::CXXForRangeStmt *Loop = nullptr;
  LoopSource Source;
  /// The expression the body appends, when the append names ONE. Null
  /// for the multi-argument `emplace_back(k, v)` form, which builds its
  /// element out of an argument list rather than appending a value — the
  /// count still holds for it, the per-element set does not.
  const clang::Expr *AppendedValue = nullptr;
};

AccumulationLoop findAccumulationLoop(const clang::Stmt &Body,
                                      const clang::VarDecl &Container,
                                      clang::SourceLocation UseLoc,
                                      const clang::SourceManager &SM) {
  AccumulationLoop Found;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Found.Loop)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    if (const auto *For = clang::dyn_cast<clang::CXXForRangeStmt>(S)) {
      const clang::VarDecl *LoopVar = For->getLoopVariable();
      const clang::Stmt *LoopBody = For->getBody();
      // The body is one push_back onto this container, whether written
      // braced or bare.
      //
      // A `(void)v;` DISCARD alongside it is not a second statement in
      // any sense that matters: [expr.cast] casting to void evaluates
      // its operand and discards the value, so it writes nothing, reads
      // nothing back, and leaves the append the only effect the body
      // has. It is also the idiomatic spelling for the half of a
      // structured binding a loop does not use, so requiring a
      // single-statement body rejected `for (const auto& [k, v] : m) {
      // (void)v; keys.push_back(k); }` — A8.xfer.keys' own shape at
      // every position — although the loop appends exactly one element
      // per entry.
      auto isVoidDiscard = [](const clang::Stmt *S) {
        const auto *Cast = clang::dyn_cast<clang::CStyleCastExpr>(S);
        return Cast && Cast->getType()->isVoidType();
      };
      const clang::Stmt *Only = LoopBody;
      if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(LoopBody)) {
        Only = nullptr;
        for (const clang::Stmt *Statement : Compound->body()) {
          if (isVoidDiscard(Statement))
            continue;
          if (Only) {
            // A second statement that is not a discard — the loop does
            // more than append, and what it leaves behind is not stated
            // here.
            Only = nullptr;
            break;
          }
          Only = Statement;
        }
      }
      if (Only && LoopVar) {
        PushBack Append = readPushBack(Only);
        const clang::Expr *AppendedExpr =
            Append.Value ? Append.Value->IgnoreParenImpCasts() : nullptr;
        const auto *Appended =
            AppendedExpr ? clang::dyn_cast<clang::DeclRefExpr>(AppendedExpr)
                         : nullptr;
        // The appended name is the loop variable itself, or — for a
        // STRUCTURED BINDING loop variable — one of the names bound out
        // of it. [dcl.struct.bind] makes each such name refer to a
        // member of the loop variable's own object, so a loop appending
        // `k` still appends exactly one value per entry the range
        // yields, which is the only fact the count depends on.
        // `For->getLoopVariable()` answers the hidden DecompositionDecl
        // for that spelling, never the BindingDecl the body names, so
        // comparing decls directly rejected every structured-binding
        // loop.
        bool AppendsLoopValue = Appended && Appended->getDecl() == LoopVar;
        if (!AppendsLoopValue && Appended)
          if (const auto *Binding =
                  clang::dyn_cast<clang::BindingDecl>(Appended->getDecl()))
            AppendsLoopValue = Binding->getDecomposedDecl() == LoopVar;
        // The MULTI-ARGUMENT emplace_back names no single appended
        // expression (readPushBack leaves Value null for it), and the
        // count does not need one: the append runs once per iteration
        // whatever it builds. The element readers below still see a null
        // Value and derive nothing per position, which is correct — what
        // landed there is not stated by an argument list this reader does
        // not compose.
        if (Append.Container == &Container && !Append.Value)
          AppendsLoopValue = true;
        if (Append.Container == &Container && AppendsLoopValue) {
          Found.Loop = For;
          Found.Source = readLoopSource(For->getRangeInit());
          Found.AppendedValue = Append.Value;
          return;
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  return Found;
}

/// True for the three algorithms whose effects clause names the resulting
/// SET outright — [set.union], [set.intersection], [set.difference].
/// `set_symmetric_difference` states its own set the same way and is left
/// out until a row writes it, since a reader that recognizes a shape it
/// was never checked against is a guess.
bool isSetAlgebraAlgorithm(llvm::StringRef Name) {
  return Name == "set_union" || Name == "set_intersection" ||
         Name == "set_difference";
}

/// The container an OUTPUT ITERATOR argument writes into.
///
/// `std::inserter(out, out.begin())` and `std::back_inserter(out)` both
/// name their container as the first argument ([inserter], [back.inserter]
/// construct the adaptor over that container), so the receiving container
/// is read off that argument for either spelling. `out.begin()` written
/// bare is the third form, and names the container as its receiver.
const clang::ValueDecl *outputIteratorTarget(const clang::Expr *Arg) {
  if (!Arg)
    return nullptr;
  const clang::Expr *Bare = Arg->IgnoreParenImpCasts();
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Bare)) {
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (Callee && Callee->getIdentifier() && Call->getNumArgs() >= 1) {
      llvm::StringRef Name = Callee->getName();
      if (Name == "inserter" || Name == "back_inserter" ||
          Name == "front_inserter")
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                Call->getArg(0)->IgnoreParenImpCasts()))
          return Ref->getDecl();
    }
  }
  if (const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(Bare)) {
    const clang::CXXMethodDecl *Method = Member->getMethodDecl();
    if (Method && Method->getIdentifier() && Member->getNumArgs() == 0 &&
        Method->getName() == "begin")
      if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
              Member->getImplicitObjectArgument()->IgnoreParenImpCasts()))
        return Ref->getDecl();
  }
  return nullptr;
}

/// The RECEIVER expression of a `c.begin()` / `c.end()` argument — the
/// `c` the endpoint was taken on — or nullptr when the argument is not
/// that shape.
const clang::Expr *endpointReceiver(const clang::Expr *Arg,
                                    llvm::StringRef Wanted) {
  if (!Arg)
    return nullptr;
  const auto *Member =
      clang::dyn_cast<clang::CXXMemberCallExpr>(Arg->IgnoreParenImpCasts());
  if (!Member || Member->getNumArgs() != 0)
    return nullptr;
  const clang::CXXMethodDecl *Method = Member->getMethodDecl();
  if (!Method || !Method->getIdentifier() || Method->getName() != Wanted)
    return nullptr;
  return Member->getImplicitObjectArgument();
}

/// The container a `c.begin()` / `c.end()` argument names, or nullptr.
const clang::ValueDecl *endpointContainer(const clang::Expr *Arg,
                                          llvm::StringRef Wanted) {
  const clang::Expr *Receiver = endpointReceiver(Arg, Wanted);
  if (!Receiver)
    return nullptr;
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Receiver->IgnoreParenImpCasts());
  return Ref ? Ref->getDecl() : nullptr;
}

/// True when E is `Container.size()` for the SAME named container, for a
/// container of ANY kind. SequenceRead.cpp's own isSameLengthRead asks
/// this only of the indexable sequence containers, because the readers
/// around it go on to index; the set-algebra inputs are ordered
/// associative containers, whose `size()` is stated by the very same
/// clause ([container.reqmts]: `c.size()` is "the number of elements in
/// the container") but which index nowhere.
bool isSizeReadOf(const clang::Expr *E, const clang::ValueDecl *Container) {
  if (!Container)
    return false;
  const auto *Call =
      clang::dyn_cast<clang::CXXMemberCallExpr>(peelReadWrappersAndCasts(E));
  if (!Call || Call->getNumArgs() != 0)
    return false;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || !Method->getIdentifier() || Method->getName() != "size")
    return false;
  return namedValue(Call->getImplicitObjectArgument()) == Container;
}

/// The exact MEMBER LIST an input range holds, when its own construction
/// names every member.
///
/// A braced construction states them outright — `std::set<int> a{1, 2}`
/// holds 1 and 2 — and each member's window is read through operandWindow
/// so a member spelled as a windowed name contributes what it proves
/// rather than only what a literal would. Members are counted ONCE each:
/// [set.overview] makes a std::set's keys unique, so a repeated brace
/// entry is one member of the container it built.
///
/// std::nullopt the moment a member's window is not a single exact value
/// — a set whose members are a RANGE has no member list, and a partial
/// list would name a set the construction does not prove.
std::optional<std::vector<int64_t>>
namedMemberList(const clang::Expr *Source,
                const OperandWindowFn &operandWindow,
                const clang::CompoundStmt *EnclosingBody,
                clang::SourceLocation UseLoc) {
  if (!Source)
    return std::nullopt;
  const clang::InitListExpr *List = sequenceBracedElements(Source);
  if (!List)
    return std::nullopt;
  (void)EnclosingBody;
  (void)UseLoc;
  std::vector<int64_t> Members;
  for (const clang::Expr *Element : List->inits()) {
    std::optional<SignedWindow> Window =
        operandWindow(Element->IgnoreParenImpCasts());
    if (!Window || !Window->Exact || Window->Exact->size() != 1)
      return std::nullopt;
    Members.push_back(Window->Exact->front());
  }
  std::sort(Members.begin(), Members.end());
  Members.erase(std::unique(Members.begin(), Members.end()), Members.end());
  return Members;
}

/// The one EXACT length an input container's own facts state — its braced
/// construction's member count, or a guard naming its `size()` at a
/// single value. std::nullopt when neither settles it.
std::optional<int64_t>
namedMemberCount(const clang::Expr *Source,
                 const OperandWindowFn &operandWindow,
                 const std::vector<GuardFact> &EnclosingConditions,
                 const clang::CompoundStmt *EnclosingBody,
                 clang::SourceLocation UseLoc) {
  if (!Source)
    return std::nullopt;
  if (std::optional<std::vector<int64_t>> Members =
          namedMemberList(Source, operandWindow, EnclosingBody, UseLoc))
    return static_cast<int64_t>(Members->size());
  const clang::ValueDecl *Named = namedValue(Source);
  if (!Named)
    return std::nullopt;
  // A container this body never constructed holds size_type's own
  // non-negative count ([container.reqmts]) until a guard says otherwise;
  // an equality guard puts it at one value, and only that settles a
  // length.
  SignedWindow Count{0, std::numeric_limits<int64_t>::max()};
  foldGuards(EnclosingConditions,
             [&](const clang::Expr *E) { return isSizeReadOf(E, Named); },
             Count);
  if (Count.Lo == Count.Hi)
    return Count.Lo;
  return std::nullopt;
}

/// True when an input range holds NO elements — an empty braced-less
/// construction (`std::set<int> b;` default-constructs to empty per
/// [set.cons]), or a guard putting its `size()` at 0.
bool isEmptyRange(const clang::Expr *Source,
                  const OperandWindowFn &operandWindow,
                  const std::vector<GuardFact> &EnclosingConditions,
                  const clang::CompoundStmt *EnclosingBody,
                  clang::SourceLocation UseLoc,
                  const clang::Stmt &Body, clang::SourceLocation ReadLoc,
                  const clang::SourceManager &SM) {
  if (!Source)
    return false;
  const clang::ValueDecl *Named = namedValue(Source);
  const auto *Var = clang::dyn_cast_or_null<clang::VarDecl>(Named);
  if (Var && !Var->hasInit() &&
      !sequenceWrittenBefore(Body, *Var, ReadLoc, SM))
    return true;
  if (Var && Var->hasInit() && !sequenceBracedElements(Var->getInit()) &&
      !sequenceWrittenBefore(Body, *Var, ReadLoc, SM)) {
    // A default construction with no braced members and nothing written
    // since holds nothing. A construction taking a COUNT or a range is
    // not that shape, and reaches here only with arguments, so it is
    // read as a construction this does not settle.
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(
            Var->getInit()->IgnoreParenImpCasts()))
      if (Construct->getNumArgs() == 0)
        return true;
  }
  if (std::optional<int64_t> Count =
          namedMemberCount(Source, operandWindow, EnclosingConditions,
                           EnclosingBody, UseLoc))
    return *Count == 0;
  return false;
}

} // namespace

std::optional<SequenceElements>
transformedElementWindow(const clang::Stmt &Body,
                         const clang::VarDecl &Container,
                         const OperandWindowFn &operandWindow,
                         const std::vector<GuardFact> &EnclosingConditions,
                         const clang::CompoundStmt *EnclosingBody,
                         clang::SourceLocation UseLoc,
                         const clang::SourceManager &SM) {
  if (DerivationInFlight::alreadyRunning(Container))
    return std::nullopt;
  DerivationInFlight Running(Container);

  // The LAST transform writing through this container's own begin() — a
  // later one overwrites an earlier.
  const clang::CallExpr *LastTransform = nullptr;
  clang::SourceLocation LastLoc;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      // `std::ranges::transform` is a NIEBLOID
      // ([algorithms.requirements]/2) — a function object, so the callee
      // decl is an unnamed `operator()` and the name lives on the object
      // at the call site. Reading the decl's identifier answered nothing
      // for the ranges spelling, which is the one every A7 map row is
      // written in, so this walk found no transform at all and the
      // container's contents went unstated.
      if (algorithmCalleeName(Call) == "transform") {
        // The output iterator is whichever argument is this container's
        // own begin(). Searched by shape rather than by a fixed position:
        // the spellings differ in how many arguments precede it
        // (`ranges::transform(src, out.begin(), op)` against
        // `std::transform(first, last, out.begin(), op)`), and the ranges
        // overloads carry a defaulted PROJECTION after the callable, so
        // counting back from the end lands on the wrong argument.
        bool WritesHere = false;
        for (unsigned I = 0, N = algorithmArgCount(Call); I < N; ++I)
          if (const clang::Expr *Arg = algorithmArg(Call, I))
            if (isBeginOf(Arg, Container))
              WritesHere = true;
        if (WritesHere) {
          if (!LastLoc.isValid() ||
              SM.isBeforeInTranslationUnit(LastLoc, Call->getBeginLoc())) {
            LastTransform = Call;
            LastLoc = Call->getBeginLoc();
          }
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (!LastTransform)
    return std::nullopt;
  if (disturbedAfter(Body, Container, LastTransform, LastLoc, UseLoc, SM))
    return std::nullopt;

  // The callable's single returned expression, read with its parameter
  // standing for one source element. Found by shape for the same reason
  // the output iterator is: the ranges overloads carry a defaulted
  // projection after it. Exactly ONE argument may be a lambda this reads
  // — a written projection would be a second, and which of the two is
  // the operation is not decidable by shape, so a second declines.
  SingleReturnLambda Callable;
  int Lambdas = 0;
  const unsigned TransformArgs = algorithmArgCount(LastTransform);
  for (unsigned I = 0; I < TransformArgs; ++I) {
    const clang::Expr *Arg = algorithmArg(LastTransform, I);
    if (!Arg)
      continue;
    SingleReturnLambda Read = readSingleReturnLambda(Arg);
    if (!Read.Parameter)
      continue;
    ++Lambdas;
    Callable = Read;
  }
  if (!Callable.Parameter || Lambdas != 1)
    return std::nullopt;

  // The source range: the container the first argument names for the
  // ranges spelling, and the one its first/last iterator pair names for
  // the iterator spelling. Counted through algorithmArg, so the
  // niebloid's own object argument is not mistaken for the range.
  const clang::Expr *Source = algorithmArg(LastTransform, 0);
  if (!Source)
    return std::nullopt;
  if (const auto *First = clang::dyn_cast<clang::CXXMemberCallExpr>(
          Source->IgnoreParenImpCasts())) {
    const clang::CXXMethodDecl *Method = First->getMethodDecl();
    if (Method && Method->getIdentifier() &&
        (Method->getName() == "begin" || Method->getName() == "cbegin"))
      Source = First->getImplicitObjectArgument();
  }
  // An IN-PLACE transform (`transform(v, v.begin(), op)`) reads the very
  // container it writes. Its source set is the contents from BEFORE the
  // transform, which no reader here can name — asking for them reaches
  // this same written container and would answer the post-write set.
  // Declined rather than answered wrong.
  if (const auto *SourceRef = clang::dyn_cast<clang::DeclRefExpr>(
          Source->IgnoreParenImpCasts()))
    if (SourceRef->getDecl() == &Container)
      return std::nullopt;

  std::optional<SignedWindow> SourceSet =
      sourceElementSet(Container.getASTContext(), Source, operandWindow,
                       EnclosingBody, UseLoc, EnclosingConditions);
  if (!SourceSet || SourceSet->Lo > SourceSet->Hi)
    return std::nullopt;

  std::optional<SignedWindow> Image =
      imageOverElement(Callable.Returned, Callable.Parameter, *SourceSet);
  if (!Image || Image->Lo > Image->Hi)
    return std::nullopt;

  // [alg.transform] assigns through every iterator of the output range,
  // so EVERY position holds a value of the image — which makes the image
  // the answer for any position, named or not. How MANY positions there
  // are is the output container's own construction
  // (`std::vector<int32_t> doubled(ages.size())` takes the source's
  // count), a number this reader does not pin, so the length is left
  // unstated and FromWrite tells callers to read Element.
  SequenceElements Out;
  Out.Element = *Image;
  Out.Length = 0;
  Out.FromWrite = true;
  return Out;
}

std::optional<SequenceElements>
accumulatedElementWindow(const clang::Stmt &Body,
                         const clang::VarDecl &Container,
                         const OperandWindowFn &operandWindow,
                         const std::vector<GuardFact> &EnclosingConditions,
                         const clang::CompoundStmt *EnclosingBody,
                         clang::SourceLocation UseLoc,
                         const clang::SourceManager &SM) {
  if (DerivationInFlight::alreadyRunning(Container))
    return std::nullopt;
  DerivationInFlight Running(Container);

  AccumulationLoop Loop =
      findAccumulationLoop(Body, Container, UseLoc, SM);
  if (!Loop.Loop || !Loop.Source.Range)
    return std::nullopt;
  if (disturbedAfter(Body, Container, Loop.Loop, Loop.Loop->getBeginLoc(),
                     UseLoc, SM))
    return std::nullopt;
  // A MULTI-ARGUMENT emplace_back builds its element out of an argument
  // list rather than appending a named value, so what landed at a
  // position is not the source range's own element — a
  // `entries.emplace_back(k, v)` over a map appends a PAIR, whose
  // members are the two halves. The count reader still answers for such
  // a loop (one element lands per iteration whatever it is); this
  // ELEMENT reader has no appended expression to derive and declines.
  if (!Loop.AppendedValue)
    return std::nullopt;
  // A STRUCTURED BINDING name appended out of a map entry names ONE HALF
  // of it, and the source element set this reader derives is the mapped
  // half's. [associative.reqmts] makes the value_type
  // `pair<const key_type, mapped_type>` and [dcl.struct.bind] binds
  // position 0 to the key, position 1 to the mapped value — so a loop
  // appending the KEY (`keys.push_back(k)`) fills the sequence with
  // something the mapped set does not describe, and answering from it
  // would state a set the program never proved.
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          Loop.AppendedValue->IgnoreParenImpCasts()))
    if (const auto *Binding =
            clang::dyn_cast<clang::BindingDecl>(Ref->getDecl()))
      if (const auto *Decomposition =
              clang::dyn_cast_or_null<clang::DecompositionDecl>(
                  Binding->getDecomposedDecl())) {
        llvm::ArrayRef<clang::BindingDecl *> Names = Decomposition->bindings();
        if (Names.size() != 2 || Names[1] != Binding)
          return std::nullopt;
      }

  // A loop appending a container to ITSELF reads what it is writing, and
  // its source set is not one this reader can name.
  if (const auto *SourceRef = clang::dyn_cast<clang::DeclRefExpr>(
          Loop.Source.Range->IgnoreParenImpCasts()))
    if (SourceRef->getDecl() == &Container)
      return std::nullopt;

  std::optional<SignedWindow> SourceSet = sourceElementSet(
      Container.getASTContext(), Loop.Source.Range, operandWindow,
      EnclosingBody, UseLoc, EnclosingConditions);
  if (!SourceSet || SourceSet->Lo > SourceSet->Hi)
    return std::nullopt;

  SignedWindow Survivors = *SourceSet;
  if (Loop.Source.Predicate) {
    // [range.filter.view]: the view's iterators visit exactly the
    // elements for which the predicate holds, so a surviving element
    // satisfies it — and every bound the predicate states about its
    // parameter is a bound on every survivor. Read through the same
    // comparison table a guard on a plain name folds through.
    SingleReturnLambda Filter =
        readSingleReturnLambda(Loop.Source.Predicate);
    if (!Filter.Parameter)
      return std::nullopt;
    if (!narrowWindowByCondition(Filter.Returned, Filter.Parameter, Survivors))
      return std::nullopt;
    if (Survivors.Lo > Survivors.Hi)
      return std::nullopt;
  }

  // The loop appends one value per surviving element, each of them in
  // Survivors. WHICH survivor landed at output position K is not stated —
  // that depends on how many earlier elements the predicate admitted — so
  // there is no per-position list, only the set.
  SequenceElements Out;
  Out.Element = Survivors;
  Out.Length = 0;
  Out.FromWrite = true;
  return Out;
}

std::optional<SignedWindow>
accumulatedLengthWindow(const clang::Stmt &Body,
                        const clang::VarDecl &Container,
                        const OperandWindowFn &operandWindow,
                        const std::vector<GuardFact> &EnclosingConditions,
                        const clang::CompoundStmt *EnclosingBody,
                        clang::SourceLocation UseLoc,
                        const clang::SourceManager &SM) {
  AccumulationLoop Loop = findAccumulationLoop(Body, Container, UseLoc, SM);
  if (!Loop.Loop || !Loop.Source.Range)
    return std::nullopt;
  if (disturbedAfter(Body, Container, Loop.Loop, Loop.Loop->getBeginLoc(),
                     UseLoc, SM))
    return std::nullopt;

  // How many elements the SOURCE holds. A local's own construction states
  // it outright; otherwise a guard naming the source's own length does —
  // `if (v.size() == 5)` puts the count at exactly 5, and the loop can
  // append at most that many.
  std::optional<int64_t> SourceLength;
  if (std::optional<SequenceElements> SourceElements = sequenceElementWindow(
          Loop.Source.Range, operandWindow, EnclosingBody, UseLoc))
    if (!SourceElements->FromWrite)
      SourceLength = SourceElements->Length;
  if (!SourceLength) {
    if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Loop.Source.Range->IgnoreParenImpCasts()))
      if (const auto *Var = clang::dyn_cast<clang::ValueDecl>(Ref->getDecl())) {
        if (std::optional<SignedWindow> Length = sequenceLengthWindow(
                Var->getASTContext(), Var, EnclosingConditions, EnclosingBody,
                UseLoc))
          if (Length->Hi < std::numeric_limits<int64_t>::max())
            SourceLength = Length->Hi;
        // An ASSOCIATIVE source — `for (const auto& [k, v] : m)
        // keys.push_back(k);`. The loop runs once per element
        // ([stmt.ranged] over the container's own iterator range), so the
        // appended count is the map's element count, which a local map
        // built from nothing at literal keys states exactly. The sequence
        // length reader above serves only the indexable containers and
        // correctly answers nothing for a map, leaving this owed.
        if (!SourceLength)
          SourceLength = localMapElementCount(Body, *Var, UseLoc,
                                              Var->getASTContext()
                                                  .getSourceManager());
      }
  }
  if (!SourceLength)
    return std::nullopt;

  // Unfiltered, the loop appends one value per source element and the
  // count is the source's own. Filtered, [range.filter.view] yields a
  // subset, so the count is anywhere from none of them to all of them —
  // which the predicate does not narrow.
  if (!Loop.Source.Predicate)
    return SignedWindow{*SourceLength, *SourceLength,
                        std::vector<int64_t>{*SourceLength}};
  return SignedWindow{0, *SourceLength};
}

std::optional<SequenceElements>
concatenatedElementWindow(const clang::Stmt &Body,
                          const clang::VarDecl &Container,
                          const OperandWindowFn &operandWindow,
                          const clang::CompoundStmt *EnclosingBody,
                          clang::SourceLocation UseLoc,
                          const clang::SourceManager &SM) {
  if (DerivationInFlight::alreadyRunning(Container))
    return std::nullopt;
  DerivationInFlight Running(Container);

  // Every `Container.insert(Container.end(), src.begin(), src.end())`
  // before the read, in source order. All of them contribute: two
  // appends running in sequence leave the container holding its own
  // elements and both sources'.
  std::vector<const clang::CXXMemberCallExpr *> Appends;
  const clang::CXXMemberCallExpr *Last = nullptr;
  clang::SourceLocation LastLoc;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    if (const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(S)) {
      const clang::CXXMethodDecl *Method = Call->getMethodDecl();
      auto names = [&](const clang::Expr *E) {
        const auto *Ref =
            clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
        return Ref && Ref->getDecl() == &Container;
      };
      auto endpointOf = [&](const clang::Expr *Arg, llvm::StringRef Wanted)
          -> const clang::Expr * {
        const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(
            Arg->IgnoreParenImpCasts());
        if (!Member || Member->getNumArgs() != 0)
          return nullptr;
        const clang::CXXMethodDecl *M = Member->getMethodDecl();
        if (!M || simpleName(M) != Wanted)
          return nullptr;
        return Member->getImplicitObjectArgument();
      };
      if (Method && simpleName(Method) == "insert" &&
          Call->getNumArgs() == 3 && names(Call->getImplicitObjectArgument())) {
        // The position must be this container's own end() — an insert
        // anywhere else states positions this reader does not track, and
        // the element set would be the same but the per-position list is
        // never used here anyway.
        const clang::Expr *At = endpointOf(Call->getArg(0), "end");
        const clang::Expr *First = endpointOf(Call->getArg(1), "begin");
        const clang::Expr *LastArg = endpointOf(Call->getArg(2), "end");
        const auto *FirstRef =
            First ? clang::dyn_cast<clang::DeclRefExpr>(
                        First->IgnoreParenImpCasts())
                  : nullptr;
        const auto *LastRef =
            LastArg ? clang::dyn_cast<clang::DeclRefExpr>(
                          LastArg->IgnoreParenImpCasts())
                    : nullptr;
        if (At && names(At) && FirstRef && LastRef &&
            FirstRef->getDecl() == LastRef->getDecl()) {
          Appends.push_back(Call);
          if (!LastLoc.isValid() ||
              SM.isBeforeInTranslationUnit(LastLoc, Call->getBeginLoc())) {
            Last = Call;
            LastLoc = Call->getBeginLoc();
          }
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (Appends.empty() || !Last)
    return std::nullopt;
  if (disturbedAfter(Body, Container, Last, LastLoc, UseLoc, SM))
    return std::nullopt;

  // The container's OWN elements, from its construction. Read from the
  // declaration's initializer directly: the construction reader refuses
  // over a written container, and the insert is exactly the write it
  // refuses over — yet what the construction put there is still held, since
  // [vector.modifiers] states insert ADDS copies and removes nothing.
  if (!Container.hasInit())
    return std::nullopt;
  std::optional<SequenceElements> Own = sequenceElementWindow(
      Container.getInit(), operandWindow, EnclosingBody,
      Container.getLocation());
  if (!Own || Own->FromWrite)
    return std::nullopt;

  SignedWindow Joined = Own->Element;
  int64_t Length = Own->Length;
  for (const clang::CXXMemberCallExpr *Append : Appends) {
    const auto *Member = clang::dyn_cast<clang::CXXMemberCallExpr>(
        Append->getArg(1)->IgnoreParenImpCasts());
    if (!Member)
      return std::nullopt;
    const clang::Expr *Source = Member->getImplicitObjectArgument();
    std::optional<SequenceElements> Added = sequenceElementWindow(
        Source, operandWindow, EnclosingBody, Append->getBeginLoc());
    if (!Added || Added->FromWrite)
      return std::nullopt;
    Joined.Lo = std::min(Joined.Lo, Added->Element.Lo);
    Joined.Hi = std::max(Joined.Hi, Added->Element.Hi);
    // Two fully-known sets join to a fully-known one; either side missing
    // its scatter leaves the join a hull, the same floor every other join
    // in this tree keeps.
    if (Joined.Exact && Added->Element.Exact) {
      std::vector<int64_t> Union(*Joined.Exact);
      Union.insert(Union.end(), Added->Element.Exact->begin(),
                   Added->Element.Exact->end());
      std::sort(Union.begin(), Union.end());
      Union.erase(std::unique(Union.begin(), Union.end()), Union.end());
      Joined.Exact = std::move(Union);
    } else {
      Joined.Exact = std::nullopt;
    }
    if (llvm::AddOverflow(Length, Added->Length, Length))
      return std::nullopt;
  }

  // WHICH value sits at a named position after an append depends on how
  // many the source contributed, which is stated but not tracked
  // per-position here — so the element SET is the answer for any index,
  // exactly as it is after a transform. The LENGTH is exact.
  SequenceElements Out;
  Out.Element = Joined;
  Out.Length = Length;
  Out.FromWrite = true;
  return Out;
}

std::optional<SequenceElements>
setAlgebraElementWindow(const clang::Stmt &Body,
                        const clang::VarDecl &Container,
                        const OperandWindowFn &operandWindow,
                        const std::vector<GuardFact> &EnclosingConditions,
                        const clang::CompoundStmt *EnclosingBody,
                        clang::SourceLocation UseLoc,
                        const clang::SourceManager &SM) {
  if (DerivationInFlight::alreadyRunning(Container))
    return std::nullopt;
  DerivationInFlight Running(Container);

  // The LAST set operation writing into this container before the read.
  // A later one writes over what an earlier one left, and the clauses
  // state the resulting set of the operation that ran, so the last is the
  // one that answers.
  const clang::CallExpr *LastOp = nullptr;
  clang::SourceLocation LastLoc;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S)
      return;
    if (UseLoc.isValid() && S->getBeginLoc().isValid() &&
        SM.isBeforeInTranslationUnit(UseLoc, S->getBeginLoc()))
      return;
    if (const auto *Call = clang::dyn_cast<clang::CallExpr>(S)) {
      if (isSetAlgebraAlgorithm(algorithmCalleeName(Call))) {
        // The output is whichever argument is an inserter over THIS
        // container. Searched by shape rather than by a fixed position,
        // since the iterator spelling takes four range arguments before
        // it and the ranges spelling takes two.
        for (unsigned Index = 0; Index < algorithmArgCount(Call); ++Index) {
          if (outputIteratorTarget(algorithmArg(Call, Index)) == &Container) {
            if (!LastLoc.isValid() ||
                SM.isBeforeInTranslationUnit(LastLoc, Call->getBeginLoc())) {
              LastOp = Call;
              LastLoc = Call->getBeginLoc();
            }
            break;
          }
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  if (!LastOp)
    return std::nullopt;
  if (disturbedAfter(Body, Container, LastOp, LastLoc, UseLoc, SM))
    return std::nullopt;

  // The ITERATOR spelling — four range endpoints and then the output.
  // The ranges spelling passes two RANGE objects instead
  // ([alg.set.operations] declares both), whose members are named by the
  // range rather than by an endpoint pair, and is not read here.
  if (algorithmArgCount(LastOp) < 5)
    return std::nullopt;

  // The two INPUT ranges, each a whole `begin()`/`end()` pair over one
  // named container. A partial range holds a subsequence whose members
  // the clauses do not state, and an unnamed range has no facts at all.
  const clang::Expr *FirstBegin = algorithmArg(LastOp, 0);
  const clang::Expr *FirstEnd = algorithmArg(LastOp, 1);
  const clang::Expr *SecondBegin = algorithmArg(LastOp, 2);
  const clang::Expr *SecondEnd = algorithmArg(LastOp, 3);
  const clang::ValueDecl *First = endpointContainer(FirstBegin, "begin");
  const clang::ValueDecl *Second = endpointContainer(SecondBegin, "begin");
  if (!First || First != endpointContainer(FirstEnd, "end"))
    return std::nullopt;
  if (!Second || Second != endpointContainer(SecondEnd, "end"))
    return std::nullopt;
  const clang::Expr *FirstRange = endpointReceiver(FirstBegin, "begin");
  const clang::Expr *SecondRange = endpointReceiver(SecondBegin, "begin");
  // An operation reading the container it writes overlaps its own output,
  // which [set.union]/[set.intersection]/[set.difference] each exclude in
  // their Expects; nothing is stated about what it leaves behind.
  if (First == &Container || Second == &Container)
    return std::nullopt;

  const llvm::StringRef Algorithm = algorithmCalleeName(LastOp);

  // Both member lists named — the clauses state the resulting members
  // outright, so the output's list and its count are both exact.
  std::optional<std::vector<int64_t>> FirstMembers =
      namedMemberList(FirstRange, operandWindow, EnclosingBody, LastLoc);
  std::optional<std::vector<int64_t>> SecondMembers =
      namedMemberList(SecondRange, operandWindow, EnclosingBody, LastLoc);

  if (FirstMembers && SecondMembers) {
    std::vector<int64_t> Result;
    if (Algorithm == "set_union") {
      // [set.union]: "the set of elements that are present in one or both
      // of the ranges."
      Result = *FirstMembers;
      Result.insert(Result.end(), SecondMembers->begin(), SecondMembers->end());
      std::sort(Result.begin(), Result.end());
      Result.erase(std::unique(Result.begin(), Result.end()), Result.end());
    } else if (Algorithm == "set_intersection") {
      // [set.intersection]: "the set of elements that are present in both
      // of the ranges."
      std::set_intersection(FirstMembers->begin(), FirstMembers->end(),
                            SecondMembers->begin(), SecondMembers->end(),
                            std::back_inserter(Result));
    } else {
      // [set.difference]: "the set of elements that are present in the
      // range [first1, last1) but not [first2, last2)."
      std::set_difference(FirstMembers->begin(), FirstMembers->end(),
                          SecondMembers->begin(), SecondMembers->end(),
                          std::back_inserter(Result));
    }
    SequenceElements Out;
    Out.Length = static_cast<int64_t>(Result.size());
    Out.FromWrite = true;
    if (Result.empty()) {
      // An empty output holds no element at all: its LENGTH is stated
      // exactly, and there is no value a position read could answer
      // with. LengthOnly says so, so the element side declines rather
      // than answering from a set with no members in it.
      Out.Element = SignedWindow{0, 0, std::vector<int64_t>{}};
      Out.LengthOnly = true;
      return Out;
    }
    Out.Element = SignedWindow{Result.front(), Result.back(), Result};
    return Out;
  }

  // The member lists are not both named. One arm still answers: a UNION
  // whose second range is empty holds the first range's own elements,
  // unchanged — "the set of elements that are present in one or both of
  // the ranges" is the first range's set when the second contributes
  // none. So the output's COUNT is the first's own count, which a guard
  // naming that count states even though no member was ever named.
  if (Algorithm != "set_union")
    return std::nullopt;
  if (!isEmptyRange(SecondRange, operandWindow, EnclosingConditions,
                    EnclosingBody, LastLoc, Body, LastLoc, SM))
    return std::nullopt;
  std::optional<int64_t> FirstCount =
      namedMemberCount(FirstRange, operandWindow, EnclosingConditions,
                       EnclosingBody, LastLoc);
  if (!FirstCount)
    return std::nullopt;

  // The count is stated; WHICH values sit there is not, since nothing
  // named the first range's members. LengthOnly says exactly that, so a
  // caller reading a POSITION declines rather than answering from an
  // Element this arm never derived.
  SequenceElements Out;
  Out.Length = *FirstCount;
  Out.FromWrite = true;
  Out.LengthOnly = true;
  Out.Element = SignedWindow{0, 0, std::vector<int64_t>{}};
  return Out;
}

std::optional<SignedWindow>
entriesPairSecondWindow(const clang::Stmt &Body,
                        const clang::VarDecl &Container, int64_t Index,
                        const OperandWindowFn &operandWindow,
                        clang::SourceLocation UseLoc,
                        const clang::SourceManager &SM) {
  if (Index < 0)
    return std::nullopt;
  if (DerivationInFlight::alreadyRunning(Container))
    return std::nullopt;
  DerivationInFlight Running(Container);

  // The loop that filled this sequence, and the MAP it ran over.
  AccumulationLoop Loop = findAccumulationLoop(Body, Container, UseLoc, SM);
  if (!Loop.Loop || !Loop.Source.Range || Loop.Source.Predicate)
    return std::nullopt;
  if (disturbedAfter(Body, Container, Loop.Loop, Loop.Loop->getBeginLoc(),
                     UseLoc, SM))
    return std::nullopt;
  const auto *SourceRef =
      clang::dyn_cast<clang::DeclRefExpr>(Loop.Source.Range->IgnoreParenImpCasts());
  if (!SourceRef)
    return std::nullopt;
  const clang::ValueDecl *Map = SourceRef->getDecl();
  if (!Map)
    return std::nullopt;
  // An ORDERED map, whose iteration order [map.overview] fixes as
  // `less<Key>`. An unordered_map's own [unord.req] leaves the order
  // unspecified, so no position of the sequence is named by a key and
  // this reader answers nothing for it.
  const clang::CXXRecordDecl *MapRecord = Map->getType()
                                              .getCanonicalType()
                                              .getNonReferenceType()
                                              ->getAsCXXRecordDecl();
  if (!MapRecord)
    return std::nullopt;
  if (MapRecord->getQualifiedNameAsString() != "std::map")
    return std::nullopt;

  // The keys the map holds, in the order it iterates them.
  // [associative.reqmts] makes an ordered container's iteration follow
  // its comparison object and [map.overview] fixes that as `less<Key>`,
  // so literalKeysOfLocalMap hands them back SORTED — which is the order
  // [stmt.ranged] visits them in and therefore the order the appends
  // left them in. Position I of the sequence is the I-th sorted key's
  // entry.
  std::optional<std::vector<std::string>> Keys =
      literalKeysOfLocalMap(Body, *Map, Loop.Loop->getBeginLoc(), SM);
  if (!Keys || Index >= static_cast<int64_t>(Keys->size()))
    return std::nullopt;

  // The MAPPED half of that entry — [map.overview] makes the sequence's
  // element a `pair<const Key, T>` and [pairs.pair] makes `.second` its
  // T, so the value at this position is what the map holds at this key.
  // The write that stored it states it exactly ([map.access] plus
  // [expr.ass]).
  //
  // The two readers spell a key differently and the spellings are
  // converted here rather than left to collide silently:
  // literalKeysOfLocalMap answers a key's own BYTES (its keys flow into
  // the string judgment as values), while lastWriteToKey compares
  // against keyLiteralOf's equivalence-class name, which prefixes the
  // kind. Only string-literal keys reach the first reader, so the class
  // name for one is its bytes under the "s:" prefix.
  const std::string Named =
      "s:" + (*Keys)[static_cast<size_t>(Index)];
  const clang::Expr *Written =
      lastWriteToKey(Body, *Map, Named, Loop.Loop->getBeginLoc(), SM);
  if (!Written)
    return std::nullopt;
  return operandWindow(Written->IgnoreParenImpCasts());
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
