#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DeclaredJudgment/FlowFacts/ReadGuards.h"
#include "DeclaredRefinement.h"
#include "DeclNames.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <functional>
#include <limits>
#include <optional>

namespace clang::tidy::refined {
namespace declared_judgment {
namespace {

// peelReadWrappers, peelReadWrappersAndCasts and namedValue moved to
// ReadGuards.h — the same peels every pure-read reader takes, now that
// a second family of reads (a chrono duration's own count) needs them.

/// True when Record is one of the sequence containers this reader
/// serves. std::vector and std::array are A7's own two
/// ([vector], [array]); std::deque and std::inplace_vector meet the
/// same sequence requirements ([sequence.reqmts]) and index the same
/// way, so the same read serves them.
bool isSequenceContainerName(llvm::StringRef Name) {
  return Name == "std::vector" || Name == "std::array" ||
         Name == "std::deque" || Name == "std::inplace_vector" ||
         // A std::span is a VIEW rather than an owner, but it indexes
         // exactly the same way: [span.elem] gives `operator[](i)` the
         // value `*(data() + i)`, and [span.overview] states the element
         // type as the view's own first template argument. So an element
         // read through a span answers from the same two steps every
         // other sequence read does.
         Name == "std::span";
}

const clang::CXXRecordDecl *recordOf(clang::QualType QT) {
  return QT.getCanonicalType().getNonReferenceType()->getAsCXXRecordDecl();
}

bool isSequenceContainerType(clang::QualType QT) {
  const clang::CXXRecordDecl *Record = recordOf(QT);
  return Record && isSequenceContainerName(Record->getQualifiedNameAsString());
}

/// The element type a sequence container name holds — the container's
/// first template argument. Read from the SUGARED spelling first (a
/// `std::vector<Age>`'s own written argument keeps the `Age` alias
/// readDeclaredValidator recognizes) and only then from the canonical
/// specialization, since canonicalization strips the alias down to the
/// bare `rfl::Validator<...>` spelling. The same two-step
/// containedTypeOf (OptionalDeref.cpp) takes for std::optional<T>.
std::optional<clang::QualType> elementTypeOf(const clang::ValueDecl *Container) {
  clang::QualType Declared = Container->getType().getNonReferenceType();
  // A raw C array's element type is the array type's own.
  if (const auto *Array =
          Declared.getCanonicalType()->getAsArrayTypeUnsafe())
    return Array->getElementType();
  if (const auto *Specialized =
          Declared->getAs<clang::TemplateSpecializationType>())
    if (Specialized->template_arguments().size() > 0 &&
        Specialized->template_arguments()[0].getKind() ==
            clang::TemplateArgument::Type)
      return Specialized->template_arguments()[0].getAsType();
  const auto *Specialization =
      clang::dyn_cast_or_null<clang::ClassTemplateSpecializationDecl>(
          recordOf(Declared));
  if (!Specialization || Specialization->getTemplateArgs().size() == 0)
    return std::nullopt;
  const clang::TemplateArgument &Element = Specialization->getTemplateArgs()[0];
  if (Element.getKind() != clang::TemplateArgument::Type)
    return std::nullopt;
  return Element.getAsType();
}

/// Declared in SequenceRead.h, where the clause it reads is recorded.
/// The anonymous namespace closes around the definition and reopens
/// after it, so the name has EXTERNAL linkage — the array-length
/// judgment asks the same reader — while every helper before and after
/// stays file-local.
} // namespace

std::optional<int64_t> fixedLengthOf(const clang::ValueDecl *Container) {
  clang::QualType Declared = Container->getType().getNonReferenceType();
  if (const auto *Constant = clang::dyn_cast_or_null<clang::ConstantArrayType>(
          Declared.getCanonicalType()->getAsArrayTypeUnsafe()))
    return Constant->getSize().getSExtValue();
  const clang::CXXRecordDecl *Record = recordOf(Declared);
  if (!Record || Record->getQualifiedNameAsString() != "std::array")
    return std::nullopt;
  const auto *Specialization =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Specialization || Specialization->getTemplateArgs().size() < 2)
    return std::nullopt;
  const clang::TemplateArgument &Extent = Specialization->getTemplateArgs()[1];
  if (Extent.getKind() != clang::TemplateArgument::Integral)
    return std::nullopt;
  return Extent.getAsIntegral().getSExtValue();
}

namespace {

/// The window a type carries as a flowing value: its own integer range,
/// or — when it is a declared refinement (`Age`) — that refinement's
/// declared window. The same two-step every other FlowFacts reader
/// takes for a possibly-refined element/member type.
std::optional<SignedWindow> windowOfType(clang::ASTContext &Context,
                                         clang::QualType T,
                                         clang::SourceRange Range) {
  clang::QualType Bare = T.getNonReferenceType().getUnqualifiedType();
  if (std::optional<SignedWindow> Plain = signedIntegerWindow(Context, Bare))
    return Plain;
  if (std::optional<DeclaredRefinement> Declared =
          readDeclaredValidator(Context, Bare, Range))
    if (!Declared->UnderlyingType.isNull() &&
        Declared->UnderlyingType->isIntegerType())
      return declaredNumericWindow(Context, Declared->UnderlyingType,
                                   Declared->Constraints);
  // A DEPENDENT-NAME spelling — `tuple_element<0, tuple<Age, Wide>>::type`
  // — names the very same type through sugar the validator reader does
  // not look through, so the same question is asked of the canonical
  // spelling. The canonical form strips the `Age` alias down to the bare
  // `rfl::Validator<int, Minimum<0>, Maximum<150>>`, which states the same
  // window.
  clang::QualType Canonical =
      Bare.getCanonicalType().getNonReferenceType().getUnqualifiedType();
  if (Canonical == Bare)
    return std::nullopt;
  if (std::optional<SignedWindow> Plain =
          signedIntegerWindow(Context, Canonical))
    return Plain;
  if (std::optional<DeclaredRefinement> Declared =
          readDeclaredValidator(Context, Canonical, Range))
    if (!Declared->UnderlyingType.isNull() &&
        Declared->UnderlyingType->isIntegerType())
      return declaredNumericWindow(Context, Declared->UnderlyingType,
                                   Declared->Constraints);
  return std::nullopt;
}

/// The window a type carries as a DECLARED REFINEMENT only — `Age`'s
/// [0, 150], never a bare `int32_t`'s own numeric range. This is the
/// half of windowOfType that survives a write to the container: a
/// `std::vector<Age>` element is in Age's set whatever statement put it
/// there, because the element TYPE says so, while a
/// `std::vector<int32_t>` element written by `std::fill` carries only
/// what the fill wrote.
std::optional<SignedWindow> refinementWindowOfType(clang::ASTContext &Context,
                                                   clang::QualType T,
                                                   clang::SourceRange Range) {
  clang::QualType Bare = T.getNonReferenceType().getUnqualifiedType();
  if (signedIntegerWindow(Context, Bare))
    return std::nullopt;
  if (std::optional<DeclaredRefinement> Declared =
          readDeclaredValidator(Context, Bare, Range))
    if (!Declared->UnderlyingType.isNull() &&
        Declared->UnderlyingType->isIntegerType())
      return declaredNumericWindow(Context, Declared->UnderlyingType,
                                   Declared->Constraints);
  return std::nullopt;
}

/// True when the two element reads name the SAME value — same
/// container, same literal index, same field. A guard about `v[0]` says
/// nothing about `v[1]`, and one about `xs[0].value_` says nothing
/// about a different member of the same element.
bool isSameElementRead(const clang::Expr *E, const SequenceElementRead &Read) {
  SequenceElementRead Other = sequenceElementTarget(E);
  return Other.Container && Other.Container == Read.Container &&
         Other.Index == Read.Index && Other.Field == Read.Field;
}

/// True when E is `Container.size()` for the SAME named container.
bool isSameLengthRead(const clang::Expr *E, const clang::ValueDecl *Container) {
  return Container && sequenceLengthTarget(E) == Container;
}

/// The container a `c.empty()` call names, or nullptr. Its own clause
/// makes it a LENGTH statement: [container.reqmts] (containers.tex
/// lines 585-597) gives `c.empty()` the value `c.begin() == c.end()`,
/// so it is true exactly when the length is 0 — which makes `!c.empty()`
/// the portable "length >= 1" guard, and one no comparison-against-a-
/// literal reader would ever see, since it names no literal at all.
const clang::ValueDecl *emptyCallTarget(const clang::Expr *E) {
  const auto *Call =
      clang::dyn_cast<clang::CXXMemberCallExpr>(peelReadWrappers(E));
  if (!Call || Call->getNumArgs() != 0)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || simpleName(Method) != "empty")
    return nullptr;
  const clang::Expr *Receiver = Call->getImplicitObjectArgument();
  if (!isSequenceContainerType(Receiver->getType()))
    return nullptr;
  return namedValue(Receiver);
}

/// True when the two slot reads name the SAME value — same container,
/// same slot, same field.
bool isSameSlotRead(const clang::Expr *E, const SlotRead &Read) {
  SlotRead Other = slotReadTarget(E);
  return Other.Container && Other.Container == Read.Container &&
         Other.Slot == Read.Slot && Other.Field == Read.Field;
}

// applyReadComparisonBound and foldGuards moved to ReadGuards.h — the
// one comparison table and the one `&&` descent every pure-read reader
// folds its guards with.

/// A `std::ranges::all_of(v, [](T x) { return <bounds on x>; })` guard
/// over the SAME container: [alg.all.of] (algorithms.tex lines
/// 4420-4424) returns true only when the predicate holds "for every
/// iterator i in the range", so a held all_of states its predicate of
/// EVERY element — index 0 among them. The lambda's own returned
/// expression, read against its parameter, is that predicate, and the
/// window it states is the window every element carries.
///
/// Narrows nothing when the call is not that shape: a named predicate
/// (no body to read here), a projection, or a lambda whose body is not
/// a single return of bounds on its parameter.
void applyAllOfGuard(const clang::Expr *Cond, const clang::ValueDecl *Container,
                     SignedWindow &Window) {
  const auto *Call = clang::dyn_cast<clang::CallExpr>(peelReadWrappers(Cond));
  if (!Call)
    return;
  // Read through algorithmCalleeName, not through the callee's own
  // identifier: `std::ranges::all_of` is a NIEBLOID
  // ([algorithms.requirements]/2), so its callee decl is an unnamed
  // `operator()` and the name lives on the object at the call site. Asking
  // the decl directly made every ranges-spelled all_of guard invisible,
  // which left `v[0]` inside `if (all_of(v, x > 0 && x <= 150))` carrying
  // int32_t's whole range — a set the guard already disproved, and one
  // that refuses values the program admits.
  if (algorithmCalleeName(Call) != "all_of")
    return;
  const unsigned ArgCount = algorithmArgCount(Call);
  if (ArgCount < 2)
    return;
  // Both spellings [alg.all.of] declares state the same thing about the
  // same elements: `ranges::all_of(v, pred)` names the container itself,
  // and `std::all_of(v.begin(), v.end(), pred)` names it through its own
  // whole-range iterator pair. Either way the predicate is the LAST
  // argument.
  const clang::Expr *RangeArg = algorithmArg(Call, 0);
  if (!RangeArg)
    return;
  bool NamesContainer = namedValue(RangeArg) == Container;
  if (!NamesContainer && ArgCount >= 3) {
    auto endpoint = [&](const clang::Expr *Arg, llvm::StringRef Wanted) {
      if (!Arg)
        return false;
      const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          peelReadWrappers(Arg));
      if (!MemberCall || MemberCall->getNumArgs() != 0)
        return false;
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      if (!Method || simpleName(Method) != Wanted)
        return false;
      return namedValue(MemberCall->getImplicitObjectArgument()) == Container;
    };
    NamesContainer = (endpoint(algorithmArg(Call, 0), "begin") ||
                      endpoint(algorithmArg(Call, 0), "cbegin")) &&
                     (endpoint(algorithmArg(Call, 1), "end") ||
                      endpoint(algorithmArg(Call, 1), "cend"));
  }
  if (!NamesContainer)
    return;

  // The predicate argument, down to the lambda's own call operator. The
  // ranges spelling carries a DEFAULTED PROJECTION after the predicate
  // ([alg.all.of]'s own `Proj proj = {}`), which arrives as a further
  // argument, so the last argument is not always the predicate — the
  // lambda is found by shape among the algorithm's own arguments instead.
  const clang::LambdaExpr *Lambda = nullptr;
  for (unsigned I = 0; I < ArgCount; ++I) {
    const clang::Expr *Arg = algorithmArg(Call, I);
    if (!Arg)
      continue;
    if (const auto *Found =
            clang::dyn_cast<clang::LambdaExpr>(peelCallableWrappers(Arg))) {
      // Exactly one readable callable may appear: a written projection
      // would be a second, and which of the two is the predicate is not
      // decidable by shape, so a second declines rather than guessing.
      if (Lambda)
        return;
      Lambda = Found;
    }
  }
  if (!Lambda)
    return;
  const clang::CXXMethodDecl *Body = Lambda->getCallOperator();
  if (!Body || !Body->hasBody() || Body->getNumParams() != 1)
    return;
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body->getBody());
  if (!Compound || Compound->size() != 1)
    return;
  const auto *Return = clang::dyn_cast<clang::ReturnStmt>(Compound->body_front());
  if (!Return || !Return->getRetValue())
    return;

  // The lambda's parameter stands for the element; every bound the
  // returned expression states about it is a bound on every element.
  const clang::ValueDecl *Element = Body->getParamDecl(0);
  foldGuards({GuardFact{Return->getRetValue(), /*Truth=*/true}},
             [&](const clang::Expr *E) { return namedValue(E) == Element; },
             Window);
}

/// A UNIVERSAL guard written as a FLAG LOOP rather than as `all_of`:
///
///   bool all_in_range = true;
///   for (int32_t x : v) {
///     if (x < 0 || x > 9) { all_in_range = false; }
///   }
///   if (all_in_range) { ... v[0] ... }
///
/// This states exactly what `std::ranges::all_of(v, [](auto x) { return
/// !(x < 0 || x > 9); })` states, and states it by the same argument: the
/// loop visits every element of the range ([stmt.ranged] iterates from
/// begin() to end()), the flag starts true, and the ONLY write to it sets
/// it false on an element satisfying the escape condition — so the flag
/// being true at the guard means no element satisfied it, which is a
/// bound on every element. Reading it as nothing left a fully-stated
/// element set unavailable wherever a program spells its universal
/// quantifier as a loop, which is the ordinary spelling in code written
/// before <ranges>.
///
/// The window is derived by folding the NEGATION of the escape condition
/// over the loop variable, through the same comparison table every other
/// guard folds through: `!(x < 0 || x > 9)` is `x >= 0 && x <= 9`.
///
/// Narrows nothing unless every part of the shape holds: Cond is a bare
/// read of a bool local; that local is initialized to `true`; exactly one
/// statement writes it, and that statement is `flag = false` inside the
/// then-branch of an `if` whose own body is only that assignment, inside a
/// range-for over THIS container whose body is only that `if`.
void applyFlagLoopGuard(const clang::Expr *Cond,
                        const clang::ValueDecl *Container,
                        const clang::CompoundStmt *Body, SignedWindow &Window) {
  if (!Body)
    return;
  // The guard must be a bare read of a bool local.
  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(peelReadWrappers(Cond));
  if (!Ref || !Ref->getType()->isBooleanType())
    return;
  const auto *Flag = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Flag || !Flag->isLocalVarDecl() || clang::isa<clang::ParmVarDecl>(Flag) ||
      !Flag->hasInit())
    return;
  // Its seed must be `true` — a flag seeded false says nothing at all
  // about the elements when it reads true, since the loop only ever
  // clears it.
  {
    bool Seed = false;
    if (!Flag->getInit()->EvaluateAsBooleanCondition(
            Seed, Flag->getASTContext()) ||
        !Seed)
      return;
  }

  // Every write to the flag anywhere in the body. Exactly one is allowed,
  // and it must be the loop's own `flag = false`.
  const clang::BinaryOperator *OnlyWrite = nullptr;
  int Writes = 0;
  std::function<void(const clang::Stmt *)> countWrites =
      [&](const clang::Stmt *S) {
        if (!S)
          return;
        if (const auto *Assign = clang::dyn_cast<clang::BinaryOperator>(S);
            Assign && Assign->isAssignmentOp()) {
          if (namedValue(Assign->getLHS()) == Flag) {
            ++Writes;
            OnlyWrite = Assign;
          }
        }
        // A compound assignment or an increment on a bool, or its address
        // taken, is a write this reader does not model — count it so the
        // single-write test below refuses.
        if (const auto *Unary = clang::dyn_cast<clang::UnaryOperator>(S))
          if (Unary->getOpcode() == clang::UO_AddrOf &&
              namedValue(Unary->getSubExpr()) == Flag)
            ++Writes;
        for (const clang::Stmt *Child : S->children())
          countWrites(Child);
      };
  countWrites(Body);
  if (Writes != 1 || !OnlyWrite ||
      OnlyWrite->getOpcode() != clang::BO_Assign)
    return;
  {
    bool Cleared = true;
    if (!OnlyWrite->getRHS()->EvaluateAsBooleanCondition(
            Cleared, Flag->getASTContext()) ||
        Cleared)
      return;
  }

  // Find the range-for over THIS container whose body is one `if
  // (<escape>) { flag = false; }`, and read the escape condition.
  const clang::Expr *Escape = nullptr;
  const clang::VarDecl *LoopVar = nullptr;
  std::function<void(const clang::Stmt *)> findLoop = [&](const clang::Stmt *S) {
    if (!S || Escape)
      return;
    if (const auto *For = clang::dyn_cast<clang::CXXForRangeStmt>(S)) {
      if (namedValue(For->getRangeInit()) == Container && For->getLoopVariable()) {
        const clang::Stmt *LoopBody = For->getBody();
        if (const auto *Compound =
                clang::dyn_cast<clang::CompoundStmt>(LoopBody))
          LoopBody = Compound->size() == 1 ? Compound->body_front() : nullptr;
        const auto *If = clang::dyn_cast_or_null<clang::IfStmt>(LoopBody);
        if (If && If->getCond() && !If->getElse()) {
          const clang::Stmt *Then = If->getThen();
          if (const auto *Compound =
                  clang::dyn_cast_or_null<clang::CompoundStmt>(Then))
            Then = Compound->size() == 1 ? Compound->body_front() : nullptr;
          // The one statement inside must be the very write counted above,
          // so nothing else in the program clears the flag.
          if (Then == OnlyWrite) {
            Escape = If->getCond();
            LoopVar = For->getLoopVariable();
          }
        }
      }
    }
    for (const clang::Stmt *Child : S->children())
      findLoop(Child);
  };
  findLoop(Body);
  if (!Escape || !LoopVar)
    return;

  // The flag is true exactly when NO element satisfied the escape
  // condition — so every element satisfies its NEGATION, which is the
  // bound. That is precisely the false side of the escape condition, and
  // narrowWindowByConditionFalse is the reader for it: De Morgan over the
  // `||` gives both complements, so `x < 0 || x > 9` reading false proves
  // `x >= 0` and `x <= 9`.
  SignedWindow Bounded = Window;
  if (!narrowWindowByConditionFalse(Escape, LoopVar, Bounded))
    return;
  if (Bounded.Lo > Bounded.Hi)
    return;
  Window = Bounded;
}

/// A `v == std::vector<T>{1, 2}` whole-sequence equality guard:
/// [container.requirements.general] gives `a == b` the value
/// `equal(a.begin(), a.end(), b.begin(), b.end())` — the two sequences
/// hold the same values in the same order — so a held equality names
/// the container's elements EXACTLY. Position K's own value is then the
/// K-th member of the literal, a singleton.
///
/// std::nullopt when the guard is not that shape over this container,
/// or when any element of the literal is not an integer literal.
/// Truth says which arm the read sits in, so the guard that establishes
/// the equality is `v == literal` held TRUE or `v != literal` held
/// FALSE — [expr.eq] makes the two operators exact complements over the
/// same operands, so the false arm of the inequality states the equality
/// itself. Both spellings are read here.
std::optional<int64_t> equalityGuardElement(const clang::Expr *Cond,
                                            bool Truth,
                                            const clang::ValueDecl *Container,
                                            int64_t Index) {
  const clang::Expr *Stripped = peelReadWrappers(Cond);
  const clang::Expr *Lhs = nullptr;
  const clang::Expr *Rhs = nullptr;
  bool IsEquality = false;
  if (const auto *Call =
          clang::dyn_cast<clang::CXXOperatorCallExpr>(Stripped)) {
    if (Call->getNumArgs() != 2)
      return std::nullopt;
    if (Call->getOperator() == clang::OO_EqualEqual)
      IsEquality = true;
    else if (Call->getOperator() == clang::OO_ExclaimEqual)
      IsEquality = false;
    else
      return std::nullopt;
    Lhs = Call->getArg(0);
    Rhs = Call->getArg(1);
  } else if (const auto *Rewritten =
                 clang::dyn_cast<clang::CXXRewrittenBinaryOperator>(
                     Stripped)) {
    if (Rewritten->getOperator() == clang::BO_EQ)
      IsEquality = true;
    else if (Rewritten->getOperator() == clang::BO_NE)
      IsEquality = false;
    else
      return std::nullopt;
    Lhs = Rewritten->getLHS();
    Rhs = Rewritten->getRHS();
  } else {
    return std::nullopt;
  }
  // The equality holds when `==` is true or `!=` is false; in the other
  // two combinations the guard states only that the sequence DIFFERS
  // somewhere, which names no position's value.
  if (IsEquality != Truth)
    return std::nullopt;

  const clang::Expr *Literal = nullptr;
  if (namedValue(Lhs) == Container)
    Literal = Rhs;
  else if (namedValue(Rhs) == Container)
    Literal = Lhs;
  if (!Literal)
    return std::nullopt;

  std::optional<std::vector<int64_t>> Members =
      localArrayLiteralMembers(peelReadWrappers(Literal));
  if (!Members || Index < 0 ||
      Index >= static_cast<int64_t>(Members->size()))
    return std::nullopt;
  return (*Members)[static_cast<size_t>(Index)];
}

} // namespace

SequenceElementRead sequenceElementTarget(const clang::Expr *E) {
  const clang::Expr *Peeled = peelReadWrappers(E);

  // `xs[0].value_` — a MemberExpr whose base is the element read. Read
  // first, so the field is carried alongside the element it belongs to.
  const clang::ValueDecl *Field = nullptr;
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Peeled)) {
    if (!Member->isArrow()) {
      Field = clang::dyn_cast<clang::ValueDecl>(Member->getMemberDecl());
      Peeled = peelReadWrappers(Member->getBase());
    }
  }

  const clang::Expr *Base = nullptr;
  const clang::Expr *Index = nullptr;
  // A CLASS-typed receiver's `[]` is an overloaded operator, so a
  // CXXOperatorCallExpr — never the built-in ArraySubscriptExpr node,
  // which represents only a raw pointer/array subscript.
  if (const auto *Call = clang::dyn_cast<clang::CXXOperatorCallExpr>(Peeled)) {
    if (Call->getOperator() == clang::OO_Subscript &&
        Call->getNumArgs() == 2) {
      Base = Call->getArg(0);
      Index = Call->getArg(1);
    }
  } else if (const auto *Sub =
                 clang::dyn_cast<clang::ArraySubscriptExpr>(Peeled)) {
    Base = Sub->getBase();
    Index = Sub->getIdx();
  } else if (const auto *At =
                 clang::dyn_cast<clang::CXXMemberCallExpr>(Peeled)) {
    // `v.at(K)` — [sequence.reqmts] gives `at(n)` the same element
    // `operator[](n)` names, so the two spellings read alike.
    const clang::CXXMethodDecl *Method = At->getMethodDecl();
    if (Method && simpleName(Method) == "at" && At->getNumArgs() == 1) {
      Base = At->getImplicitObjectArgument();
      Index = At->getArg(0);
    }
  }
  if (!Base || !Index)
    return {};

  const clang::ValueDecl *Container = namedValue(Base);
  if (!Container)
    return {};
  clang::QualType ContainerType = Container->getType().getNonReferenceType();
  if (!isSequenceContainerType(ContainerType) &&
      !ContainerType.getCanonicalType()->isArrayType())
    return {};

  std::optional<int64_t> Position =
      integerLiteralValue(Index->IgnoreParenCasts());
  if (!Position)
    return {};

  SequenceElementRead Read;
  Read.Container = Container;
  Read.Index = *Position;
  Read.Field = Field;
  return Read;
}

std::optional<SignedWindow>
universalElementGuardWindow(const clang::ValueDecl *Container,
                            const SignedWindow &Seed,
                            const std::vector<GuardFact> &EnclosingConditions,
                            const clang::CompoundStmt *Body) {
  if (!Container)
    return std::nullopt;
  SignedWindow Window = Seed;
  // Descended through `&&`, since `!v.empty() && all_of(...)` is the
  // natural spelling and `&&` is left-associative, so the last conjunct's
  // own left operand is itself a conjunction.
  std::function<void(const clang::Expr *)> fold = [&](const clang::Expr *E) {
    const clang::Expr *Stripped = E->IgnoreParenImpCasts();
    if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
        Bin && Bin->getOpcode() == clang::BO_LAnd) {
      fold(Bin->getLHS());
      fold(Bin->getRHS());
      return;
    }
    applyAllOfGuard(E, Container, Window);
    // The same universal statement written as a FLAG LOOP rather than as
    // `all_of` — the ordinary spelling in code written before <ranges>,
    // and one that states exactly as much.
    applyFlagLoopGuard(E, Container, Body, Window);
  };
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth && Fact.Cond)
      fold(Fact.Cond);
  if (Window.Lo == Seed.Lo && Window.Hi == Seed.Hi)
    return std::nullopt;
  if (Window.Lo > Window.Hi)
    return std::nullopt;
  return Window;
}

std::optional<SignedWindow>
sequenceElementWindow(clang::ASTContext &Context,
                      const SequenceElementRead &Read,
                      const std::vector<GuardFact> &EnclosingConditions,
                      const clang::CompoundStmt *Body,
                      clang::SourceLocation UseLoc) {
  if (!Read.Container)
    return std::nullopt;
  std::optional<clang::QualType> Element = elementTypeOf(Read.Container);
  if (!Element)
    return std::nullopt;

  // A LOCAL container a statement before this read has written holds
  // whatever that statement put there — `std::fill`, `std::ranges::sort`,
  // `std::iota`, a transform writing through `v.begin()`, a `v[2] = x`.
  // The element type's own range is then not a set the program proved,
  // and refusing a value against it is a wrong answer. Two things still
  // state the set over a written container, because neither reads the
  // contents: an enclosing guard naming this very read, and the element
  // type's own DECLARED refinement (`std::vector<Age>` bounds every
  // element to Age whatever is written into it). With neither, this
  // declines. A parameter is left alone: no statement in this body
  // established its contents, so its declared element type is the
  // honest bound.
  bool Written = false;
  if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Read.Container);
      Local && Body && Local->isLocalVarDecl())
    Written = sequenceWrittenBefore(*Body, *Local, UseLoc,
                                    Context.getSourceManager());

  // The element type's own DECLARED refinement, when it has one. This is
  // the only part of the type that still speaks for a WRITTEN container.
  std::optional<SignedWindow> ElementRefinement = refinementWindowOfType(
      Context, *Element, Read.Container->getSourceRange());

  // With a field named, the flowing value is that FIELD's own type —
  // a refined element's stored value (`Age::value_` is int32_t). With
  // no field, it is the element type itself, refinement and all.
  std::optional<SignedWindow> Window;
  if (Read.Field) {
    Window = windowOfType(Context, Read.Field->getType(),
                          Read.Field->getSourceRange());
    // A refined element read through its stored field still carries the
    // element's DECLARED set, which is narrower than the field's own
    // integer range — `std::vector<Wide>`'s `xs[0].value_` is [0, 200],
    // not all of int32_t. Read the element's own refinement and
    // intersect, so the tighter, true claim wins.
    if (std::optional<SignedWindow> Refined =
            windowOfType(Context, *Element, Read.Container->getSourceRange())) {
      if (!Window) {
        Window = Refined;
      } else {
        Window->Lo = std::max(Window->Lo, Refined->Lo);
        Window->Hi = std::min(Window->Hi, Refined->Hi);
      }
    }
  } else {
    Window = windowOfType(Context, *Element, Read.Container->getSourceRange());
  }
  if (!Window)
    return std::nullopt;

  // Over a WRITTEN container the plain type range says nothing, so the
  // seed collapses to whatever the element's own refinement states — and
  // to nothing at all when it states none. What a guard adds below is
  // then the whole of the answer, and a written container with neither a
  // refinement nor a guard declines rather than serving the type range.
  bool SeededFromRefinement = false;
  if (Written) {
    if (ElementRefinement && !Read.Field) {
      Window = ElementRefinement;
      SeededFromRefinement = true;
    } else {
      // Widest possible, so only a guard can bring it anywhere; if none
      // does, the check below declines.
      Window = SignedWindow{std::numeric_limits<int64_t>::min(),
                            std::numeric_limits<int64_t>::max()};
    }
  }
  const SignedWindow Seed = *Window;

  // A whole-sequence equality guard names this position's value
  // EXACTLY, so it answers before any bound is folded — nothing a
  // comparison could add narrows a singleton further. Only for a bare
  // element read: a field off the element is not the element itself.
  if (!Read.Field) {
    for (const GuardFact &Fact : EnclosingConditions) {
      if (std::optional<int64_t> Member = equalityGuardElement(
              Fact.Cond, Fact.Truth, Read.Container, Read.Index))
        return SignedWindow{*Member, *Member, std::vector<int64_t>{*Member}};
    }
  }

  foldGuards(EnclosingConditions,
             [&](const clang::Expr *E) { return isSameElementRead(E, Read); },
             *Window);

  // A universal guard states its predicate of EVERY element, so it
  // bounds this one too — descended through `&&` alongside the
  // per-position conjuncts above, since `!v.empty() && all_of(...)` is
  // the natural spelling and `&&` is left-associative.
  if (!Read.Field) {
    if (std::optional<SignedWindow> Universal = universalElementGuardWindow(
            Read.Container, *Window, EnclosingConditions, Body))
      Window = Universal;
  }

  // A written container whose window no guard touched, and whose element
  // type carries no refinement of its own, has no derived set here — the
  // statement that wrote it is what states the contents, and this reader
  // does not read statements. Declining is the answer; the seed it would
  // otherwise return is the element type's range, which the write made
  // untrue.
  if (Written && !SeededFromRefinement && Window->Lo == Seed.Lo &&
      Window->Hi == Seed.Hi)
    return std::nullopt;

  if (Window->Lo > Window->Hi)
    return std::nullopt;

  return Window;
}

const clang::ValueDecl *sequenceLengthTarget(const clang::Expr *E) {
  const auto *Call = clang::dyn_cast<clang::CXXMemberCallExpr>(
      peelReadWrappersAndCasts(E));
  if (!Call)
    return nullptr;
  const clang::CXXMethodDecl *Method = Call->getMethodDecl();
  if (!Method || Call->getNumArgs() != 0)
    return nullptr;
  llvm::StringRef Name = simpleName(Method);
  if (Name != "size")
    return nullptr;
  const clang::Expr *Receiver = Call->getImplicitObjectArgument();
  if (!isSequenceContainerType(Receiver->getType()))
    return nullptr;
  return namedValue(Receiver);
}

std::optional<SignedWindow>
sequenceLengthWindow(clang::ASTContext &Context,
                     const clang::ValueDecl *Container,
                     const std::vector<GuardFact> &EnclosingConditions,
                     const clang::CompoundStmt *Body,
                     clang::SourceLocation UseLoc) {
  if (!Container)
    return std::nullopt;

  // A fixed-extent container's length is its type's own N, exactly —
  // [array.overview]'s "size() == N is an invariant". Nothing a guard
  // could add narrows a single value further.
  if (std::optional<int64_t> Fixed = fixedLengthOf(Container))
    return SignedWindow{*Fixed, *Fixed, std::vector<int64_t>{*Fixed}};

  // Otherwise the count is size_type's own non-negative range
  // ([container.reqmts], containers.tex lines 541-554: `c.size()`
  // returns `size_type`, "the number of elements in the container").
  SignedWindow Window{0, std::numeric_limits<int64_t>::max()};
  const SignedWindow Seed = Window;
  foldGuards(EnclosingConditions,
             [&](const clang::Expr *E) {
               return isSameLengthRead(E, Container);
             },
             Window);

  // `!c.empty()` — the portable non-emptiness guard, and one no
  // comparison reader sees, since it names no literal at all.
  // [container.reqmts] (containers.tex lines 585-597) gives `c.empty()`
  // the value `c.begin() == c.end()`, true exactly at length 0, so its
  // negation proves length >= 1. Descended through `&&` the same way
  // every other conjunct is read, and `&&` being LEFT-ASSOCIATIVE, the
  // recursion is what finds the guard in `!v.empty() && a && b` — where
  // the last conjunct's own left operand is itself a conjunction, never
  // the bare guard.
  std::function<void(const clang::Expr *)> FoldEmptiness =
      [&](const clang::Expr *E) {
        const clang::Expr *Stripped = E->IgnoreParenImpCasts();
        if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
            Bin && Bin->getOpcode() == clang::BO_LAnd) {
          FoldEmptiness(Bin->getLHS());
          FoldEmptiness(Bin->getRHS());
          return;
        }
        const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
        if (!Not || Not->getOpcode() != clang::UO_LNot)
          return;
        if (emptyCallTarget(Not->getSubExpr()) == Container)
          Window.Lo = std::max(Window.Lo, static_cast<int64_t>(1));
      };
  for (const GuardFact &Fact : EnclosingConditions)
    if (Fact.Truth)
      FoldEmptiness(Fact.Cond);

  // A count no guard touched, over a LOCAL a statement in this body
  // WROTE, is size_type's whole non-negative range — which says how a
  // count is obtained ([container.reqmts]:
  // `distance(c.begin(), c.end())`) and never how large it is. That seed
  // proves nothing about the container those statements built, so
  // serving it lets a declared sink REFUSE a count the statements
  // pinned — A8.xfer.keys' own `Age{static_cast<int32_t>(keys.size())}`
  // was refused against [0, 9223372036854775807] at a position whose
  // count is 2. The readers that DO read those statements answer
  // instead. The same rule mapCountWindow already holds for the map
  // twin of this question, and the same rule the element readers hold.
  //
  // A PARAMETER, and a local whose length no statement here established,
  // is left alone: nothing in this body pinned its count, so size_type's
  // own non-negative range IS the honest set for it, and declining would
  // withhold a window the program genuinely proves. A7.seed.literal's
  // `int32_t length = static_cast<int32_t>(xs.size());` over a
  // `const std::vector<int32_t>&` parameter is exactly that shape, and
  // [0, inf) is the answer its declared sink correctly refuses.
  bool Written = false;
  if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Container);
      Local && Body && Local->isLocalVarDecl())
    Written = sequenceWrittenBefore(*Body, *Local, UseLoc,
                                    Context.getSourceManager());
  if (Written && Window.Lo == Seed.Lo && Window.Hi == Seed.Hi)
    return std::nullopt;
  if (Window.Lo > Window.Hi)
    return std::nullopt;
  return Window;
}

SlotRead slotReadTarget(const clang::Expr *E) {
  const clang::Expr *Peeled = peelReadWrappers(E);

  // `std::get<0>(t).value_` — a MemberExpr whose base is the slot read.
  const clang::ValueDecl *Field = nullptr;
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Peeled)) {
    if (!Member->isArrow()) {
      Field = clang::dyn_cast<clang::ValueDecl>(Member->getMemberDecl());
      Peeled = peelReadWrappers(Member->getBase());
    }
  }

  const auto *Call = clang::dyn_cast<clang::CallExpr>(Peeled);
  if (!Call || Call->getNumArgs() != 1)
    return {};
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || simpleName(Callee) != "get" || !Callee->isInStdNamespace())
    return {};

  const clang::ValueDecl *Container = namedValue(Call->getArg(0));
  if (!Container)
    return {};
  // Only a tuple/pair/variant receiver — a std::get over anything else
  // (a std::array, whose own subscript reader already serves it) is not
  // this reader's shape.
  const clang::CXXRecordDecl *Record =
      recordOf(Container->getType().getNonReferenceType());
  if (!Record)
    return {};
  llvm::StringRef Name = Record->getQualifiedNameAsString();
  if (Name != "std::tuple" && Name != "std::pair" && Name != "std::variant")
    return {};

  // The slot the call names. A NON-TYPE template argument states the
  // position directly; a TYPE argument (`std::get<int32_t>(x)`) names
  // its slot by type, and the alternative's own position in the
  // receiver's template argument list is that slot.
  int64_t Slot = -1;
  const clang::TemplateArgumentList *Args = Callee->getTemplateSpecializationArgs();
  if (!Args || Args->size() == 0)
    return {};
  const clang::TemplateArgument &First = Args->get(0);
  if (First.getKind() == clang::TemplateArgument::Integral) {
    Slot = First.getAsIntegral().getSExtValue();
  } else if (First.getKind() == clang::TemplateArgument::Type) {
    const auto *Specialization =
        clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
    if (!Specialization)
      return {};
    clang::QualType Wanted = First.getAsType().getCanonicalType();
    const clang::TemplateArgumentList &Alternatives =
        Specialization->getTemplateArgs();
    // A variant's alternatives arrive as one PACK argument.
    auto ScanPack = [&](const clang::TemplateArgument &Pack) {
      int64_t Position = 0;
      for (const clang::TemplateArgument &Alternative : Pack.pack_elements()) {
        if (Alternative.getKind() == clang::TemplateArgument::Type &&
            Alternative.getAsType().getCanonicalType() == Wanted)
          Slot = Position;
        ++Position;
      }
    };
    for (unsigned I = 0; I < Alternatives.size() && Slot < 0; ++I) {
      const clang::TemplateArgument &Alternative = Alternatives[I];
      if (Alternative.getKind() == clang::TemplateArgument::Pack)
        ScanPack(Alternative);
      else if (Alternative.getKind() == clang::TemplateArgument::Type &&
               Alternative.getAsType().getCanonicalType() == Wanted)
        Slot = I;
    }
  }
  if (Slot < 0)
    return {};

  SlotRead Read;
  Read.Container = Container;
  Read.Slot = Slot;
  Read.Field = Field;
  // The slot's own type. [tuple.elem] and [variant.get] both give the
  // read a reference to the stored object, so the referent is what the
  // read can hold — but the CALL's own result type is spelled through
  // `tuple_element<I, tuple<...>>::type`, a dependent-name sugar whose
  // written alias (`Age`) is not visible on it, so a declared refinement
  // read off that spelling finds nothing. Measured: the trace named
  // `std::get<0>(t)`'s type as `const typename tuple_element<0UL,
  // tuple<rfl::Validator<...>, rfl::Validator<...>>>::type`.
  //
  // The RECEIVER's own template argument list carries the written
  // spelling, so the slot's type is taken from there and only falls back
  // to the call's result type when the receiver's arguments do not state
  // it (a variant's pack, a type-argument spelling over an alias).
  Read.SlotType = Call->getType().getNonReferenceType().getUnqualifiedType();
  if (const auto *Specialization =
          clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record)) {
    // The sugared spelling first — canonicalization strips the `Age`
    // alias down to the bare `rfl::Validator<...>`, which readDeclaredValidator
    // still recognizes, but the sugared one keeps the name for the
    // diagnostic.
    clang::QualType Declared = Container->getType().getNonReferenceType();
    if (const auto *Sugared = Declared->getAs<clang::TemplateSpecializationType>();
        Sugared &&
        Slot < static_cast<int64_t>(Sugared->template_arguments().size()) &&
        Sugared->template_arguments()[Slot].getKind() ==
            clang::TemplateArgument::Type) {
      Read.SlotType = Sugared->template_arguments()[Slot]
                          .getAsType()
                          .getNonReferenceType()
                          .getUnqualifiedType();
    } else if (Slot <
                   static_cast<int64_t>(Specialization->getTemplateArgs().size()) &&
               Specialization->getTemplateArgs()[Slot].getKind() ==
                   clang::TemplateArgument::Type) {
      Read.SlotType = Specialization->getTemplateArgs()[Slot]
                          .getAsType()
                          .getNonReferenceType()
                          .getUnqualifiedType();
    }
  }
  return Read;
}

std::optional<SignedWindow>
slotReadWindow(clang::ASTContext &Context, const SlotRead &Read,
               const std::vector<GuardFact> &EnclosingConditions) {
  if (!Read.Container || Read.SlotType.isNull())
    return std::nullopt;

  std::optional<SignedWindow> Window;
  if (Read.Field) {
    Window = windowOfType(Context, Read.Field->getType(),
                          Read.Field->getSourceRange());
    // A refined slot read through its stored field still carries the
    // slot's own DECLARED set — `std::tuple<Age, Wide>`'s
    // `get<1>(t).value_` is [0, 200], not all of int32_t.
    if (std::optional<SignedWindow> Refined =
            windowOfType(Context, Read.SlotType,
                         Read.Container->getSourceRange())) {
      if (!Window) {
        Window = Refined;
      } else {
        Window->Lo = std::max(Window->Lo, Refined->Lo);
        Window->Hi = std::min(Window->Hi, Refined->Hi);
      }
    }
  } else {
    Window = windowOfType(Context, Read.SlotType,
                          Read.Container->getSourceRange());
  }
  if (!Window)
    return std::nullopt;

  foldGuards(EnclosingConditions,
             [&](const clang::Expr *E) { return isSameSlotRead(E, Read); },
             *Window);
  return Window;
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
