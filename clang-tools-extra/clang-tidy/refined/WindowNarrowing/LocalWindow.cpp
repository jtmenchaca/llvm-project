#include "WindowNarrowing.h"
#include "Arithmetic.h"
#include "CallResultWindow.h"
#include "ChronoDurationWindow.h"
#include "DeclNames.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DeclaredJudgment/FlowFacts/FlowingWindow.h"
#include "DeclaredJudgment/FlowFacts/MapRead.h"
#include "DeclaredJudgment/FlowFacts/SequenceRead.h"
#include "DeclaredJudgment/Numeric/SequenceWrites.h"
#include "DeclaredJudgment/Numeric/Transfer.h"
#include "DeclaredRefinement.h"
#include "DerivationTrace.h"
#include "FloatPremise.h"
#include "IntegralCongruence.h"
#include "StringMethodWindows.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/DenseSet.h"
#include <algorithm>
#include <cmath>
#include <functional>
#include <limits>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when Var's address is ever taken anywhere under Root — a
/// UnaryOperator(UO_AddrOf) whose operand peels to a DeclRefExpr
/// naming Var. localVarWindowAtUse declines outright when this is
/// true anywhere in Body, since an aliased local's value may change
/// between any two statements through the alias, and this walk reads
/// statements as a sequential list.
class AddressTakenVisitor
    : public clang::RecursiveASTVisitor<AddressTakenVisitor> {
public:
  explicit AddressTakenVisitor(const clang::VarDecl &Var) : Var(Var) {}

  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->getOpcode() != clang::UO_AddrOf)
      return true;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        UO->getSubExpr()->IgnoreParenImpCasts());
    if (Ref && Ref->getDecl() == &Var)
      AddressTaken = true;
    return true;
  }

  bool AddressTaken = false;

private:
  const clang::VarDecl &Var;
};

bool isAddressTakenAnywhere(const clang::CompoundStmt &Body,
                             const clang::VarDecl &Var) {
  AddressTakenVisitor Visitor(Var);
  Visitor.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return Visitor.AddressTaken;
}

/// The element count a local sequence's own brace initializer states —
/// `std::vector<int> v{1, 2, 3}` counts 3 through whatever construct/
/// initializer-list wrapping the AST records, and `std::array a{...}`'s
/// aggregate nesting peels one level the same way. std::nullopt when no
/// initializer list is found on the peel path.
std::optional<int64_t> literalInitElementCount(const clang::VarDecl &Var) {
  const clang::Expr *Cursor = Var.getAnyInitializer();
  if (!Cursor)
    return std::nullopt;
  for (int Steps = 0; Cursor && Steps < 8; ++Steps) {
    Cursor = Cursor->IgnoreImplicit();
    if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Cursor)) {
      const clang::Expr *Only =
          List->getNumInits() == 1 ? List->getInit(0)->IgnoreImplicit() : nullptr;
      if (Only && clang::isa<clang::InitListExpr>(Only))
        return clang::cast<clang::InitListExpr>(Only)->getNumInits();
      return List->getNumInits();
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor)) {
      if (Construct->getNumArgs() != 1)
        return std::nullopt;
      Cursor = Construct->getArg(0);
      continue;
    }
    if (const auto *Std =
            clang::dyn_cast<clang::CXXStdInitializerListExpr>(Cursor)) {
      Cursor = Std->getSubExpr();
      continue;
    }
    return std::nullopt;
  }
  return std::nullopt;
}

/// How many times Var is read by name anywhere under Body — the
/// single-use gate the size() reader asks before trusting the
/// initializer's element count.
class DeclRefCounter : public clang::RecursiveASTVisitor<DeclRefCounter> {
public:
  explicit DeclRefCounter(const clang::VarDecl &Var) : Var(Var) {}
  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (Ref->getDecl() == &Var)
      ++Count;
    return true;
  }
  int Count = 0;

private:
  const clang::VarDecl &Var;
};

int countDeclRefs(const clang::CompoundStmt &Body, const clang::VarDecl &Var) {
  DeclRefCounter Counter(Var);
  Counter.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return Counter.Count;
}

/// Peels a `std::stoi` TEXT ARGUMENT down to a StringLiteral's own
/// digit text and folds it to the exact integer it denotes —
/// `std::string("200")` ([string.conversions]'s own converted value,
/// read directly off the compile-time-constant text rather than
/// asked as an unbounded conversion). `std::string("200")`'s own
/// functional-cast construction wraps through SIX layers before
/// reaching the StringLiteral (MaterializeTemporaryExpr →
/// CXXFunctionalCastExpr → CXXBindTemporaryExpr → CXXConstructExpr's
/// single argument → ArrayToPointerDecay → StringLiteral) — a wider
/// peel than localArrayLiteralMembers's own std::vector/std::array
/// chain reads (that one has no CXXFunctionalCastExpr/
/// CXXBindTemporaryExpr layer to strip, since a brace-init sequence
/// construction is not a functional-cast temporary the way
/// `std::string("200")` is), so this peel is its own reading of the
/// AST rather than a call into that one. std::nullopt for anything
/// else — a non-literal text argument, or literal text that is not
/// itself composed of ASCII digits (stoi's own leading-whitespace/
/// sign handling is not read here; only the plain-digits shape this
/// fixture's own construction states).
std::optional<int64_t> stoiLiteralTextValue(const clang::Expr *Arg,
                                            int Base = 10) {
  const clang::Expr *Cursor = Arg->IgnoreParenImpCasts();
  for (int Steps = 0; Steps < 8; ++Steps) {
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Cursor)) {
      Cursor = Cleanups->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Materialize =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Cursor)) {
      Cursor = Materialize->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Bind = clang::dyn_cast<clang::CXXBindTemporaryExpr>(Cursor)) {
      Cursor = Bind->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *FunctionalCast =
            clang::dyn_cast<clang::CXXFunctionalCastExpr>(Cursor)) {
      Cursor = FunctionalCast->getSubExpr()->IgnoreParenImpCasts();
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Cursor);
        Construct && Construct->getNumArgs() == 1) {
      Cursor = Construct->getArg(0)->IgnoreParenImpCasts();
      continue;
    }
    break;
  }
  const auto *Literal = clang::dyn_cast<clang::StringLiteral>(Cursor);
  if (!Literal || !Literal->isOrdinary())
    return std::nullopt;
  llvm::StringRef Text = Literal->getString();
  if (Text.empty())
    return std::nullopt;
  // Base 10 is the default; a call that names another base folds the
  // same text under that base ([string.conversions] — the conversion
  // uses strtol with the given base). Only bases this reader can fold
  // digit by digit are taken, and every character must be a digit of
  // that base, so text with a sign, whitespace, or a 0x prefix stays
  // unread rather than being guessed at.
  if (Base < 2 || Base > 36)
    return std::nullopt;
  int64_t Value = 0;
  for (char C : Text) {
    int Digit;
    if (C >= '0' && C <= '9')
      Digit = C - '0';
    else if (C >= 'a' && C <= 'z')
      Digit = C - 'a' + 10;
    else if (C >= 'A' && C <= 'Z')
      Digit = C - 'A' + 10;
    else
      return std::nullopt;
    if (Digit >= Base)
      return std::nullopt;
    Value = (Value * Base) + Digit;
    if (Value > 2147483647LL)
      return std::nullopt; // outside int's range; stoi would throw
  }
  return Value;
}

/// A declared `rfl::Pattern<_regex, _name>`'s PURE DIGIT-COUNT
/// grammar, read as its own integer IMAGE: `^[0-9]{m,n}$` denotes
/// every m-to-n-digit decimal string, and — since leading zeros are
/// admitted ("007" matches `^[0-9]{1,3}$` the same as "7") — every
/// integer in [0, 10^n − 1] is reachable and none outside it is, so
/// the image is exactly that window regardless of m (a 1-to-3-digit
/// grammar and a 3-to-3-digit grammar share the same integer image;
/// m only bounds the STRING's own length, not which integers appear
/// in it). Recognized on the single supported shape this unit reads:
/// an anchored `^[0-9]{m,n}$` with 1 <= n <= 18 (2^63's own decimal
/// digit count, so 10^n − 1 stays inside int64). Any other pattern
/// shape (a different alphabet, an unanchored or unquantified form, a
/// range this unit does not parse) returns std::nullopt — a named
/// decline, not a guess at an unread grammar.
std::optional<SignedWindow> digitCountPatternImage(llvm::StringRef Regex) {
  if (!Regex.consume_front("^[0-9]{"))
    return std::nullopt;
  if (!Regex.consume_back("}$"))
    return std::nullopt;
  std::size_t Comma = Regex.find(',');
  llvm::StringRef HiText = Comma == llvm::StringRef::npos ? Regex : Regex.substr(Comma + 1);
  if (HiText.empty())
    return std::nullopt;
  int64_t Hi = 0;
  for (char C : HiText) {
    if (C < '0' || C > '9')
      return std::nullopt;
    Hi = (Hi * 10) + (C - '0');
  }
  if (Hi < 1 || Hi > 18)
    return std::nullopt;
  int64_t Ceiling = 1;
  for (int64_t I = 0; I < Hi; ++I)
    Ceiling *= 10;
  return SignedWindow{0, Ceiling - 1};
}

/// A `std::stoi` TEXT ARGUMENT's own declared-pattern image: Arg (or,
/// for a `Validator<std::string, PatternValidator<...>>`-typed
/// receiver's own `.value_` field access, Arg's MemberExpr base) reads
/// as a declared `rfl::Pattern` through readDeclaredValidator the same
/// way any other Validator-typed parameter/local does elsewhere in
/// this codebase, and — when its sole constraint is a PatternConstraint
/// whose regex digitCountPatternImage recognizes — that pattern's own
/// integer image narrows the stoi result from the full int window down
/// to the digits the declared grammar can actually produce
/// (A1.seed.conversion's own `parse_digits_grammar_outside(const
/// Digits3& s)`row: `std::stoi(s.value_)` is [0, 999], not
/// stoi's own unconstrained full-int image, since s's own declared
/// type already proves the text is 1-to-3 decimal digits). Reads
/// EITHER a bare Validator-typed expression (Arg itself) or a
/// `.value_` MemberExpr on one — the two shapes a Pattern-typed
/// parameter's own underlying std::string is read through elsewhere
/// in this file (DeclaredJudgment.cpp's own PatternValidator readers).
std::optional<SignedWindow> stoiDeclaredPatternImage(clang::ASTContext &Context,
                                                      const clang::Expr *Arg) {
  const clang::Expr *Stripped = Arg->IgnoreParenImpCasts();
  clang::QualType ReceiverType = Stripped->getType();
  if (const auto *Member = clang::dyn_cast<clang::MemberExpr>(Stripped)) {
    if (Member->getMemberDecl()->getName() != "value_")
      return std::nullopt;
    ReceiverType =
        Member->getBase()->IgnoreParenImpCasts()->getType();
  }
  std::optional<DeclaredRefinement> Declared =
      readDeclaredValidator(Context, ReceiverType, Stripped->getSourceRange());
  if (!Declared || Declared->Constraints.size() != 1)
    return std::nullopt;
  const auto *Pattern =
      std::get_if<PatternConstraint>(&Declared->Constraints[0]);
  if (!Pattern)
    return std::nullopt;
  return digitCountPatternImage(Pattern->RegexText);
}

/// True when Var is never written anywhere in Body after its own
/// initializer — no assignment, no compound assignment, no increment or
/// decrement, and its address never taken. Only then does the
/// initializer still say what the name holds at a later use.
bool neverWrittenAfterInit(const clang::VarDecl &Var,
                           const clang::Stmt &Body) {
  bool Written = false;
  std::function<void(const clang::Stmt *)> walk = [&](const clang::Stmt *S) {
    if (!S || Written)
      return;
    if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(S)) {
      if (Bin->isAssignmentOp() || Bin->isCompoundAssignmentOp())
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                Bin->getLHS()->IgnoreParenImpCasts()))
          if (Ref->getDecl() == &Var)
            Written = true;
    }
    if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(S)) {
      if (UO->isIncrementDecrementOp() || UO->getOpcode() == clang::UO_AddrOf)
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                UO->getSubExpr()->IgnoreParenImpCasts()))
          if (Ref->getDecl() == &Var)
            Written = true;
    }
    for (const clang::Stmt *Child : S->children())
      walk(Child);
  };
  walk(&Body);
  return !Written;
}

/// The truth value a condition is KNOWN to take, or nothing when it can
/// take either. Reads what clang can fold ([expr.const]) and, past that,
/// a bool local whose own single initializer is itself a known truth —
/// `bool b = true;` is not a constant expression (b is neither const nor
/// constexpr, so EvaluateAsBooleanCondition declines it), yet its value
/// at the use is decided all the same when nothing reassigns it.
std::optional<bool> knownConditionTruth(const clang::Expr *Cond,
                                        clang::ASTContext &Context,
                                        const clang::CompoundStmt *Body) {
  if (!Cond)
    return std::nullopt;
  bool Folded = false;
  if (!Cond->isValueDependent() &&
      Cond->EvaluateAsBooleanCondition(Folded, Context))
    return Folded;
  const clang::Expr *Bare = Cond->IgnoreParenImpCasts();
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(Bare))
    if (UO->getOpcode() == clang::UO_LNot) {
      if (std::optional<bool> Inner =
              knownConditionTruth(UO->getSubExpr(), Context, Body))
        return !*Inner;
      return std::nullopt;
    }
  if (!Body)
    return std::nullopt;
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Bare);
  if (!Ref || !Ref->getType()->isBooleanType())
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || clang::isa<clang::ParmVarDecl>(Var) ||
      !Var->hasInit())
    return std::nullopt;
  // Only when nothing in the body can have changed it since — otherwise
  // the initializer is not what the name holds here.
  if (!neverWrittenAfterInit(*Var, *Body))
    return std::nullopt;
  return knownConditionTruth(Var->getInit(), Context, Body);
}

/// The window one plain-assignment RHS (or a declaration's own
/// initializer) contributes: the expression's own integer literal; a
/// conversion call's image (`std::stoi` — the full int window); a
/// float-to-integer cast's truncated image over a derivable float
/// operand window ([conv.fpint], via floatOperandWindow when the
/// caller hands a Body); or — when RHS instead reads a fixed-width
/// signed integer ParmVarDecl — that parameter's declared-type window
/// narrowed by Conditions (the single-level if-guards enclosing the
/// assignment, read the same way GuardedDivide.cpp narrows a divisor).
/// Anything else is not a shape this reads, so it returns
/// std::nullopt — the caller declines the whole derivation rather than
/// guess at an unread shape.
std::optional<SignedWindow>
assignedValueWindow(clang::ASTContext &Context, const clang::Expr *RHS,
                     const std::vector<const clang::Expr *> &Conditions,
                     const clang::CompoundStmt *Body) {
  // A bare literal's own window is a fully-known one-element scatter —
  // Exact carries {Literal} alongside the point hull, so a ternary
  // arm read through this same function (below) does not lose its own
  // exactness the moment it is a plain literal (A4.xfer.cond's own `b
  // ? 5 : 200`, a two-point scatter {5, 200} once both arms join, not
  // the [5, 200] hull).
  if (std::optional<int64_t> Literal = integerLiteralValue(RHS))
    return SignedWindow{*Literal, *Literal, std::vector<int64_t>{*Literal}};

  // Any integer COMPILE-TIME CONSTANT folds to its one value —
  // `std::numeric_limits<int32_t>::max()`, a constexpr arithmetic
  // chain, a named constant ([expr.const]'s own evaluation, asked of
  // clang directly rather than re-derived).
  {
    clang::Expr::EvalResult Folded;
    if (!RHS->isValueDependent() && RHS->getType()->isIntegerType() &&
        RHS->EvaluateAsInt(Folded, Context)) {
      const llvm::APSInt &Value = Folded.Val.getInt();
      if (Value.isSigned() ? Value.isSignedIntN(64) : Value.isIntN(63))
        return SignedWindow{Value.getExtValue(), Value.getExtValue()};
    }
  }

  // A STRUCTURED BINDING name over an associative container's
  // value_type — the `v` in `for (const auto& [k, v] : m)`.
  // [associative.reqmts] makes a map's value_type
  // `pair<const key_type, mapped_type>`, and [dcl.struct.bind] binds the
  // second name to the pair's second member, so `v` holds a MAPPED
  // VALUE and the mapped type's own declared set is what it can hold.
  //
  // Read here as well as in the transfer's own root dispatch: an
  // assignment `first = v` inside the loop stores that value into a
  // local, and this reader is what derives what the local then holds.
  // Without the arm the assignment's right side was a shape none of the
  // ladder below reads, so the local carried nothing out of the loop.
  if (const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(RHS->IgnoreParenCasts())) {
    if (const auto *Binding =
            clang::dyn_cast<clang::BindingDecl>(Ref->getDecl())) {
      const auto *Decomposition =
          clang::dyn_cast_or_null<clang::DecompositionDecl>(
              Binding->getDecomposedDecl());
      if (Decomposition) {
        llvm::ArrayRef<clang::BindingDecl *> Bindings =
            Decomposition->bindings();
        // Position 0 is the KEY, whose set this integer reader does not
        // state; position 1 is the mapped value.
        if (Bindings.size() == 2 && Bindings[1] == Binding) {
          clang::QualType Decomposed = Decomposition->getType()
                                           .getNonReferenceType()
                                           .getUnqualifiedType();
          if (const auto *Pair =
                  clang::dyn_cast_or_null<clang::ClassTemplateSpecializationDecl>(
                      Decomposed.getCanonicalType()->getAsCXXRecordDecl());
              Pair && Pair->getName() == "pair" &&
              Pair->getTemplateArgs().size() == 2 &&
              Pair->getTemplateArgs()[1].getKind() ==
                  clang::TemplateArgument::Type) {
            clang::QualType Mapped = Pair->getTemplateArgs()[1]
                                         .getAsType()
                                         .getNonReferenceType()
                                         .getUnqualifiedType();
            // A refined mapped type states its own declared window; a
            // plain integer states its type range. Both are what the
            // DECLARATION proves about every value the container holds.
            if (std::optional<DeclaredRefinement> Declared =
                    readDeclaredValidator(Context, Mapped,
                                          Decomposition->getSourceRange())) {
              if (!Declared->UnderlyingType.isNull() &&
                  Declared->UnderlyingType->isIntegerType())
                if (std::optional<SignedWindow> Window = declaredNumericWindow(
                        Context, Declared->UnderlyingType,
                        Declared->Constraints))
                  return Window;
            }
            if (std::optional<SignedWindow> Window =
                    signedIntegerWindow(Context, Mapped))
              return Window;
          }
        }
      }
    }
  }

  // `<literal-initialized single-use local sequence>.size()` is the
  // initializer's own element count ([sequence.reqmts]: size() is the
  // number of elements) — read only when the sequence local has no
  // OTHER use before this read (a second use could have grown or
  // shrunk it, and this straight-line reader tracks no mutation).
  if (const auto *SizeCall =
          clang::dyn_cast<clang::CXXMemberCallExpr>(RHS->IgnoreParenImpCasts())) {
    if (const clang::FunctionDecl *SizeCallee = SizeCall->getDirectCallee()) {
      if (SizeCallee->getNameAsString() == "size" && Body) {
        if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                SizeCall->getImplicitObjectArgument()->IgnoreParenImpCasts())) {
          if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
            std::optional<int64_t> Count = literalInitElementCount(*Var);
            if (Count && countDeclRefs(*Body, *Var) == 1)
              return SignedWindow{*Count, *Count};
          }
        }
      }
    }
  }

  // `c ? a : b` contributes the union of its arm windows — the
  // condition HOLDS on the then-arm (pushed as one more enclosing
  // fact) and fails on the else-arm (read under the outer facts
  // alone; the falsity is not folded, a sound over-approximation).
  // The window carrier answers the union as its hull ([expr.cond]).
  if (const auto *Ternary = clang::dyn_cast<clang::ConditionalOperator>(
          RHS->IgnoreParenImpCasts())) {
    // [expr.cond]/2: the condition is evaluated, and the result is the
    // second expression when it is true, the third otherwise — "Only one
    // of the second and third expressions is evaluated." So a condition
    // that folds to a known truth value selects ONE arm exactly, and the
    // other arm contributes no value the program can produce. Joining
    // both regardless reports a set wider than the program's, which
    // refuses values the declared set admits.
    std::optional<bool> Known = knownConditionTruth(Ternary->getCond(),
                                                    Context, Body);
    if (Known) {
      bool Folded = *Known;
      const clang::Expr *Selected = Folded ? Ternary->getTrueExpr()
                                           : Ternary->getFalseExpr();
      std::vector<const clang::Expr *> ArmConditions = Conditions;
      if (Folded)
        ArmConditions.push_back(Ternary->getCond());
      return assignedValueWindow(Context, Selected->IgnoreParenImpCasts(),
                                 ArmConditions, Body);
    }
    std::vector<const clang::Expr *> ThenConditions = Conditions;
    ThenConditions.push_back(Ternary->getCond());
    std::optional<SignedWindow> Then = assignedValueWindow(
        Context, Ternary->getTrueExpr()->IgnoreParenImpCasts(),
        ThenConditions, Body);
    std::optional<SignedWindow> Else = assignedValueWindow(
        Context, Ternary->getFalseExpr()->IgnoreParenImpCasts(), Conditions,
        Body);
    if (!Then || !Else)
      return std::nullopt;
    SignedWindow Joined{std::min(Then->Lo, Else->Lo),
                        std::max(Then->Hi, Else->Hi)};
    // When BOTH arms are themselves fully-known scatters, the union is
    // too — Exact carries the sorted, deduplicated union of both arms'
    // own Exact sets (A4.xfer.cond's own `b ? 5 : 200`, {5, 200}). A
    // MIXED join (one arm a real interval, no Exact of its own) is not
    // a shape this window's own Exact-plus-hull pair can state — see
    // DeclaredJudgment.cpp's own ternary-join comment (the identical
    // gap, restated there for its own second copy of this join) for
    // why that claim needs a structural change to SignedWindow this
    // one call site cannot make alone.
    if (Then->Exact && Else->Exact) {
      std::vector<int64_t> Union(*Then->Exact);
      Union.insert(Union.end(), Else->Exact->begin(), Else->Exact->end());
      std::sort(Union.begin(), Union.end());
      Union.erase(std::unique(Union.begin(), Union.end()), Union.end());
      Joined.Exact = std::move(Union);
    }
    return Joined;
  }

  // `d.count()` on a std::chrono::duration receiver
  // ([time.duration.observer]): the receiver's own SOURCE window, at
  // the receiver's own Period, read exactly (no rounding, no clamping)
  // — ChronoDurationWindow.h's own chronoDurationCountWindow, the
  // temporal lane's sourceWindowOf derivation exported for exactly this
  // gap (this branch previously declined every callee but std::stoi
  // unconditionally, so a `.count()` RHS never reached any
  // duration-aware reading — A13's own `int32_t count =
  // static_cast<int32_t>(d.count());` rows). Checked BEFORE the
  // CXXMemberCallExpr is narrowed to a plain CallExpr below, since
  // CXXMemberCallExpr IS-A CallExpr and `.count()`'s own
  // getDirectCallee() would otherwise fall through to the std::stoi
  // check and decline. A non-duration member call, or a duration
  // receiver whose own source is not one of ChronoDurationWindow.h's
  // recognized shapes, falls through to the plain-call check below
  // unchanged (chronoDurationCountWindow's own decline is silent by
  // design — see that header's own doc comment).
  //
  // Read through IgnoreParenCasts rather than IgnoreParenImpCasts: the
  // A13 rows' own RHS is `static_cast<int32_t>(d.count())`, an EXPLICIT
  // cast (CXXStaticCastExpr) wrapping the `.count()` member call —
  // IgnoreParenImpCasts only strips ImplicitCastExpr, so it stopped at
  // the cast node and never reached the member call underneath, the
  // exact gap StringIndexBounds.cpp's own namesReceiverSizeCall and
  // Transfer.cpp's own size()/find-family arm already document and
  // fix for the identical written-cast shape. The window read
  // underneath is then carried ACROSS that written cast by
  // [conv.integral]'s own rule (integralConversionWindow), not passed
  // through as it stands: count()'s Rep is at least 45 bits for
  // milliseconds ([time.syn]'s own typedef), and a one-sided guard
  // leaves an endpoint at the int64 extreme, which an int32_t
  // destination does not hold — so the conversion is the identity only
  // where the window already fits, and a reduction where it does not.
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          RHS->IgnoreParenCasts())) {
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (Method && simpleName(Method) == "count") {
      // Conditions — the guards enclosing THIS site — are threaded
      // through: an instant-difference source (`t - REFERENCE`) is
      // bounded by a guard on t that encloses the SINK, never the
      // initializer, so without them that source states no window at
      // all. Every other source shape reads identically with or without
      // the list.
      if (std::optional<SignedWindow> Counted = chronoDurationCountWindow(
              Context, MemberCall->getImplicitObjectArgument(), Body,
              Conditions)) {
        // A written cast around the call converts the count; a bare
        // `d.count()` RHS has none and keeps the window as read.
        if (const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(
                RHS->IgnoreParens())) {
          if (Cast->getType()->isIntegerType()) {
            // An instant guard states ONE side. `d < CUTOFF` bounds the
            // offset above and says nothing below, and the reader spells
            // that open side as the int64 extreme (ChronoDurationWindow.
            // cpp's own narrowInstantByCondition seeds both sides at the
            // extremes and narrows whichever the leaf states). An extreme
            // there is a STATEMENT OF OPENNESS, not a count the program
            // can produce: no system_clock offset is int64_min ticks.
            //
            // integralConversionWindow reads it as a count, finds the
            // window does not fit the destination, and applies
            // [conv.integral]'s congruence to the whole span — which
            // wraps, and so throws away the bound the guard DID state.
            // The half-open window then reaches the sink as the
            // destination's full range and refutes a declared refinement
            // the guard actually satisfied.
            //
            // So an open side is clamped to the destination's own
            // endpoint BEFORE the conversion, and the conversion then
            // reads a window whose stated side is intact. Clamping is
            // sound in the direction that matters: the destination
            // endpoint is the widest value the destination holds on that
            // side, so the clamped window admits every value the true one
            // does. Only a side actually AT an extreme is touched; every
            // window with two real endpoints converts exactly as before.
            SignedWindow Converted = *Counted;
            if (std::optional<SignedWindow> DestRange =
                    signedIntegerWindow(Context, Cast->getType())) {
              if (Converted.Lo == std::numeric_limits<int64_t>::min())
                Converted.Lo = DestRange->Lo;
              if (Converted.Hi == std::numeric_limits<int64_t>::max())
                Converted.Hi = DestRange->Hi;
            }
            return integralConversionWindow(Context, Converted,
                                            Cast->getType());
          }
        }
        return Counted;
      }
    }
  }

  // A nullary chrono COMPONENT accessor whose clause makes it a plain
  // read of a stored field — `weekday::c_encoding()`. [time.cal.wd]
  // (specifications/cpp/source/time.tex line 5100) states it as
  // "Returns: wd_", the exposition-only `unsigned char wd_` the class
  // stores (line 4914), with no transformation at all, so the value is
  // exactly what that member holds and the window is the RETURN TYPE's
  // own range.
  //
  // NOT [0, 6]. That interval is the weekday's own `ok()` predicate
  // (line 5128: "Returns: wd_ <= 6"), a question asked ABOUT a weekday
  // rather than an invariant every weekday satisfies: the constructor
  // (line 4968) initializes wd_ with `wd == 7 ? 0 : wd` and clamps
  // nothing, so `weekday{9}` holds 9 and its c_encoding() returns 9.
  // A switch over the encoding, or an `ok()` guard, then narrows this
  // window exactly the way any other integer window narrows — which is
  // what A6.guard.arm's own `case 6:` arm does.
  //
  // ChronoInstant.cpp reads the same clause for the hover channel, but
  // that recording never reached this ladder, so `unsigned day =
  // w.c_encoding();` declined at its own initializer and the name
  // carried nothing into the switch that pins it.
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          RHS->IgnoreParenCasts())) {
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (Method && MemberCall->getNumArgs() == 0 &&
        simpleName(Method) == "c_encoding") {
      if (std::optional<SignedWindow> Component =
              signedIntegerWindow(Context, MemberCall->getType())) {
        // A written cast around the call converts the component the
        // same way it converts a count, through [conv.integral]'s own
        // rule rather than passing the window through unchanged.
        if (const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(
                RHS->IgnoreParens()))
          if (Cast->getType()->isIntegerType())
            return integralConversionWindow(Context, *Component,
                                            Cast->getType());
        return Component;
      }
    }
  }

  // A REFINED MEMBER of a struct — `int32_t a = p.a.value_;` where
  // `struct P { Age a; }`. [class.mem] makes the member's declared type
  // the statement about what every well-formed object holds there, so the
  // initializer carries Age's own window and the local carries it into
  // the guards written over it. flowingWindow owns that reading; asked
  // here so a local binding of the member gets the same set the direct
  // read does.
  //
  // Without this arm the local carried nothing and a guard over it
  // (A8.sink.dead's `a > 200` against Age's [0, 150]) could be neither
  // narrowed nor decided.
  if (declared_judgment::isRefinedMemberRead(Context, RHS)) {
    std::vector<declared_judgment::GuardFact> MemberFacts;
    MemberFacts.reserve(Conditions.size());
    for (const clang::Expr *Cond : Conditions)
      MemberFacts.push_back(declared_judgment::GuardFact{Cond, /*Truth=*/true});
    if (std::optional<SignedWindow> Member = declared_judgment::flowingWindow(
            Context, RHS->IgnoreParenCasts(), MemberFacts, {}, Body))
      return Member;
  }

  // `m.at(k)` on an associative container. [map.access]
  // (specifications/cpp/source/containers.tex:11975-11987) states it
  // exactly: "Returns: A reference to the mapped_type corresponding to
  // x in *this", throwing out_of_range when no such element is
  // present. unordered_map's own at (containers.tex:14001-14012) and
  // flat_map's (containers.tex:17848-17861) state the same thing.
  //
  // So the value read is one of the container's stored mapped values,
  // and the ONE thing every such value satisfies is its own declared
  // type's range: nothing in the clause, and nothing a key-presence
  // guard says, narrows a mapped int32_t below the int32_t range. A
  // `m.contains(k)` guard settles that the lookup does not throw; it
  // states nothing at all about the value's magnitude, so the window
  // here is the mapped type's own and the guard leaves it whole.
  //
  // Without this arm the initializer read nothing and the local
  // carried nothing into its uses — A5.guard.member's own
  // `int32_t value = m.at("k");`, whose leaf named
  // local-binding-initializer-window-not-derived on the m.at("k")
  // construct.
  // Every one of those spellings is read by MapRead.h's own
  // mapValueTarget/mapValueWindow — the same reader the transfer ladder
  // consults, so a map read carries the SAME set whether it is a local's
  // initializer or a flowing value. This branch previously read only
  // `m.at(k)`, and only as the mapped type's plain integer range: a
  // `m[k]` subscript, an `it->second` through a `find`-bound iterator, a
  // `m.size()`/`m.count(k)` count, and a mapped type that is a DECLARED
  // REFINEMENT (`std::map<std::string, Age>`, whose window is Age's
  // [0, 150] rather than int32_t's whole range) all fell through and the
  // local carried nothing into its uses.
  //
  // The guard list is adapted: this ladder carries TRUE facts only (see
  // its own Conditions doc), which is exactly a GuardFact list with
  // Truth set on every entry.
  {
    std::vector<declared_judgment::GuardFact> Facts;
    Facts.reserve(Conditions.size());
    for (const clang::Expr *Cond : Conditions)
      Facts.push_back(declared_judgment::GuardFact{Cond, /*Truth=*/true});

    const clang::Expr *Read = RHS->IgnoreParenCasts();
    std::optional<SignedWindow> Mapped;
    if (declared_judgment::MapValueRead Target =
            declared_judgment::mapValueTarget(Read, Body);
        Target.Container) {
      // What a `m[k] = expr` stored at this key answers ahead of the
      // mapped type's own range — the write states the value exactly.
      // Read through THIS same function, so a stored expression that is
      // itself a guarded parameter or a computed local arrives derived.
      if (Body && Target.KeyIsLiteral) {
        // A COPY-CONSTRUCTED map has no write of its own; what it holds
        // at this key is what the SOURCE holds, since
        // [container.requirements.general] leaves `u == v` after a copy
        // and that equality means the same elements.
        const clang::ValueDecl *Holder = Target.Container;
        if (const clang::ValueDecl *Copied =
                declared_judgment::mapCopySource(Holder))
          Holder = Copied;
        if (const clang::Expr *Written = declared_judgment::lastWriteToKey(
                *Body, *Holder, Target.KeyLiteral,
                Read->getBeginLoc(), Context.getSourceManager()))
          Mapped = assignedValueWindow(Context, Written->IgnoreParenImpCasts(),
                                       Conditions, Body);
      }
      if (!Mapped)
        Mapped = declared_judgment::mapValueWindow(Context, Target, Facts, Body,
                                                   Read->getBeginLoc());
    }
    if (!Mapped)
      if (declared_judgment::SetElementRead Element =
              declared_judgment::setElementTarget(Read);
          Element.Container)
        Mapped = declared_judgment::setElementWindow(
            Context, Element, Facts, Body, Read->getBeginLoc());
    if (!Mapped)
      if (const clang::ValueDecl *Counted =
              declared_judgment::mapCountTarget(Read)) {
        // A `std::set` a SET OPERATION wrote holds the members
        // [set.union] / [set.intersection] / [set.difference] each state
        // outright over the two input ranges, and its count is how many
        // members that list has. The count reader below does not read
        // those statements — it counts `m[k] = v` writes, of which a
        // set filled through `std::inserter(out, out.begin())` has none
        // — so it reached its own untouched seed and declined, and
        // A8.xfer.setalgebra's `out.size()` derived nothing at every
        // position although both input constructions name every member.
        //
        // Asked BEFORE the count reader so the clauses answer where they
        // apply, and only for a LOCAL: a parameter set was written by no
        // statement here, and the count reader's own guard folding is
        // the honest answer for it.
        if (Body)
          if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Counted);
              Local && Local->isLocalVarDecl()) {
            declared_judgment::OperandWindowFn readMember =
                [&](const clang::Expr *Operand)
                -> std::optional<SignedWindow> {
              return assignedValueWindow(Context,
                                         Operand->IgnoreParenImpCasts(),
                                         Conditions, Body);
            };
            if (std::optional<declared_judgment::SequenceElements> Algebra =
                    declared_judgment::setAlgebraElementWindow(
                        *Body, *Local, readMember, Facts, Body,
                        Read->getBeginLoc(),
                        Context.getSourceManager()))
              Mapped = SignedWindow{
                  Algebra->Length, Algebra->Length,
                  std::vector<int64_t>{Algebra->Length}};
          }
        if (!Mapped)
          Mapped = declared_judgment::mapCountWindow(
              Context, Read, Counted, Facts, Body, Read->getBeginLoc());
      }
    if (Mapped) {
      // A written cast around the read converts the value the same way
      // it converts a count, through [conv.integral] — a `size_t` count
      // reaching an `int32_t` binding is exactly that shape.
      if (const auto *Cast =
              clang::dyn_cast<clang::ExplicitCastExpr>(RHS->IgnoreParens()))
        if (Cast->getType()->isIntegerType())
          return integralConversionWindow(Context, *Mapped, Cast->getType());
      return Mapped;
    }
  }

  // `.size()`/find-family calls on a std::string receiver
  // ([string.capacity]/[string.find]): StringMethodWindows.h's own
  // stringMethodResultWindow, the string-method twin of
  // chronoDurationCountWindow's own gap just above (this branch
  // previously had a `.size()` arm reading ONLY literalInitElementCount,
  // which never terminates on a bare StringLiteral initializer, and no
  // arm at all for find/rfind/find_first_of/find_last_of/
  // find_first_not_of/find_last_not_of — so `std::string s = "AA";
  // s.size()` and every find-family result fell through undetermined,
  // A3.xfer.length's/A3.xfer.search's own rows). Checked BEFORE the
  // CXXMemberCallExpr is narrowed to a plain CallExpr below, the SAME
  // ordering the `.count()` branch above already takes ahead of it,
  // since CXXMemberCallExpr IS-A CallExpr. A non-string member call, or
  // a call shape stringMethodResultWindow does not recognize, falls
  // through to the plain-call check below unchanged (that function's own
  // decline is silent by design — see its own header doc comment).
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          RHS->IgnoreParenImpCasts())) {
    if (std::optional<SignedWindow> Result =
            stringMethodResultWindow(MemberCall))
      return Result;
  }

  // A conversion call's own IMAGE: `std::stoi(<text>)` returns an int
  // wherever it returns at all ([string.conversions] — the converted
  // value, throwing when the text holds none). Three images, tried in
  // order from most to least informative:
  //   1. A LITERAL text argument folds to the exact integer it spells
  //      ([string.conversions]'s own converted value is a compile-time
  //      fact when the text is — stoiLiteralTextValue,
  //      A1.seed.boundary's own `std::stoi(std::string("200"))`, {200}
  //      exactly, not the unconstrained full-int window this branch
  //      used to answer for every stoi call alike).
  //   2. A text argument whose own DECLARED TYPE is a digit-count
  //      `rfl::Pattern` narrows to that pattern's own integer image
  //      (stoiDeclaredPatternImage, A1.seed.conversion's own
  //      `std::stoi(s.value_)` with `s: const Digits3&`, [0, 999] —
  //      the grammar the text is already proven to match, not stoi's
  //      own unconstrained full-int image).
  //   3. Neither reads: the full int window ([string.conversions]'s
  //      own unconstrained image) — the failure arm is the language's
  //      own throw, the effect rows' business rather than this
  //      window's.
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(RHS->IgnoreParenImpCasts())) {
    if (const clang::FunctionDecl *Callee = Call->getDirectCallee()) {
      if (Callee->getQualifiedNameAsString() == "std::stoi" &&
          Call->getNumArgs() >= 1) {
        // The third argument is the base ([string.conversions]); it is
        // read when it is a literal, and the default 10 stands when the
        // call omits it. A non-literal base leaves the text unread.
        int Base = 10;
        bool BaseRead = true;
        if (Call->getNumArgs() >= 3) {
          std::optional<int64_t> Written =
              integerLiteralValue(Call->getArg(2)->IgnoreParenImpCasts());
          if (Written && *Written >= 2 && *Written <= 36)
            Base = static_cast<int>(*Written);
          else
            BaseRead = false;
        }
        if (BaseRead) {
          if (std::optional<int64_t> Literal =
                  stoiLiteralTextValue(Call->getArg(0), Base))
            return SignedWindow{*Literal, *Literal,
                                std::vector<int64_t>{*Literal}};
        }
        if (std::optional<SignedWindow> PatternImage =
                stoiDeclaredPatternImage(Context, Call->getArg(0)))
          return PatternImage;
        return SignedWindow{-2147483648LL, 2147483647LL};
      }
    }
    // A SAME-TU callee whose body states its return over its own
    // parameters. CallResultWindow.h already summarizes exactly this
    // shape — a single `return <expr>;` over fixed-width signed integer
    // parameters, with each parameter replaced by THIS call site's own
    // argument window — and its own argument reader narrows a caller
    // parameter by the guards dominating the call
    // (guardedVariableWindowAtUse), so `int32_t doubled(int32_t x) {
    // return x + x; }` called under an early return that pins `x` to
    // [0, 100] answers [0, 200].
    //
    // Without this arm the whole ladder had no reading for an in-TU call
    // at all: D1.guard's own `int32_t n = doubled(x);` declined at its
    // initializer even though the callee IS walked elsewhere in the same
    // run (SignedOverflow reports on `x + x` inside it), and the local
    // then carried nothing into the guard that narrows it — leaving the
    // sink to refute against a type seed rather than judge the walked
    // return.
    //
    // Tried after the recognized library shapes above and before the
    // element-read arms below, so a std::stoi or a container read keeps
    // its own tighter reading; a callee this summarizer cannot state
    // returns nothing and the ladder continues unchanged.
    if (std::optional<SignedWindow> Summarized =
            callResultWindowOf(Context, Call, Body))
      return Summarized;

    // Any OTHER call falls through to the arms below rather than ending
    // the ladder here. This branch used to `return std::nullopt` for
    // every call it did not recognize as std::stoi, and CXXOperatorCallExpr
    // and CXXMemberCallExpr are both CallExpr — so `filled[0]` (the
    // `operator[]` spelling a std::vector subscript takes), `v.at(0)`,
    // `v.front()`, `v.back()` and every std::accumulate/std::ranges call
    // stopped here, several hundred lines above the ELEMENT READ arm that
    // reads exactly those shapes. The whole mutated-write ladder
    // ([alg.fill], [numeric.iota], [alg.transform]) was therefore
    // unreachable from a local-binding initializer, which is the shape
    // every A7 transfer row is written in.
  }

  // `a + b` / `a - b` / `a * b` between two integer operands this
  // reader already derives. The result window is the pure arithmetic's
  // own — Arithmetic.h's mathematicalSumWindow/DifferenceWindow/
  // ProductWindow, the same endpoint rules that unit already proves,
  // read here rather than restated.
  //
  // Without this arm the ladder had NO binary-arithmetic reading at
  // all: `int64_t offset_ms = built.time_since_epoch().count() -
  // epoch_ms;` (A6.xfer.epoch) declined at its own initializer even
  // though both operands are exactly derivable — the `.count()` arm
  // above reads the left side and a named constant folds the right —
  // and the local then carried nothing into the guard that pins it.
  //
  // Each operand recurses through this same function under the SAME
  // enclosing conditions: a sub-expression of the initializer sits at
  // the position the initializer does, so the guards that bear on one
  // bear on the other.
  if (const auto *Arith =
          clang::dyn_cast<clang::BinaryOperator>(RHS->IgnoreParenImpCasts())) {
    clang::BinaryOperatorKind Op = Arith->getOpcode();
    if ((Op == clang::BO_Add || Op == clang::BO_Sub || Op == clang::BO_Mul) &&
        Arith->getType()->isIntegerType()) {
      std::optional<SignedWindow> Lhs = assignedValueWindow(
          Context, Arith->getLHS()->IgnoreParenImpCasts(), Conditions, Body);
      std::optional<SignedWindow> Rhs = assignedValueWindow(
          Context, Arith->getRHS()->IgnoreParenImpCasts(), Conditions, Body);
      if (Lhs && Rhs) {
        std::optional<SignedWindow> Result =
            Op == clang::BO_Add   ? mathematicalSumWindow(*Lhs, *Rhs)
            : Op == clang::BO_Sub ? mathematicalDifferenceWindow(*Lhs, *Rhs)
                                  : mathematicalProductWindow(*Lhs, *Rhs);
        if (Result) {
          // Two fully-known operand sets give a fully-known result set —
          // the pointwise image, not merely its hull. Kept to a small,
          // explicitly enumerable product the same way every other Exact
          // producer in this file is.
          if (Lhs->Exact && Rhs->Exact &&
              Lhs->Exact->size() * Rhs->Exact->size() <= 64) {
            std::vector<int64_t> Scatter;
            for (int64_t A : *Lhs->Exact)
              for (int64_t B : *Rhs->Exact)
                Scatter.push_back(Op == clang::BO_Add   ? A + B
                                  : Op == clang::BO_Sub ? A - B
                                                        : A * B);
            std::sort(Scatter.begin(), Scatter.end());
            Scatter.erase(std::unique(Scatter.begin(), Scatter.end()),
                          Scatter.end());
            Result->Exact = std::move(Scatter);
          }
          return Result;
        }
      }
      return std::nullopt;
    }
    // `a << k`, `a >> k`, `a | b`, `a & b`, `a ^ b` — the SHIFT and
    // BITWISE operators, over operands this reader derives.
    //
    // [expr.shift]/2 (specifications/cpp/source/expressions.tex) gives
    // `E1 << E2` the value "E1 x 2^E2, reduced modulo one more than the
    // maximum value representable in the result type" for an unsigned
    // result, and states it as E1 x 2^E2 outright when E1 is
    // non-negative and the value is representable — so a non-negative
    // operand whose product stays in range shifts to exactly that
    // product. `E1 >> E2` is E1/2^E2 for a non-negative E1.
    // [expr.bit.and], [expr.xor] and [expr.or] define their results
    // bit-for-bit off the operands' own base-2 representation.
    //
    // Read only where the answer is EXACT: both operand sets fully
    // known and small enough to enumerate, so the result is the
    // pointwise image rather than a hull. That is what a byte assembly
    // is — `(static_cast<uint32_t>(bytes[0]) << 24) | ... |
    // static_cast<uint32_t>(bytes[3])` over `uint8_t bytes[4] = {0, 0,
    // 1, 0}` computes exactly {256}, and every sub-expression of it is
    // a singleton the arms above already derive. Without these arms
    // this ladder had no shift or bitwise reading at all, so that whole
    // initializer answered nothing even though it is a compile-time
    // constant in all but name.
    //
    // A non-exact operand declines rather than serving an interval
    // bound: the hull rules for these operators are the transfer
    // ladder's business (TransferOps.cpp already proves them), and
    // restating a weaker version of them here would be a second,
    // thinner copy of the same claim.
    if ((Op == clang::BO_Shl || Op == clang::BO_Shr || Op == clang::BO_Or ||
         Op == clang::BO_And || Op == clang::BO_Xor) &&
        Arith->getType()->isIntegerType()) {
      std::optional<SignedWindow> Lhs = assignedValueWindow(
          Context, Arith->getLHS()->IgnoreParenImpCasts(), Conditions, Body);
      std::optional<SignedWindow> Rhs = assignedValueWindow(
          Context, Arith->getRHS()->IgnoreParenImpCasts(), Conditions, Body);
      if (!Lhs || !Rhs || !Lhs->Exact || !Rhs->Exact)
        return std::nullopt;
      if (Lhs->Exact->size() * Rhs->Exact->size() > 256)
        return std::nullopt;
      std::vector<int64_t> Values;
      for (int64_t A : *Lhs->Exact) {
        for (int64_t B : *Rhs->Exact) {
          if (Op == clang::BO_Shl || Op == clang::BO_Shr) {
            // A negative operand's shift is not stated by the clause
            // above, and a shift count outside [0, 63) is undefined
            // ([expr.shift]/1) — neither is answered.
            if (A < 0 || B < 0 || B > 62)
              return std::nullopt;
            if (Op == clang::BO_Shr) {
              Values.push_back(A >> B);
              continue;
            }
            // The product must be representable, or the clause's
            // modular reduction applies and this exact reading is not
            // the value.
            if (B >= 62 || A > (std::numeric_limits<int64_t>::max() >> B))
              return std::nullopt;
            Values.push_back(A << B);
            continue;
          }
          if (A < 0 || B < 0)
            return std::nullopt;
          Values.push_back(Op == clang::BO_Or    ? (A | B)
                           : Op == clang::BO_And ? (A & B)
                                                 : (A ^ B));
        }
      }
      if (Values.empty())
        return std::nullopt;
      std::sort(Values.begin(), Values.end());
      Values.erase(std::unique(Values.begin(), Values.end()), Values.end());
      return SignedWindow{Values.front(), Values.back(), Values};
    }
    // `a % b` — the REMAINDER. [expr.mul]/4 (specifications/cpp/source/
    // expressions.tex lines 7386-7399) states it through the identity
    // `(a/b)*b + a%b == a` with `/` yielding "the algebraic quotient
    // with any fractional part discarded" — truncation toward zero — so
    // the remainder carries the sign of the DIVIDEND and its magnitude
    // is strictly below the divisor's.
    //
    // Read only over a divisor window this reader derives and that
    // excludes zero (the clause makes a zero divisor undefined, so a
    // window admitting it states no result), and only over a dividend
    // whose SIGN the derivation settles:
    //   - a dividend window with no negative value gives [0, |b|max - 1];
    //   - a dividend with no positive value gives [-(|b|max - 1), 0].
    //
    // A dividend whose window STRADDLES zero is not answered. The sign
    // rule allows [-(|b|max - 1), |b|max - 1] there, and that window is
    // true — but it is true of the DIVIDEND WINDOW, not of the program's
    // value, and the straddling window is itself usually the mark of a
    // dividend nothing narrowed (a Rep's full range standing in for a
    // count no clause positions). Answering the two-sided form then
    // hands the sink a set the program does not prove and refutes a
    // declared window the value satisfies — D7.count's own `millis %
    // 151`, where `millis` is a system_clock count and
    // [time.clock.system] positions that clock's epoch nowhere this
    // reader can state. Declining leaves the position undetermined,
    // naming the initializer that blocked, which is the honest verdict
    // for a dividend whose own set was never derived.
    if (Op == clang::BO_Rem && Arith->getType()->isIntegerType()) {
      std::optional<SignedWindow> Lhs = assignedValueWindow(
          Context, Arith->getLHS()->IgnoreParenImpCasts(), Conditions, Body);
      std::optional<SignedWindow> Rhs = assignedValueWindow(
          Context, Arith->getRHS()->IgnoreParenImpCasts(), Conditions, Body);
      if (!Lhs || !Rhs)
        return std::nullopt;
      // A divisor window straddling or touching zero admits the
      // undefined case; only a strictly-positive or strictly-negative
      // window states a bound.
      if (Rhs->Lo <= 0 && Rhs->Hi >= 0)
        return std::nullopt;
      int64_t LoMagnitude = Rhs->Lo < 0 ? -Rhs->Lo : Rhs->Lo;
      int64_t HiMagnitude = Rhs->Hi < 0 ? -Rhs->Hi : Rhs->Hi;
      int64_t MaxMagnitude = std::max(LoMagnitude, HiMagnitude);
      if (MaxMagnitude < 1)
        return std::nullopt;
      int64_t Bound = MaxMagnitude - 1;
      if (Lhs->Lo >= 0)
        return SignedWindow{0, Bound};
      if (Lhs->Hi <= 0)
        return SignedWindow{-Bound, 0};
      return std::nullopt;
    }
  }

  if (const auto *Cast = clang::dyn_cast<clang::ExplicitCastExpr>(RHS->IgnoreParens())) {
    if (Cast->getType()->isIntegerType()) {
      // Integer-to-integer: [conv.integral] p3 states one rule for every
      // destination — "the result is the unique value of the destination
      // type that is congruent to the source integer modulo 2^N, where N
      // is the width of the destination type" (specifications/cpp/source/
      // expressions.tex lines 1013-1018). A window that already fits the
      // destination crosses unchanged (the congruence is the identity
      // there); one that does not is REDUCED, since the clause names a
      // unique result for every source value rather than leaving the
      // conversion unread. `static_cast<uint8_t>(300)` is exactly {44}.
      if (std::optional<SignedWindow> Operand = assignedValueWindow(
              Context, Cast->getSubExpr()->IgnoreParenImpCasts(), Conditions,
              Body))
        return integralConversionWindow(Context, *Operand, Cast->getType());
      // A float-to-integer cast's own IMAGE ([conv.fpint]: the
      // fractional part is discarded — truncation toward zero) over a
      // float operand whose window floatOperandWindow derives: the
      // truncated endpoints. Outside int's own range, or underivable,
      // declines.
      if (Body) {
        std::optional<FloatWindow> Operand =
            floatOperandWindow(Context, *Body, Cast->getSubExpr(), Conditions);
        if (Operand && std::isfinite(Operand->Lo) &&
            std::isfinite(Operand->Hi) && Operand->Lo >= -2147483648.0 &&
            Operand->Hi <= 2147483647.0) {
          int64_t TruncLo = static_cast<int64_t>(std::trunc(Operand->Lo));
          int64_t TruncHi = static_cast<int64_t>(std::trunc(Operand->Hi));
          SignedWindow Truncated{TruncLo, TruncHi};
          // trunc's own image over a CONTIGUOUS real interval [a, b]
          // is every integer in [trunc(a), trunc(b)] with no gaps
          // ([conv.fpint] applied pointwise over a dense domain) — a
          // fully-known, finite construction the same way a literal or
          // a membership-guard's own array is, so it owes its own
          // Exact scatter the same "fully known owes its exact set"
          // claim WindowNarrowing.h's own doc comment states
          // (A1.seed.conversion's own trunc_float_outside row: x in
          // [200.5, 201.5] truncates to EXACTLY {200, 201}, not merely
          // a hull that happens to admit only those two values).
          // Bounded to a small span — the same "a small, explicitly
          // enumerable closed set" scope every other Exact producer in
          // this file already keeps (a local array's own literal
          // member count), not a resource cap on an otherwise-unsound
          // wider claim.
          if (TruncHi - TruncLo <= 64) {
            std::vector<int64_t> Scatter;
            for (int64_t V = TruncLo; V <= TruncHi; ++V)
              Scatter.push_back(V);
            Truncated.Exact = std::move(Scatter);
          }
          return Truncated;
        }
      }
      return std::nullopt;
    }
  }

  // An ELEMENT READ — `v[0]`, `v.at(0)`, `v.front()`, `v.back()`. What
  // one position of a sequence holds is stated by the container's own
  // construction and by whatever statement wrote it ([sequence.reqmts]
  // gives the read that position's element; [alg.fill], [numeric.iota],
  // [alg.transform] and a `v[K] = x` assignment each state what is
  // there), and the flowing path already derives all of it.
  //
  // This ladder had NO subscript arm at all, so a local whose initializer
  // is an element read — `int32_t first = doubled[0];`, the shape every
  // A7 transfer row is written in — derived nothing here and the name
  // carried nothing into its uses, even where the write that filled the
  // container states its contents exactly. Asking the SAME reader the
  // flowing path asks is what makes one construct have one answer.
  //
  // Each sub-expression of the read (the index, an element of the
  // construction, the value a `v[K] = x` wrote) is derived through THIS
  // function under the same enclosing conditions, so a guarded parameter
  // written into a slot arrives with its guard applied. The recursion
  // terminates because every such sub-expression is a strict
  // sub-expression of the read.
  if (Body) {
    std::vector<declared_judgment::GuardFact> Facts;
    Facts.reserve(Conditions.size());
    for (const clang::Expr *Cond : Conditions)
      Facts.push_back(declared_judgment::GuardFact{Cond, /*Truth=*/true});
    declared_judgment::OperandWindowFn readOperand =
        [&](const clang::Expr *Operand) -> std::optional<SignedWindow> {
      return assignedValueWindow(Context, Operand->IgnoreParenImpCasts(),
                                 Conditions, Body);
    };
    if (std::optional<SignedWindow> Element = declared_judgment::elementReadWindow(
            RHS->IgnoreParenImpCasts(), readOperand, Facts, Body))
      return Element;

    // A LENGTH READ — `xs.size()`. A sequence's set is both its element
    // set and its length window, and the reader above answers only the
    // first half plus the length a CONSTRUCTION, a span, an accumulation
    // loop, a concatenation or a set operation states. When none of
    // those applies — the container is a PARAMETER, and no statement in
    // this body established its count — the honest window is still
    // size_type's own non-negative range ([container.reqmts]:
    // `c.size()` is "the number of elements in the container", a count,
    // never negative), narrowed by every enclosing `xs.size() <op>
    // literal` conjunct.
    //
    // That reader already exists on the FlowFacts side and the flowing
    // path already asks it; this ladder never did, so
    // `int32_t length = static_cast<int32_t>(xs.size());` over a
    // `const std::vector<int32_t>&` parameter derived nothing at all and
    // the name carried nothing into its uses — A7.seed.literal's own
    // outside half, whose designated answer IS [0, inf).
    //
    // Asked AFTER elementReadWindow so every construction- and
    // write-derived count above still wins: this arm only ever adds the
    // seed where those answered nothing.
    if (const clang::ValueDecl *Container =
            declared_judgment::sequenceLengthTarget(RHS->IgnoreParenCasts()))
      if (std::optional<SignedWindow> Length =
              declared_judgment::sequenceLengthWindow(
                  Context, Container, Facts, Body,
                  RHS->getBeginLoc()))
        return Length;
  }

  // A bare LOCAL name standing as a sub-expression — the `millis` in
  // `millis % 151`. Its own initializer is what decides its value, and
  // this same reader derives it, so the name is read through to that
  // initializer rather than left unread. Without this arm every binary
  // arm above could only combine literals, constants and parameters:
  // an operand that is a local computed one line earlier (D7.count's
  // own `int64_t millis = ...count();`) stopped the whole expression.
  //
  // Only a local that is NEVER WRITTEN after its initializer is read
  // this way — otherwise the initializer is not what the name holds
  // here, the same gate knownConditionTruth above already applies for
  // a bool local. The recursion terminates because a local's own
  // initializer cannot name it ([basic.scope.pdecl] puts the point of
  // declaration after the declarator, so the name is not yet in scope
  // for its own initializer), and each step moves to a DIFFERENT,
  // earlier-declared local.
  if (const auto *Ref =
          clang::dyn_cast<clang::DeclRefExpr>(RHS->IgnoreParenImpCasts())) {
    if (const auto *Local = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Local->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Local) &&
          Local->hasInit() && Body && neverWrittenAfterInit(*Local, *Body) &&
          !Context.getSourceManager().isInSystemHeader(Local->getLocation())) {
        if (std::optional<SignedWindow> FromInit = assignedValueWindow(
                Context, Local->getInit()->IgnoreParenImpCasts(), Conditions,
                Body))
          return FromInit;
      }
    }
  }

  const clang::ParmVarDecl *Param = signedParam(RHS);
  if (!Param)
    return std::nullopt;
  std::optional<SignedWindow> Window =
      signedIntegerWindow(Context, Param->getType());
  if (!Window)
    return std::nullopt;
  SignedWindow Narrowed = *Window;
  for (const clang::Expr *Cond : Conditions)
    narrowWindowByCondition(Cond, Param, Narrowed);
  return Narrowed;
}

/// The hull of two windows — [min(Lo,Lo'), max(Hi,Hi')] — the value an
/// if-guarded assignment contributes when joined with the value that
/// held before the guard: the branch may or may not run, so the use
/// site admits either. When BOTH sides are themselves fully-known
/// scatters, the join is too — the sorted, deduplicated union of both
/// sides' own Exact sets, the same "fully known owes its exact set"
/// claim the ternary-arm joins in this file and in DeclaredJudgment.cpp
/// already state (A1.seed.conversion's own trunc_float_outside row: a
/// dominating if with no reassignment to Var joins Var's own seed
/// value with itself through this exact function — BeforeIf both
/// times — and previously lost the seed's own {200, 201} Exact scatter
/// here even though THEN and ELSE are the identical value). A MIXED
/// join (only one side Exact) leaves Exact unset, the same
/// hull-only-when-not-fully-known floor every other Exact producer in
/// this file already keeps.
SignedWindow joinWindows(const SignedWindow &A, const SignedWindow &B) {
  SignedWindow Joined{std::min(A.Lo, B.Lo), std::max(A.Hi, B.Hi)};
  if (A.Exact && B.Exact) {
    std::vector<int64_t> Union(*A.Exact);
    Union.insert(Union.end(), B.Exact->begin(), B.Exact->end());
    std::sort(Union.begin(), Union.end());
    Union.erase(std::unique(Union.begin(), Union.end()), Union.end());
    Joined.Exact = std::move(Union);
  }
  return Joined;
}

/// True when Branch contains a nested if, a loop (for/while/do), or a
/// nested function/lambda anywhere inside it — the forms
/// localVarWindowAtUse declines rather than reads, since this walk
/// only attempts straight-line code plus a single level of
/// if-branching (narrow_sum's own shape), never a general
/// control-flow join.
class NestedFormVisitor : public clang::RecursiveASTVisitor<NestedFormVisitor> {
public:
  bool VisitIfStmt(clang::IfStmt *) {
    Found = true;
    return false;
  }
  bool VisitForStmt(clang::ForStmt *) {
    Found = true;
    return false;
  }
  bool VisitWhileStmt(clang::WhileStmt *) {
    Found = true;
    return false;
  }
  bool VisitDoStmt(clang::DoStmt *) {
    Found = true;
    return false;
  }
  bool VisitFunctionDecl(clang::FunctionDecl *) {
    Found = true;
    return false;
  }
  bool VisitLambdaExpr(clang::LambdaExpr *) {
    Found = true;
    return false;
  }
  bool Found = false;
};

/// True when Branch is nullptr (an absent else — trivially readable)
/// or contains none of NestedFormVisitor's declined forms.
bool branchReadable(const clang::Stmt *Branch) {
  if (!Branch)
    return true;
  NestedFormVisitor Visitor;
  Visitor.TraverseStmt(const_cast<clang::Stmt *>(Branch));
  return !Visitor.Found;
}

/// Reads every top-level `Var = RHS;` assignment inside Branch — a
/// single assignment statement, or every top-level assignment
/// statement inside a CompoundStmt (`{ ... }`) — and folds them left
/// to right into Seed (sequential reassignment inside the same
/// branch replaces, exactly as the outer statement-list walk does).
/// Conditions is the enclosing if-guard, passed through so a
/// parameter-sourced RHS can be narrowed by it. Returns std::nullopt
/// when an assignment's RHS is not one of the two shapes
/// assignedValueWindow reads.
std::optional<SignedWindow>
foldBranchAssignments(clang::ASTContext &Context, const clang::Stmt *Branch,
                       const clang::VarDecl &Var,
                       const std::vector<const clang::Expr *> &Conditions,
                       const SignedWindow &Seed,
                       const clang::CompoundStmt *Body) {
  std::optional<SignedWindow> Value = Seed;
  auto applyIfAssignsVar = [&](const clang::Stmt *S) {
    const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S);
    if (!BO || BO->getOpcode() != clang::BO_Assign)
      return true;
    const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
        BO->getLHS()->IgnoreParenImpCasts());
    if (!Ref || Ref->getDecl() != &Var)
      return true;
    Value = assignedValueWindow(Context, BO->getRHS(), Conditions, Body);
    return Value.has_value();
  };

  if (!Branch)
    return Value;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Branch)) {
    for (const clang::Stmt *S : Compound->body()) {
      if (!applyIfAssignsVar(S))
        return std::nullopt;
    }
    return Value;
  }
  if (!applyIfAssignsVar(Branch))
    return std::nullopt;
  return Value;
}

/// Every top-level `if` whose THEN-branch source range contains
/// DeclLoc — the same THEN-BRANCH ENCLOSURE shape
/// guardedParamWindowAtUse's own condition-collecting loop reads for a
/// PARAMETER's use, restated here for a LOCAL's own DECLARATION site.
/// localVarWindowAtUse's own seed read (Var.getInit()) previously
/// passed an empty Conditions list to assignedValueWindow, so a
/// declaration NESTED inside a dominating `if` (`if (x >= 0 && x <=
/// 9) { int32_t result = c ? x : y; }` — A1.xfer.cond's own
/// cond_inside/cond_union_inside/cond_outside rows, where `result`'s
/// declaration sits inside the guard rather than at Body's own top
/// level) never saw the guard that already narrows a bare-parameter
/// ternary arm the SAME way it narrows any other guarded-parameter
/// read in this file. Walked only over Body's own top-level statement
/// list, one level of THEN-branch nesting (mirrors every other reader
/// in this file's own "top-level if, not a general dominance
/// computation" scope) — an else-branch is not collected here since
/// assignedValueWindow's own Conditions list is TRUE-fact-only
/// (narrowWindowByCondition, never the false-side reader).
std::vector<const clang::Expr *>
conditionsDominatingDecl(clang::ASTContext &Context,
                         const clang::CompoundStmt &Body,
                         clang::SourceLocation DeclLoc) {
  std::vector<const clang::Expr *> Conditions;
  clang::SourceRange DeclRange(DeclLoc, DeclLoc);
  for (const clang::Stmt *S : Body.body()) {
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || !If->getCond())
      continue;
    if (If->getThen() &&
        If->getThen()->getSourceRange().fullyContains(DeclRange)) {
      Conditions.push_back(If->getCond());
      // One more level of THEN-nesting — B1.keep.offset's own "single
      // level of if-branching" floor restated one level deeper, since
      // a guard's own then-branch can itself hold a further guarded
      // declaration (not exercised by any current fixture, kept for
      // the same reason guardedParamWindowAtUse's own single loop
      // does not special-case a one-if corpus).
      if (const auto *Nested = clang::dyn_cast<clang::CompoundStmt>(If->getThen())) {
        for (const clang::Stmt *Inner : Nested->body()) {
          const auto *InnerIf = clang::dyn_cast<clang::IfStmt>(Inner);
          if (InnerIf && InnerIf->getCond() && InnerIf->getThen() &&
              InnerIf->getThen()->getSourceRange().fullyContains(DeclRange))
            Conditions.push_back(InnerIf->getCond());
        }
      }
    }
  }
  return Conditions;
}

/// Every VarDecl an expression READS — every DeclRefExpr naming a
/// variable anywhere under Root. localVarWindowAtUse uses this to ask
/// which names a local's own initializer depends on, so it can check
/// that none of them is mutated between the declaration and the use
/// before applying a guard that holds only at the USE to the
/// initializer's own derivation.
class ReadNamesVisitor : public clang::RecursiveASTVisitor<ReadNamesVisitor> {
public:
  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl()))
      Names.insert(Var);
    return true;
  }
  llvm::DenseSet<const clang::VarDecl *> Names;
};

/// True when any name in Names is assigned to, compound-assigned to,
/// incremented, decremented, or has its address taken anywhere under
/// Root. A `const` global anchor and a by-value parameter that is never
/// written are both answered false, which is exactly the case the
/// caller needs to admit.
class NameMutatedVisitor
    : public clang::RecursiveASTVisitor<NameMutatedVisitor> {
public:
  explicit NameMutatedVisitor(const llvm::DenseSet<const clang::VarDecl *> &Names)
      : Names(Names) {}

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->isAssignmentOp())
      noteIfNamed(BO->getLHS());
    return true;
  }
  bool VisitUnaryOperator(clang::UnaryOperator *UO) {
    if (UO->isIncrementDecrementOp() || UO->getOpcode() == clang::UO_AddrOf)
      noteIfNamed(UO->getSubExpr());
    return true;
  }

  bool Mutated = false;

private:
  void noteIfNamed(const clang::Expr *E) {
    const auto *Ref =
        clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
    if (!Ref)
      return;
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (Var && Names.contains(Var))
      Mutated = true;
  }

  const llvm::DenseSet<const clang::VarDecl *> &Names;
};

/// True when every name Init reads is provably unmutated across the
/// whole of Body. Checked over the WHOLE body rather than the
/// declaration-to-use range: this walk reads statements as a
/// sequential list with one level of if-branching, so a write anywhere
/// (inside a branch, after the use) is a shape it does not order
/// reliably, and the conservative answer is the one that keeps the
/// guard-at-the-use reading sound.
bool initializerNamesAreStable(const clang::CompoundStmt &Body,
                                const clang::Expr &Init) {
  ReadNamesVisitor Reads;
  Reads.TraverseStmt(const_cast<clang::Expr *>(&Init));
  if (Reads.Names.empty())
    return true;
  NameMutatedVisitor Mutations(Reads.Names);
  Mutations.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  return !Mutations.Mutated;
}

/// Every top-level `if` whose THEN-branch contains UseLoc — the
/// use-site twin of conditionsDominatingDecl just above, walked over
/// the same one-level-of-THEN-nesting scope.
std::vector<const clang::Expr *>
conditionsDominatingUse(const clang::CompoundStmt &Body,
                        clang::SourceLocation UseLoc) {
  std::vector<const clang::Expr *> Conditions;
  clang::SourceRange UseRange(UseLoc, UseLoc);
  for (const clang::Stmt *S : Body.body()) {
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || !If->getCond() || !If->getThen())
      continue;
    if (!If->getThen()->getSourceRange().fullyContains(UseRange))
      continue;
    Conditions.push_back(If->getCond());
    if (const auto *Nested =
            clang::dyn_cast<clang::CompoundStmt>(If->getThen())) {
      for (const clang::Stmt *Inner : Nested->body()) {
        const auto *InnerIf = clang::dyn_cast<clang::IfStmt>(Inner);
        if (InnerIf && InnerIf->getCond() && InnerIf->getThen() &&
            InnerIf->getThen()->getSourceRange().fullyContains(UseRange))
          Conditions.push_back(InnerIf->getCond());
      }
    }
  }
  return Conditions;
}

} // namespace

std::optional<SignedWindow>
localVarWindowAtUse(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                     const clang::VarDecl &Var, clang::SourceLocation UseLoc) {
  if (!Var.hasInit())
    return std::nullopt;
  if (isAddressTakenAnywhere(Body, Var))
    return std::nullopt;
  // A local declared inside a SYSTEM HEADER is not this unit's
  // construct. Reading a library template's own internals — the
  // `__first1`/`__last1` iterators inside libc++'s
  // lexicographical_compare_three_way, reached when a comparison in the
  // fixture instantiates it — derives a binding in code the fixture
  // never wrote, and localizes the leaf into an SDK header rather than
  // onto the construct that actually blocked. The same
  // SourceManager::isInSystemHeader gate CallResultWindow.cpp,
  // ExternalModule.cpp and AggregateMemberShape.cpp already draw at
  // their own collection boundaries.
  if (Context.getSourceManager().isInSystemHeader(Var.getLocation()))
    return std::nullopt;

  clang::SourceManager &SM = Context.getSourceManager();
  auto precedesUse = [&SM, UseLoc](clang::SourceLocation Loc) {
    return SM.isBeforeInTranslationUnit(Loc, UseLoc);
  };

  std::vector<const clang::Expr *> SeedConditions =
      conditionsDominatingDecl(Context, Body, Var.getBeginLoc());
  // A guard that holds at the USE also constrains a value the
  // declaration computed EARLIER, whenever every name the initializer
  // read still holds the value it read. `int32_t offset_ms =
  // duration_cast<milliseconds>(t - REFERENCE).count();` followed by
  // `if (t == END) { ... offset_ms ... }` is exactly that shape: the
  // guard states nothing about offset_ms itself, it states a position
  // for `t`, and [time.point.comparisons] (time.tex:2481) reduces that
  // comparison to the two time_since_epoch() durations — which is what
  // re-anchors `t` onto REFERENCE and makes `t - REFERENCE` the
  // singleton the sink needs. Without these conditions the difference
  // is derived at the declaration, where no guard is in scope, and
  // states no window at all.
  //
  // Sound because the initializer is a pure function of the names it
  // read and those names are unmutated (initializerNamesAreStable):
  // the value bound at the declaration IS the value at the use, so a
  // fact true of the operands at the use is true of the bound value
  // there too. When a name IS mutated the conditions are dropped and
  // the derivation reads exactly as it did before.
  if (initializerNamesAreStable(Body, *Var.getInit())) {
    for (const clang::Expr *Cond : conditionsDominatingUse(Body, UseLoc)) {
      if (std::find(SeedConditions.begin(), SeedConditions.end(), Cond) ==
          SeedConditions.end())
        SeedConditions.push_back(Cond);
    }
  }
  // THE BINDING LEDGER's recording site. This is where a local's bound
  // value is derived FOR ITS DECLARATION — the C++ analog of an
  // environment write. The span opened here holds that whole
  // sub-derivation, and the ledger keys it by Var so a read that stops
  // at the bare name `offset_ms` can reclaim the walk it never made.
  //
  // The span's own range is the INITIALIZER's, not the use's, so when
  // this derivation opens directly under the root at a line other than
  // the requested one it is refused — and that refusal is exactly the
  // case the ledger exists for: recordsBindingFor then records nothing,
  // and a nested re-derivation at the requested line records instead.
  std::optional<SignedWindow> Current;
  {
    SpanScope Binding("local-binding-derivation", Var.getInit());
    Binding.recordsBindingFor(&Var);
    Current = assignedValueWindow(
        Context, Var.getInit()->IgnoreParenImpCasts(), SeedConditions, &Body);
    if (Current)
      Binding.answered(declared_judgment::windowSpelling(*Current));
    else
      // The initializer read nothing, and without a gate the span
      // carried only the construct — a position blocked here localized
      // to "the trace carries no declined span" and named nothing to
      // fix. The gate says which premise failed: this reader walked the
      // whole initializer and no sub-reader handed back a window for it.
      declineSpan(Context, "local-binding-initializer-window-not-derived",
                  Var.getInit(), Var.getInit(),
                  "no window — this local's initializer is none of the "
                  "shapes the assigned-value reader derives, so the name "
                  "carries nothing into its uses");
  }
  // The initializer stated nothing, but a GUARD dominating the use can
  // still state the value outright — `size_t length = a.size(); if
  // (length == 5)` proves {5} inside the arm however the initializer was
  // computed, since [stmt.if] makes the condition hold throughout the
  // taken branch and the local is not written in between.
  //
  // What that guard is allowed to narrow is the question this arm has to
  // get right. The initializer went UNREAD, so the set the local ranges
  // over here is UNKNOWN — not the declared type's range. A guard only
  // REMOVES values, and removing from unknown leaves unknown, so seeding
  // the type range and folding a guard into it does not turn unknown
  // into a derived set: it produces a window the program never proved,
  // and the containment check downstream then refutes a value against
  // it. D1.guard's own `int32_t n = doubled(x); if (n < 5) { Person
  // p{.age = n}; }` is exactly that shape — the call went unread, the
  // one-sided `n < 5` moved only Hi, and the seed reached the sink as
  // [-2147483648, 4], refuting Age at a position the program proves is
  // inside it.
  //
  // The ONE case where the guard's answer is the program's answer is a
  // guard (or a conjunction of them) that pins the local to exactly ONE
  // value. A set already down to a single member has nothing left for
  // the unread initializer to disagree about: whatever the initializer
  // computed, control reached this statement, so the value IS that
  // member. `if (length == 5)` therefore still answers {5}. Anything
  // wider declines, and the position names the initializer that blocked
  // it — the same singleton escape guardedLocalWindow (FlowingWindow.cpp)
  // already draws over its own type seed, for the same reason.
  if (!Current && Var.getType()->isIntegerType() &&
      neverWrittenAfterInit(Var, Body)) {
    bool GuardNamesLocal = false;
    for (const clang::Expr *Cond : conditionsDominatingUse(Body, UseLoc)) {
      ReadNamesVisitor Named;
      Named.TraverseStmt(const_cast<clang::Expr *>(Cond));
      if (Named.Names.count(&Var))
        GuardNamesLocal = true;
    }
    if (GuardNamesLocal) {
      if (std::optional<SignedWindow> Seed =
              signedIntegerWindow(Context, Var.getType())) {
        SignedWindow Pinned = *Seed;
        for (const clang::Expr *Cond : conditionsDominatingUse(Body, UseLoc))
          narrowWindowByCondition(Cond, &Var, Pinned);
        // Exactly one member left, and only then. An EMPTY window is an
        // unreachable path rather than a determination, so it declines
        // here too.
        if (Pinned.Lo == Pinned.Hi)
          Current = SignedWindow{Pinned.Lo, Pinned.Hi,
                                 std::vector<int64_t>{Pinned.Lo}};
      }
    }
  }
  if (!Current)
    return std::nullopt;

  for (const clang::Stmt *S : Body.body()) {
    if (!precedesUse(S->getBeginLoc()))
      break;

    // A DeclStmt only matters here when it is Var's OWN declaration,
    // already read above as the seed value — skip it (and every other
    // declaration) rather than re-reading it as an assignment.
    if (clang::isa<clang::DeclStmt>(S))
      continue;

    // A plain top-level assignment `Var = RHS;` replaces Current.
    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
      if (BO->getOpcode() == clang::BO_Assign) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            BO->getLHS()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Var) {
          std::optional<SignedWindow> Assigned =
              assignedValueWindow(Context, BO->getRHS(), {}, &Body);
          if (!Assigned)
            return std::nullopt;
          Current = Assigned;
        }
        continue;
      }
      // Any other BinaryOperator opcode at top level does not touch
      // Var directly enough to read here; a compound assignment
      // (`Var += 1`) is a CompoundAssignOperator, a distinct AST node
      // handled by the branch below (it is never read either).
      continue;
    }
    if (clang::isa<clang::CompoundAssignOperator>(S) ||
        clang::isa<clang::UnaryOperator>(S)) {
      // `Var += 1`, `Var++`/`Var--` — not one of the two shapes this
      // reads. Only decline the derivation if the mutated operand is
      // actually Var; anything else is irrelevant and skipped.
      const clang::Expr *Operand = nullptr;
      if (const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(S))
        Operand = CAO->getLHS();
      else if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(S))
        Operand = UO->getSubExpr();
      const auto *Ref = Operand ? clang::dyn_cast<clang::DeclRefExpr>(
                                       Operand->IgnoreParenImpCasts())
                                 : nullptr;
      if (Ref && Ref->getDecl() == &Var)
        return std::nullopt;
      continue;
    }

    // A RANGE-FOR whose body assigns Var leaves it holding the JOIN of
    // its pre-loop value and every value the body can put there.
    // [stmt.ranged] expands the loop to a `for` over the range's
    // iterators, so the body runs once per element and MAY run zero
    // times — which is what keeps the pre-loop value in the answer — and
    // an assignment inside it replaces Var on the iterations that do
    // run. Neither path is chosen by anything this reader can see, so
    // the value at the use is one of them: their join.
    //
    // Every assignment in the body must itself be readable. One that is
    // not means the loop can leave a value this reader cannot name, and
    // the join would then claim a set the program does not prove — so
    // the whole derivation declines rather than answering from the
    // assignments it happened to read.
    if (const auto *RangeFor = clang::dyn_cast<clang::CXXForRangeStmt>(S)) {
      bool AssignsVar = false;
      bool Unreadable = false;
      std::optional<SignedWindow> Joined = *Current;
      std::function<void(const clang::Stmt *)> walkBody =
          [&](const clang::Stmt *Inner) {
            if (!Inner || Unreadable)
              return;
            const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Inner);
            const clang::Expr *Lhs = nullptr;
            const clang::Expr *Rhs = nullptr;
            if (BO && BO->getOpcode() == clang::BO_Assign) {
              Lhs = BO->getLHS();
              Rhs = BO->getRHS();
            } else if (const auto *Op =
                           clang::dyn_cast<clang::CXXOperatorCallExpr>(Inner);
                       Op && Op->getOperator() == clang::OO_Equal &&
                       Op->getNumArgs() == 2) {
              // A CLASS-typed local's assignment is spelled as a call to
              // its own `operator=` ([over.ass]), which stores the right
              // operand the same way the built-in assignment does.
              Lhs = Op->getArg(0);
              Rhs = Op->getArg(1);
            }
            if (Lhs && Rhs) {
              const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                  Lhs->IgnoreParenImpCasts());
              if (Ref && Ref->getDecl() == &Var) {
                AssignsVar = true;
                std::optional<SignedWindow> Assigned = assignedValueWindow(
                    Context, Rhs->IgnoreParenImpCasts(), {}, &Body);
                if (!Assigned) {
                  Unreadable = true;
                  return;
                }
                Joined = Joined ? joinWindows(*Joined, *Assigned) : Assigned;
              }
            }
            // A compound assignment or an increment on Var accumulates
            // across iterations, which is not a join of two states and
            // is not read here.
            if (const auto *CAO =
                    clang::dyn_cast<clang::CompoundAssignOperator>(Inner)) {
              const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                  CAO->getLHS()->IgnoreParenImpCasts());
              if (Ref && Ref->getDecl() == &Var)
                Unreadable = true;
            }
            if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(Inner);
                UO && (UO->isIncrementDecrementOp())) {
              const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                  UO->getSubExpr()->IgnoreParenImpCasts());
              if (Ref && Ref->getDecl() == &Var)
                Unreadable = true;
            }
            for (const clang::Stmt *Child : Inner->children())
              walkBody(Child);
          };
      walkBody(RangeFor->getBody());
      if (!AssignsVar)
        continue;
      if (Unreadable || !Joined)
        return std::nullopt;
      Current = Joined;
      continue;
    }

    // Any OTHER loop whose body assigns Var leaves a value this
    // straight-line walk does not derive: a counted `for`, a `while`, a
    // `do` all run their body an unknown number of times, and an
    // assignment inside one can put a value there that the pre-loop
    // window does not contain. Skipping such a loop kept the pre-loop
    // value as the answer, which is a set the program stopped proving
    // the moment the loop wrote the name.
    if (clang::isa<clang::ForStmt>(S) || clang::isa<clang::WhileStmt>(S) ||
        clang::isa<clang::DoStmt>(S)) {
      bool Writes = false;
      std::function<void(const clang::Stmt *)> scan =
          [&](const clang::Stmt *Inner) {
            if (!Inner || Writes)
              return;
            const clang::Expr *Target = nullptr;
            if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Inner);
                BO && BO->isAssignmentOp())
              Target = BO->getLHS();
            else if (const auto *Op =
                         clang::dyn_cast<clang::CXXOperatorCallExpr>(Inner);
                     Op && Op->getOperator() == clang::OO_Equal &&
                     Op->getNumArgs() == 2)
              Target = Op->getArg(0);
            else if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(Inner);
                     UO && UO->isIncrementDecrementOp())
              Target = UO->getSubExpr();
            if (Target)
              if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
                      Target->IgnoreParenImpCasts()))
                if (Ref->getDecl() == &Var)
                  Writes = true;
            for (const clang::Stmt *Child : Inner->children())
              scan(Child);
          };
      scan(S);
      if (Writes)
        return std::nullopt;
      continue;
    }

    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If)
      continue;

    // Decline anything but a single level of if-branching: a nested
    // if, a loop, or a nested function/lambda inside either branch
    // means this straight-line-plus-one-level walk does not attempt
    // the shape.
    if (!branchReadable(If->getThen()) || !branchReadable(If->getElse()))
      return std::nullopt;

    // UseLoc sitting INSIDE this if's own then-branch (A13.edge.process's
    // own `if (n >= 0 && n <= 150) { Person p{.age = n}; }`, no
    // reassignment of Var anywhere in the branch) is not "after the
    // whole if" — the loop's own precedesUse gate above tests only
    // S->getBeginLoc(), which is the IF's own start, so it does not
    // stop before descending into a guard that CONTAINS the use. Read
    // dominated-by-guard here, directly: the guard's own condition
    // holds unconditionally at the use (there is no join with a path
    // the guard being false — that path never reaches this statement),
    // so narrow BeforeIf by the condition and return, the same
    // "dominating then-branch narrows the read directly" reading
    // conditionsDominatingDecl already takes for a declaration nested
    // the same way. Falling through to the join logic below instead
    // (as if the use were after the if) previously answered the
    // UNNARROWED pre-if window for every such use — a false positive
    // at the in-set branch, the row's own soundness trap.
    clang::SourceRange UseRange(UseLoc, UseLoc);
    if (If->getThen() && If->getThen()->getSourceRange().fullyContains(UseRange)) {
      SignedWindow Dominated = *Current;
      narrowWindowByCondition(If->getCond(), &Var, Dominated);
      std::optional<SignedWindow> ThenSeed = foldBranchAssignments(
          Context, If->getThen(), Var, {If->getCond()}, Dominated, &Body);
      return ThenSeed;
    }

    std::vector<const clang::Expr *> Conditions{If->getCond()};
    SignedWindow BeforeIf = *Current;

    // The THEN-branch's own condition narrows a parameter-sourced
    // assignment inside it; the fall-through-if-no-else path carries
    // BeforeIf unchanged, so seeding ThenValue's fold with BeforeIf
    // and reading no assignment leaves it BeforeIf exactly.
    std::optional<SignedWindow> ThenValue = foldBranchAssignments(
        Context, If->getThen(), Var, Conditions, BeforeIf, &Body);
    if (!ThenValue)
      return std::nullopt;

    // An absent `else` means that path carries BeforeIf unchanged too
    // (the condition is false there, so Var keeps its pre-if value);
    // a present `else` reads its own assignments the same way, with
    // no condition narrowing (the condition is FALSE on this path).
    std::optional<SignedWindow> ElseValue =
        foldBranchAssignments(Context, If->getElse(), Var, {}, BeforeIf, &Body);
    if (!ElseValue)
      return std::nullopt;

    // Both branches may or may not run relative to each other from
    // the use site's point of view (the use is after the whole if),
    // so the value there is the hull of whichever the THEN-branch
    // leaves Var at and whichever the ELSE-branch (or the unchanged
    // fall-through) leaves it at.
    Current = joinWindows(*ThenValue, *ElseValue);
  }

  return Current;
}

} // namespace clang::tidy::refined
