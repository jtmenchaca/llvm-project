#include "WindowNarrowing.h"
#include "ChronoDurationWindow.h"
#include "DeclNames.h"
#include "DeclaredRefinement.h"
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
#include <algorithm>
#include <cmath>
#include <functional>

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
  if (const auto *MemberCall = clang::dyn_cast<clang::CXXMemberCallExpr>(
          RHS->IgnoreParenImpCasts())) {
    const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
    if (Method && simpleName(Method) == "count") {
      if (std::optional<SignedWindow> Counted = chronoDurationCountWindow(
              Context, MemberCall->getImplicitObjectArgument(), Body))
        return Counted;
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
    return std::nullopt;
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

} // namespace

std::optional<SignedWindow>
localVarWindowAtUse(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                     const clang::VarDecl &Var, clang::SourceLocation UseLoc) {
  if (!Var.hasInit())
    return std::nullopt;
  if (isAddressTakenAnywhere(Body, Var))
    return std::nullopt;

  clang::SourceManager &SM = Context.getSourceManager();
  auto precedesUse = [&SM, UseLoc](clang::SourceLocation Loc) {
    return SM.isBeforeInTranslationUnit(Loc, UseLoc);
  };

  std::vector<const clang::Expr *> SeedConditions =
      conditionsDominatingDecl(Context, Body, Var.getBeginLoc());
  std::optional<SignedWindow> Current =
      assignedValueWindow(Context, Var.getInit()->IgnoreParenImpCasts(),
                          SeedConditions, &Body);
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

    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If)
      continue;

    // Decline anything but a single level of if-branching: a nested
    // if, a loop, or a nested function/lambda inside either branch
    // means this straight-line-plus-one-level walk does not attempt
    // the shape.
    if (!branchReadable(If->getThen()) || !branchReadable(If->getElse()))
      return std::nullopt;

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
