#include "FloatPremise.h"
#include "DerivationTrace.h"
#include "MathSuite.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/OperationKinds.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/LangOptions.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Basic/TargetInfo.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cmath>
#include <limits>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

/// True when T is `double` or `float` (the two binary floating-point
/// sorts the fixture's shapes are stated over — `long double` is
/// excluded: its format is not pinned to IEEE-754 the way `double`/
/// `float` are on every target this walk has read, so a premise read
/// over it would need its own TargetInfo query this unit does not
/// build). Declared in FloatPremise.h: the fact exporter (FactExport.cpp)
/// reads this same recognizer before asking this unit for a window.
bool isBinaryFloatType(clang::QualType T) {
  const auto *BT = T.getCanonicalType()->getAs<clang::BuiltinType>();
  if (!BT)
    return false;
  return BT->getKind() == clang::BuiltinType::Double ||
         BT->getKind() == clang::BuiltinType::Float;
}

namespace {

/// Peels casts/parens down to a DeclRefExpr naming a float/double
/// ParmVarDecl, or nullptr — the same "read the parameter a set rides
/// on" shape WindowNarrowing.h's signedParam takes for the integer
/// axis, restated here for the float sorts since SignedWindow's own
/// int64 storage cannot hold a binary64 value.
const clang::ParmVarDecl *floatParam(const clang::Expr *E) {
  const auto *DRE =
      clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
  if (!DRE)
    return nullptr;
  const auto *PVD = clang::dyn_cast<clang::ParmVarDecl>(DRE->getDecl());
  if (!PVD || !isBinaryFloatType(PVD->getType()))
    return nullptr;
  return PVD;
}

/// The same peel down to ANY float/double VarDecl a name designates — a
/// LOCAL as well as a parameter. A guard comparison reads the identical
/// bound off either (`computed <= 150.0` states the same thing about a
/// local as `a <= 150.0` states about a parameter), so the comparison
/// table below is written over this rather than over floatParam alone.
const clang::VarDecl *floatNamedVar(const clang::Expr *E) {
  const auto *DRE =
      clang::dyn_cast<clang::DeclRefExpr>(E->IgnoreParenImpCasts());
  if (!DRE)
    return nullptr;
  const auto *VD = clang::dyn_cast<clang::VarDecl>(DRE->getDecl());
  if (!VD || !isBinaryFloatType(VD->getType()))
    return nullptr;
  return VD;
}

/// True when E is a floating-point literal reading exactly 0.0 (`0.0`,
/// `0.0f`, `0.`, ...) — arith.5's float-division-by-zero shape names
/// the RHS as a literal zero, not an arbitrary zero-valued expression.
bool isFloatZeroLiteral(const clang::Expr *E) {
  const auto *FL =
      clang::dyn_cast<clang::FloatingLiteral>(E->IgnoreParenImpCasts());
  if (!FL)
    return false;
  return FL->getValue().isPosZero() || FL->getValue().isNegZero();
}

/// E's own value as a finite double, or nothing — declines a
/// FloatingLiteral reading NaN or +-infinity (a hex-float or decimal
/// literal cannot actually spell either in valid C++, so this guard is
/// defensive rather than reachable, kept because every FloatWindow
/// producer in this file states its finite-endpoints invariant
/// explicitly rather than assuming it). llvm::APFloat::convertToDouble
/// is exact for a `double`-typed literal and lossy-but-still-finite for
/// a `float`-typed one (the literal's own semantics narrower than
/// IEEEdouble); either way the result is a real, finite double, which
/// is all a FloatWindow endpoint needs to be.
///
/// A UnaryOperator(UO_Minus) or UO_Plus directly wrapping a
/// FloatingLiteral is read here too — `-100.0` and `+1.0` are how a
/// negative or explicitly-positive literal bound actually parses (the
/// literal token itself is always unsigned; the sign is a separate
/// unary operator node), so a reader matching only a bare
/// FloatingLiteral silently declined every negative literal bound
/// (measured: r-math-loops.cpp's sqrt_of_negative_window/
/// log_of_nonpositive_window guards, `x >= -100.0 && x <= -1.0`,
/// never narrowed at all, since `-100.0`/`-1.0` are each a UnaryOperator
/// over a positive FloatingLiteral). UO_Minus negates the recursively-
/// read point value; UO_Plus is the identity. Recursion (rather than a
/// single non-recursive peel) reads `- -1.0`/`+ +1.0` the same way it
/// reads any other nested paren/cast wrapping, though no fixture row
/// spells that; it terminates at the first non-unary-sign,
/// non-paren/cast node, same as the base case above.
///
/// An IntegerLiteral is read here too — `x >= 0 && x <= 1` (bare `0`
/// and `1`, not `0.0`/`1.0`) is how the membership corpus's own bound
/// spelling states a double guard's endpoints throughout A2/A14
/// (measured: every A14.guard/A14.sink/A14.xfer/A2.xfer row's guard
/// comparison and every recognized-name math-call argument's own
/// numeric-literal seed uses a bare integer token — `0`, `1`, `4`,
/// `8`, `100`, `3`, `5`, `10`, `150`, `710` — that reaches this
/// function as an IntegerLiteral wrapped in the implicit
/// integer-to-floating ImplicitCastExpr the comparison's usual
/// arithmetic conversion inserts; this function's own
/// IgnoreParenImpCasts call, above, already strips that cast on the
/// way in, leaving the bare IntegerLiteral node a FloatingLiteral-only
/// dyn_cast rejects outright). APInt::roundToDouble(isSigned) is exact for every value
/// this corpus spells (each fits well inside a double's 53-bit
/// mantissa; roundToDouble only loses precision past 2^53, which none
/// of these bounds approach) — isSigned is read off the literal's own
/// type (IntTy is signed, UnsignedIntTy/UnsignedLongTy etc. are not)
/// rather than assumed, so an unsigned literal's value is read as
/// unsigned even though C++ has no unsigned-integer-literal token
/// spelling without a `u` suffix.
std::optional<double> floatLiteralValue(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(E)) {
    if (UO->getOpcode() == clang::UO_Minus) {
      std::optional<double> Inner = floatLiteralValue(UO->getSubExpr());
      return Inner ? std::optional<double>(-*Inner) : std::nullopt;
    }
    if (UO->getOpcode() == clang::UO_Plus)
      return floatLiteralValue(UO->getSubExpr());
  }
  if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E)) {
    bool IsSigned = IL->getType()->isSignedIntegerType();
    return IL->getValue().roundToDouble(IsSigned);
  }
  const auto *FL = clang::dyn_cast<clang::FloatingLiteral>(E);
  if (!FL)
    return std::nullopt;
  const llvm::APFloat &Value = FL->getValue();
  if (!Value.isFinite())
    return std::nullopt;
  bool LosesInfo = false;
  llvm::APFloat AsDouble = Value;
  AsDouble.convert(llvm::APFloat::IEEEdouble(),
                    llvm::APFloat::rmNearestTiesToEven, &LosesInfo);
  return AsDouble.convertToDouble();
}

/// A single finite literal read as the degenerate window [V, V] — the
/// point-window shape a float-literal operand contributes to the
/// addition/subtraction/multiplication derivation below.
std::optional<FloatWindow> floatLiteralWindow(const clang::Expr *E) {
  std::optional<double> Value = floatLiteralValue(E);
  if (!Value)
    return std::nullopt;
  return FloatWindow{*Value, *Value};
}

/// The window one plain-assignment RHS (or a declaration's own
/// initializer) contributes to a LOCAL double/float VarDecl's window —
/// the float-sort restatement of WindowNarrowing.cpp's own
/// assignedValueWindow, reading a float literal RHS directly, OR a
/// recognized <cmath> call result via MathSuite.h's noSeamMathCallWindow
/// (D2.propagate.cpp's spec_then_spec_inside: `double s1 =
/// std::sqrt(16.0); double s2 = std::sqrt(s1);` — s1's own window must
/// be readable this way before s2's sqrt argument can be). EnclosingConditions
/// is empty for every caller today: this reader only ever sees a
/// straight-line initializer or top-level `=` assignment (its own
/// class-level doc comment states "no if-branch join"), so a call RHS
/// here is never inside an `if`'s THEN-branch — a bare ParmVarDecl RHS
/// is declined either way, the same way the caller declines a
/// bare-parameter operand directly: its window is the full,
/// NaN/infinity-admitting binary64 domain, not a finite bound this
/// straight-line derivation can fold in as an endpoint.
std::optional<FloatWindow>
assignedFloatValueWindow(clang::ASTContext &Context,
                          const clang::CompoundStmt &Body,
                          const clang::Expr *RHS) {
  if (std::optional<FloatWindow> Literal = floatLiteralWindow(RHS))
    return Literal;
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(
          RHS->IgnoreParenImpCasts()))
    return noSeamMathCallWindow(Context, Body, Call, /*EnclosingConditions=*/{});
  return std::nullopt;
}

/// Derives a LOCAL double/float VarDecl's FloatWindow at a use site by
/// reading its declaration initializer and every top-level plain `=`
/// assignment inside Body that textually precedes UseLoc — the
/// float-sort restatement of WindowNarrowing.h's localVarWindowAtUse
/// (declared there for SignedWindow/int64 only, so it cannot itself
/// carry a double bound), scoped down to the shapes actually needed
/// here: straight-line reassignment only, no if-branch join, since no
/// fixture row yet states a guarded-then-reassigned local double the
/// way a-plain-types.cpp's narrow_sum states for int. Declines (returns
/// std::nullopt), naming exactly the shapes this does not attempt:
///   - Var has no initializer at its declaration.
///   - Var's address is ever taken anywhere in Body (an aliased local's
///     value may change through the alias between statements this walk
///     reads as sequential).
///   - Var is ever passed to a non-const lvalue-reference parameter
///     anywhere in Body — the callee may store through that reference,
///     the same unread write an address alias can make.
///   - Any assignment's RHS (or the declaration's own initializer) is
///     not a float literal and not a recognized no-seam <cmath> call
///     (assignedFloatValueWindow's own noSeamMathCallWindow read) —
///     another variable, a compound expression, a bare parameter read,
///     or a call MathSuite.h does not answer without a KernelSeam
///     (exp/log/trig/cbrt/hypot) are none of them a finite bound this
///     reads.
///   - A compound assignment (`b += 1.0`) or increment/decrement.
///   - An assignment sits inside any if/for/while/do — this reads
///     straight-line code only, no branch join.
std::optional<FloatWindow>
localFloatVarWindowAtUse(clang::ASTContext &Context,
                          const clang::CompoundStmt &Body,
                          const clang::VarDecl &Var,
                          clang::SourceLocation UseLoc) {
  if (!Var.hasInit())
    return std::nullopt;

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
  AddressTakenVisitor AddrVisitor(Var);
  AddrVisitor.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  if (AddrVisitor.AddressTaken)
    return std::nullopt;

  // A call passing Var to a non-const lvalue-reference parameter can
  // store through that reference, exactly the way an alias through a
  // taken address can — `double parsed = 0;
  // std::from_chars(first, last, parsed);` leaves parsed holding the
  // parsed value ([charconv.from.chars]: "value is set to the parsed
  // value"), not its initializer. The statement walk below reads plain
  // assignments only, so it would carry the initializer's window past
  // such a call and answer a value the program never has. Decline the
  // whole derivation instead, the same way an address-taken local
  // declines. A const& parameter only reads Var and is left alone.
  class ReferenceWriteVisitor
      : public clang::RecursiveASTVisitor<ReferenceWriteVisitor> {
  public:
    explicit ReferenceWriteVisitor(const clang::VarDecl &Var) : Var(Var) {}
    bool VisitCallExpr(clang::CallExpr *Call) {
      const clang::FunctionDecl *Callee = Call->getDirectCallee();
      if (!Callee)
        return true;
      unsigned Count =
          std::min<unsigned>(Call->getNumArgs(), Callee->getNumParams());
      for (unsigned I = 0; I != Count; ++I) {
        clang::QualType ParamType = Callee->getParamDecl(I)->getType();
        if (!ParamType->isLValueReferenceType())
          continue;
        if (ParamType.getNonReferenceType().isConstQualified())
          continue;
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            Call->getArg(I)->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Var)
          WrittenByReference = true;
      }
      return true;
    }
    bool WrittenByReference = false;

  private:
    const clang::VarDecl &Var;
  };
  ReferenceWriteVisitor RefVisitor(Var);
  RefVisitor.TraverseStmt(const_cast<clang::CompoundStmt *>(&Body));
  if (RefVisitor.WrittenByReference)
    return std::nullopt;

  clang::SourceManager &SM = Context.getSourceManager();
  auto precedesUse = [&SM, UseLoc](clang::SourceLocation Loc) {
    return SM.isBeforeInTranslationUnit(Loc, UseLoc);
  };

  std::optional<FloatWindow> Current = assignedFloatValueWindow(
      Context, Body, Var.getInit()->IgnoreParenImpCasts());
  if (!Current)
    return std::nullopt;

  for (const clang::Stmt *S : Body.body()) {
    if (!precedesUse(S->getBeginLoc()))
      break;
    if (clang::isa<clang::DeclStmt>(S))
      continue;

    if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(S)) {
      if (BO->getOpcode() == clang::BO_Assign) {
        const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
            BO->getLHS()->IgnoreParenImpCasts());
        if (Ref && Ref->getDecl() == &Var) {
          std::optional<FloatWindow> Assigned =
              assignedFloatValueWindow(Context, Body, BO->getRHS());
          if (!Assigned)
            return std::nullopt;
          Current = Assigned;
        }
        continue;
      }
      continue;
    }
    if (clang::isa<clang::CompoundAssignOperator>(S) ||
        clang::isa<clang::UnaryOperator>(S)) {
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

    // An `if` whose own branch CONTAINS the use site is not a branch
    // this walk has to join — it is the guard the use sits under. The
    // loop's own precedesUse gate tests only S->getBeginLoc(), which is
    // the IF's own start, so a use nested inside the guard does not stop
    // the walk before reaching here, and declining sent every guarded
    // read back with no window at all. D2.guard's own `double n =
    // std::sqrt(x); if (n < 5) { ... static_cast<int32_t>(n) ... }` is
    // exactly that shape: the sqrt call IS read (its sibling row, whose
    // identical cast sits at top level with no `if` in the function,
    // derives {151} and judges it), and only the enclosing guard made
    // this one decline — leaving the conversion reader to serve the
    // destination type's whole range and refute Age against it.
    //
    // Nothing inside the enclosing guard has assigned Var: the walk
    // above reads every top-level statement before this one, and a
    // write nested in the branch would have to precede the use inside
    // it, which the assignment arms below the branch never see. So
    // rather than descend, the value carried to the guard is the value
    // read at the use, and the walk simply stops here with it. Whatever
    // the guard PROVES about that value is the caller's own narrowing to
    // apply, not this reader's — this answers where the value came FROM.
    clang::SourceRange UseRange(UseLoc, UseLoc);
    if (const auto *If = clang::dyn_cast<clang::IfStmt>(S)) {
      if ((If->getThen() &&
           If->getThen()->getSourceRange().fullyContains(UseRange)) ||
          (If->getElse() &&
           If->getElse()->getSourceRange().fullyContains(UseRange)))
        break;
    }

    // Any OTHER if/for/while/do reaching this point (one the use does
    // not sit inside, so a genuine branch join stands between the value
    // read here and the use) is out of scope for this straight-line-only
    // reader — decline rather than approximate the join.
    if (clang::isa<clang::IfStmt>(S) || clang::isa<clang::ForStmt>(S) ||
        clang::isa<clang::WhileStmt>(S) || clang::isa<clang::DoStmt>(S))
      return std::nullopt;
  }

  return Current;
}

} // namespace

bool applyFloatComparisonBound(const clang::Expr *Cond,
                                const clang::VarDecl *Param,
                                FloatWindow &Window) {
  // A null Param would compare equal to floatNamedVar's own nullptr
  // decline below and read a bound off a comparison naming no variable
  // at all.
  if (!Param)
    return false;
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin)
    return false;

  clang::BinaryOperatorKind Op = Bin->getOpcode();
  const clang::Expr *LHS = Bin->getLHS();
  const clang::Expr *RHS = Bin->getRHS();

  // Normalize to `param <op> literal` — the mirrored spelling
  // (`0.0 <= a`) states the same bound with the comparison reversed,
  // exactly the shape WindowNarrowing.cpp's applyComparisonBound reads
  // for the integer axis.
  std::optional<double> Bound;
  if (floatNamedVar(LHS) == Param) {
    Bound = floatLiteralValue(RHS);
  } else if (floatNamedVar(RHS) == Param) {
    Bound = floatLiteralValue(LHS);
    switch (Op) {
    case clang::BO_LT:
      Op = clang::BO_GT;
      break;
    case clang::BO_LE:
      Op = clang::BO_GE;
      break;
    case clang::BO_GT:
      Op = clang::BO_LT;
      break;
    case clang::BO_GE:
      Op = clang::BO_LE;
      break;
    default:
      break;
    }
  }
  if (!Bound)
    return false;

  // NaN-exclusion is IEEE 754's own rule, not an extra check here: a
  // TRUE `a >= 0.0` (or any of the four ordering opcodes below) already
  // proves `a` is not NaN on this branch, since every ordering
  // comparison involving NaN reads FALSE per fp.1 — the same premise
  // isOrderingOpcode's own doc comment cites for the bare-comparison
  // shape. Reading the bound below is everything a sound narrowing
  // needs once the comparison itself is known true.
  switch (Op) {
  case clang::BO_GT:
  case clang::BO_GE:
    // Both `>` and `>=` are read as a non-strict lower bound: this
    // walk narrows to the closed window a guard PROVES contains every
    // value the guard admits, and does not need the strict-vs-non-strict
    // distinction the integer axis needs (there is no exact
    // `+1`/`-1` adjacent double the way there is an adjacent int) —
    // `a > 0.0` and `a >= 0.0` both narrow Window.Lo to no less than
    // 0.0, a sound (if not maximally tight) enclosure either way.
    Window.Lo = std::max(Window.Lo, *Bound);
    return true;
  case clang::BO_LT:
  case clang::BO_LE:
    Window.Hi = std::min(Window.Hi, *Bound);
    return true;
  default:
    return false;
  }
}

bool narrowFloatWindowByCondition(const clang::Expr *Cond,
                                   const clang::VarDecl *Param,
                                   FloatWindow &Window) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (Bin && Bin->getOpcode() == clang::BO_LAnd) {
    bool Left = narrowFloatWindowByCondition(Bin->getLHS(), Param, Window);
    bool Right = narrowFloatWindowByCondition(Bin->getRHS(), Param, Window);
    return Left || Right;
  }
  return applyFloatComparisonBound(Cond, Param, Window);
}

std::optional<FloatWindow> guardedFloatParamWindow(
    const clang::ParmVarDecl *Param,
    const std::vector<const clang::Expr *> &EnclosingConditions) {
  FloatWindow Window{-std::numeric_limits<double>::infinity(),
                      std::numeric_limits<double>::infinity()};
  for (const clang::Expr *Cond : EnclosingConditions)
    narrowFloatWindowByCondition(Cond, Param, Window);

  // The finite-both-sides gate: a one-sided guard (`a >= 0.0` alone)
  // proves Param excludes NaN on this branch but leaves the other
  // bound at +-infinity, which is not a FloatWindow this unit's
  // outward-rounding arithmetic is sound over (its own invariant is
  // BOTH endpoints finite, stated in FloatPremise.h's own doc comment)
  // — decline rather than serve an infinite "window."
  if (!std::isfinite(Window.Lo) || !std::isfinite(Window.Hi))
    return std::nullopt;
  return Window;
}

std::optional<FloatWindow> guardedFloatLocalWindow(
    const clang::VarDecl *Local,
    const std::vector<const clang::Expr *> &EnclosingConditions) {
  if (!Local)
    return std::nullopt;
  FloatWindow Window{-std::numeric_limits<double>::infinity(),
                      std::numeric_limits<double>::infinity()};
  for (const clang::Expr *Cond : EnclosingConditions)
    narrowFloatWindowByCondition(Cond, Local, Window);

  // The SAME finite-both-sides gate a parameter's guards pass, and here
  // it carries the whole soundness argument rather than only the
  // arithmetic's finite-endpoint invariant.
  //
  // A local's value comes from its initializer, and when that
  // initializer went unread — `double computed = x * 2.5;` over a bare
  // double parameter, whose product this unit's straight-line reader has
  // no case for — the set the local ranges over is UNKNOWN. A guard only
  // REMOVES values, so narrowing unknown on ONE side leaves unknown: the
  // residual still reaches to an infinity, and serving it would state a
  // set the program never proved.
  //
  // TWO-sided is different in kind. `if (computed >= 0 && computed <=
  // 150)` does not narrow an unknown base, it ENCLOSES the value
  // outright: whatever the initializer computed, control reached this
  // statement, so [stmt.if] makes both conjuncts true here and the value
  // lies in [0, 150] — a complete claim that needs nothing from the
  // initializer at all. (IEEE 754 makes every ordering comparison false
  // on NaN, so a true two-sided ordering guard has already excluded NaN
  // and both infinities on this branch, which is what makes the enclosure
  // finite as well as complete.)
  //
  // So the gate below is exactly the determined/undetermined line for a
  // local: both bounds finite is the program's own proven set; anything
  // less declines, and A14.sink.invariant's own guarded row determines
  // where its unguarded sibling does not.
  if (!std::isfinite(Window.Lo) || !std::isfinite(Window.Hi))
    return std::nullopt;
  if (Window.Lo > Window.Hi)
    return std::nullopt;
  return Window;
}

namespace {

/// Rounds V outward (away from the true real-number result) toward the
/// direction Enclosure needs: std::nextafter(V, -infinity) for a lower
/// bound, std::nextafter(V, +infinity) for an upper bound. This is the
/// soundness step the class comment below states plainly: the sum (or
/// difference, or one corner of a product) of two doubles computed in
/// double arithmetic is ALREADY the correctly-rounded (round-to-nearest,
/// ties-to-even) result of the exact real sum, per IEEE 754 and the
/// is_iec559 premise (specifications/cpp/source/support.tex line 1547,
/// numeric_limits<double>::is_iec559) — but "correctly rounded to
/// nearest" is not the same as "rounded toward the enclosure direction
/// this interval needs." Stepping one ULP further outward with
/// nextafter is what turns a nearest-rounded point value into a sound
/// enclosure of the true real-valued endpoint sum, the same outward-
/// rounding interval-arithmetic technique the task's own instruction
/// names: "use std::nextafter toward +-infinity on the computed
/// endpoints; that is the sound enclosure without assuming exact
/// endpoint arithmetic."
double roundOutward(double V, bool TowardPositiveInfinity) {
  return std::nextafter(V,
                         TowardPositiveInfinity
                             ? std::numeric_limits<double>::infinity()
                             : -std::numeric_limits<double>::infinity());
}

} // namespace

std::optional<FloatWindow>
floatOperandWindow(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                    const clang::Expr *Operand,
                    const std::vector<const clang::Expr *>
                        &EnclosingConditions) {
  if (std::optional<FloatWindow> Literal = floatLiteralWindow(Operand))
    return Literal;

  if (const clang::ParmVarDecl *Param = floatParam(Operand))
    return guardedFloatParamWindow(Param, EnclosingConditions);

  const auto *Ref =
      clang::dyn_cast<clang::DeclRefExpr>(Operand->IgnoreParenImpCasts());
  if (!Ref)
    return std::nullopt;
  const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
  if (!Var || !Var->isLocalVarDecl() || !isBinaryFloatType(Var->getType()))
    return std::nullopt;
  if (std::optional<FloatWindow> Origin =
          localFloatVarWindowAtUse(Context, Body, *Var, Ref->getBeginLoc()))
    return Origin;
  // The value's ORIGIN went unread, but a two-sided guard enclosing this
  // read still states the set outright — see guardedFloatLocalWindow for
  // why a complete enclosure needs nothing from the initializer, and why
  // a one-sided guard over an unread base is not one. Last, so the
  // initializer's own (tighter, and per-position exact) reading wins
  // wherever it answers.
  //
  // Without this arm a guarded local reached the conversion reader with
  // NO window at all, and [conv.fpint]'s unbounded-operand arm then
  // served the destination type's whole range — refuting Age at
  // A14.sink.invariant's guarded row, whose guard proves [0, 150].
  return guardedFloatLocalWindow(Var, EnclosingConditions);
}

FloatWindow derivedAdditionWindow(const FloatWindow &A, const FloatWindow &B) {
  double Lo = roundOutward(A.Lo + B.Lo, /*TowardPositiveInfinity=*/false);
  double Hi = roundOutward(A.Hi + B.Hi, /*TowardPositiveInfinity=*/true);
  return FloatWindow{Lo, Hi};
}

FloatWindow derivedSubtractionWindow(const FloatWindow &A,
                                      const FloatWindow &B) {
  double Lo = roundOutward(A.Lo - B.Hi, /*TowardPositiveInfinity=*/false);
  double Hi = roundOutward(A.Hi - B.Lo, /*TowardPositiveInfinity=*/true);
  return FloatWindow{Lo, Hi};
}

FloatWindow derivedMultiplicationWindow(const FloatWindow &A,
                                         const FloatWindow &B) {
  double Corners[4] = {A.Lo * B.Lo, A.Lo * B.Hi, A.Hi * B.Lo, A.Hi * B.Hi};
  double Min = *std::min_element(Corners, Corners + 4);
  double Max = *std::max_element(Corners, Corners + 4);
  return FloatWindow{roundOutward(Min, /*TowardPositiveInfinity=*/false),
                      roundOutward(Max, /*TowardPositiveInfinity=*/true)};
}

namespace {

/// True for the five relational/equality opcodes IEEE 754 states are
/// unconditionally FALSE when either operand is NaN (fp.1's own
/// premise) — `<`, `<=`, `>`, `>=`, `==`, and `!=` (`!=` is TRUE for
/// NaN rather than false, the one exception to the "always false"
/// rule, but it is still an ordering-sensitive comparison this walk
/// has no NaN-aware member for, so it is named the same way).
bool isOrderingOpcode(clang::BinaryOperatorKind Op) {
  switch (Op) {
  case clang::BO_LT:
  case clang::BO_LE:
  case clang::BO_GT:
  case clang::BO_GE:
  case clang::BO_EQ:
  case clang::BO_NE:
    return true;
  default:
    return false;
  }
}

/// The IEEE-754 band premise's first half (fp.1): true when the
/// target's own `double`/`float` format IS binary64/binary32 —
/// `std::numeric_limits<double>::is_iec559`'s compile-time-decidable
/// content, read off TargetInfo rather than trusted by default, since
/// a target with a non-IEEE double format (rare, but not excluded by
/// the standard) would make every binary64 claim this walk states
/// unsound. Compared against llvm::APFloat's own named semantics, the
/// same comparison TargetInfo::getDoubleFormat()'s callers use
/// elsewhere in clang to recognize IEEE conformance.
bool targetIsIEEEBinary64(const clang::ASTContext &Context) {
  return &Context.getTargetInfo().getDoubleFormat() ==
         &llvm::APFloat::IEEEdouble();
}

} // namespace

bool targetIsIEEEBinary64Public(const clang::ASTContext &Context) {
  return targetIsIEEEBinary64(Context);
}

namespace {

/// The IEEE-754 band premise's second half (fp.3, PLAN.md's Band
/// premises section): true when the TU's own LangOptions carries a
/// fast-math-family flag that refuses NaN/Inf/rounding guarantees the
/// binary64 theory assumes, read as the same FastMath ||
/// UnsafeFPMath || NoHonorNaNs || NoHonorInfs shape
/// RefinedCheck::checkBandPremises already reads off
/// ASTContext::getLangOpts() for its own per-TU diagnostic.
bool tuLevelFastMathActive(const clang::LangOptions &LangOpts) {
  return LangOpts.FastMath || LangOpts.UnsafeFPMath ||
         LangOpts.NoHonorNaNs || LangOpts.NoHonorInfs;
}

/// The addition's own per-expression fast-math state (the pragma-aware
/// half of the premise read): BinaryOperator::getFPFeaturesInEffect
/// resolves any enclosing `#pragma clang fp fast` / `#pragma
/// float_control` override stored on the expression itself, falling
/// back to the TU-wide LangOptions when no such pragma scopes this
/// specific site — the mechanism PLAN.md's band-premises section asks
/// for ("grounded to the exact read point"), applied at the
/// expression the addition sits at rather than only at the TU. Neither
/// h-floats.cpp row (add_two_doubles nor add_under_fast_math) actually
/// wraps its `a + b` in such a pragma today — the fixture's own prose
/// states add_under_fast_math is "compiled under -ffast-math" as a
/// distinct compilation of the same source text, not a pragma-scoped
/// region within one compilation — so this per-expression read
/// resolves identically to the TU-wide read for both rows in a single
/// invocation over this file; see checkFloatPremises' own comment for
/// how the two rows are told apart today.
bool siteLevelFastMathActive(const clang::BinaryOperator *BO,
                              const clang::LangOptions &LangOpts) {
  clang::FPOptions FPFeatures = BO->getFPFeaturesInEffect(LangOpts);
  return FPFeatures.getNoHonorNaNs() || FPFeatures.getNoHonorInfs() ||
         FPFeatures.getAllowFPReassociate() ||
         FPFeatures.getAllowApproxFunc();
}

/// Collects every comparison leaf of Cond into Leaves, peeling `&&` the
/// same way WindowNarrowing.h's narrowWindowByCondition does (an `||`
/// or any other join is not a guard shape narrowWindowByCondition
/// reads either, so its leaves are not excluded here — nothing in
/// WindowNarrowing consumes them as guard leaves, so this unit's own
/// comparison recognizer is the only reader left for them). Called on
/// every `if` condition this visitor's TraverseIfStmt sees, so that
/// VisitBinaryOperator can tell a guard-condition comparison apart
/// from a bare one before it decides whether to report.
void collectAndGuardLeaves(const clang::Expr *Cond,
                            std::vector<const clang::Expr *> &Leaves) {
  const clang::Expr *Stripped = Cond->IgnoreParenImpCasts();
  Leaves.push_back(Stripped);
  // `&&`, `||`, and `!` are all guard structure, not guard leaves: a
  // comparison underneath any of them is still a comparison the
  // narrowing machinery owns for this position, so it is marked too.
  // Peeling only `&&` left `!(x < 0)`'s own inner comparison unmarked
  // (measured on A2.guard.eq's self_eq_excludes_nan, whose
  // `!(x < 0) && !(x > 1) && x == x` guard reported two bare-comparison
  // undetermineds for leaves the guard fold already reads).
  if (const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(Stripped);
      Bin && (Bin->getOpcode() == clang::BO_LAnd ||
              Bin->getOpcode() == clang::BO_LOr)) {
    collectAndGuardLeaves(Bin->getLHS(), Leaves);
    collectAndGuardLeaves(Bin->getRHS(), Leaves);
    return;
  }
  if (const auto *Not = clang::dyn_cast<clang::UnaryOperator>(Stripped);
      Not && Not->getOpcode() == clang::UO_LNot)
    collectAndGuardLeaves(Not->getSubExpr(), Leaves);
}

/// One RecursiveASTVisitor collecting the three float-axis shapes this
/// unit recognizes (arithmetic, zero-division, comparison), scoped to
/// one FunctionDecl body. The arithmetic shape's own verdict — a
/// determined window recorded silently, or one of two undetermined
/// names reported — is decided later, at checkFloatPremises' report
/// time, once the band premise and each operand's own window are read;
/// this visitor only recognizes the SITE (any `+`/`-`/`*` over two
/// float/double-typed operands), not which verdict it will get.
///
/// The comparison shape (nan-comparison-unordered-not-modeled) reads
/// ONLY a comparison whose own truth value IS what the surrounding
/// code does with it directly — the fixture's is_non_negative row
/// (`return x >= 0.0;`), where the comparison's result is the
/// function's answer and no other member reads the comparison at all.
/// A comparison that instead serves as an `if` guard's condition (or a
/// `&&`-joined leaf of one), the way truncate_in_range's `x >= 0.0 &&
/// x <= 100.0` does, is left entirely to the narrowing machinery
/// WindowNarrowing.h's narrowWindowByCondition/applyComparisonBound
/// already own for that position — this unit does not re-diagnose a
/// comparison a different reader is already responsible for. Every
/// other comparison position (a bare return, a variable initializer,
/// an argument, ...) still reads as the bare shape and is reported.
class FloatSiteCollector
    : public clang::RecursiveASTVisitor<FloatSiteCollector> {
public:
  /// One collected arithmetic site alongside every `if` condition whose
  /// THEN-branch encloses it — the same EnclosingConditions shape
  /// GuardedDivide.cpp's DivisionCollector::Found carries, read later
  /// by guardedFloatParamWindow to narrow a bare ParmVarDecl operand.
  struct ArithmeticSite {
    const clang::BinaryOperator *Site;
    std::vector<const clang::Expr *> EnclosingConditions;
  };

  explicit FloatSiteCollector(clang::ASTContext &Context) : Context(Context) {}

  /// Marks every `&&`-leaf of If's own condition as a guard leaf (for
  /// the comparison shape's own exclusion, unchanged from before), AND
  /// tracks the condition itself on ActiveConditions while traversing
  /// the THEN-branch only — mirrors GuardedDivide.cpp's DivisionCollector
  /// ::TraverseIfStmt, so an arithmetic site inside the THEN-branch
  /// knows every guard that holds where it runs. The condition
  /// expression itself is still traversed directly (unlike
  /// DivisionCollector, which never visits it): an arithmetic site
  /// INSIDE the condition (e.g. `if ((a + b) > 0.0)`) is still a real
  /// arithmetic site this unit should collect, even though it is also,
  /// separately, a guard leaf the comparison shape excludes — the two
  /// concerns (collecting arithmetic sites vs. excluding guard-leaf
  /// comparisons) are independent, and skipping the condition entirely
  /// would silently stop collecting arithmetic sites that happen to sit
  /// inside a guard. The ELSE-branch is walked without the condition
  /// pushed onto ActiveConditions: the condition is FALSE there, so it
  /// proves nothing about either operand on that path.
  bool TraverseIfStmt(clang::IfStmt *If) {
    if (const clang::Expr *Cond = If->getCond()) {
      collectAndGuardLeaves(Cond, GuardLeaves);
      // Arithmetic INSIDE a guard condition (`std::abs(a - b) < 1e-9`)
      // produces no value any sink consumes — its whole result is the
      // branch test, which the narrowing machinery reads on its own
      // terms. Reporting an operand window for it names a construct at a
      // position nothing judges, so the condition is walked with
      // collection suspended: guard leaves are still recorded above, and
      // the THEN-branch below still collects normally.
      ++InsideGuardCondition;
      bool Continue = TraverseStmt(const_cast<clang::Expr *>(Cond));
      --InsideGuardCondition;
      if (!Continue)
        return false;
    }

    if (If->getCond() && If->getThen()) {
      ActiveConditions.push_back(If->getCond());
      bool Continue = TraverseStmt(If->getThen());
      ActiveConditions.pop_back();
      if (!Continue)
        return false;
    }
    if (If->getElse())
      return TraverseStmt(If->getElse());
    return true;
  }

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    // The arithmetic shape: `a + b`, `a - b`, or `a * b` over two
    // float/double operands, where each operand is EITHER a bare
    // ParmVarDecl (floatParam — read via guardedFloatParamWindow at
    // report time, using this site's own ActiveConditions) OR a float
    // literal / local float VarDecl (the shapes floatOperandWindow can
    // derive a finite window from directly). Both operand kinds are
    // collected into the one Arithmetic list here; which undetermined
    // message (or determined window) a site gets is decided by the
    // premise-and-operand-window read at report time, not by separate
    // visitor branches per operand shape.
    if ((BO->isAdditiveOp() || BO->getOpcode() == clang::BO_Mul) &&
        isBinaryFloatType(BO->getLHS()->getType()) &&
        isBinaryFloatType(BO->getRHS()->getType())) {
      if (InsideGuardCondition == 0)
        Arithmetic.push_back({BO, ActiveConditions});
      return true;
    }

    // The division-by-possible-zero shape: `x / 0.0` (or `0.0f`) —
    // arith.5's float note, unconditional on the band premise (the
    // missing division member is the blocker either way).
    if (BO->getOpcode() == clang::BO_Div && floatParam(BO->getLHS()) &&
        isFloatZeroLiteral(BO->getRHS())) {
      ZeroDivisions.push_back(BO);
      return true;
    }

    // The NaN-admitting comparison shape: any ordering/equality
    // operator with a float/double operand on either side —
    // unconditional on the band premise (the missing NaN-aware
    // narrowing member is the blocker either way) — EXCEPT when this
    // exact expression is a guard leaf (see class doc comment): that
    // position belongs to the narrowing machinery, not this unit.
    if (isOrderingOpcode(BO->getOpcode()) &&
        (floatParam(BO->getLHS()) || floatParam(BO->getRHS())) &&
        !isGuardLeaf(BO)) {
      Comparisons.push_back(BO);
      return true;
    }

    return true;
  }

  std::vector<ArithmeticSite> Arithmetic;
  std::vector<const clang::BinaryOperator *> ZeroDivisions;
  std::vector<const clang::BinaryOperator *> Comparisons;

private:
  bool isGuardLeaf(const clang::Expr *E) const {
    return std::any_of(GuardLeaves.begin(), GuardLeaves.end(),
                        [E](const clang::Expr *Leaf) { return Leaf == E; });
  }

  clang::ASTContext &Context;
  std::vector<const clang::Expr *> GuardLeaves;
  std::vector<const clang::Expr *> ActiveConditions;
  /// Nesting depth inside an `if` condition — nonzero while the walk is
  /// under a guard test, where an arithmetic site has no consumer.
  int InsideGuardCondition = 0;
};

} // namespace

namespace {
thread_local RefinedFloatWindowSink *ActiveFloatSink = nullptr;
} // namespace

void setActiveRefinedFloatWindowSink(RefinedFloatWindowSink *Sink) {
  ActiveFloatSink = Sink;
}

void recordRefinedFloatWindow(clang::SourceRange Range,
                               const FloatWindow &Window,
                               const std::string &Sort) {
  if (ActiveFloatSink)
    ActiveFloatSink->Add(Range, Window, Sort);
}

void checkFloatPremises(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  clang::ASTContext &Context = Function->getASTContext();
  const clang::LangOptions &LangOpts = Context.getLangOpts();
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());

  FloatSiteCollector Collector(Context);
  Collector.TraverseStmt(Function->getBody());

  // This unit reads the band premise's two decidable halves (fp.1 —
  // the target's double format IS IEEE binary64, via TargetInfo; fp.3
  // — no fast-math flag refuses it, via LangOptions/FPOptions), then,
  // when the premise reads confirmed and unrefused, tries the binary64
  // arithmetic member (derivedAdditionWindow / derivedSubtractionWindow
  // / derivedMultiplicationWindow) against both operands' own windows
  // (floatOperandWindow, which now also tries guardedFloatParamWindow
  // for a bare ParmVarDecl operand, against this site's own
  // EnclosingConditions). That member derives a real result window
  // ONLY when both operands read a finite, NaN-excluding FloatWindow —
  // a float literal; a local double/float VarDecl
  // localFloatVarWindowAtUse bounds; or a bare ParmVarDecl dominated by
  // a two-sided enclosing guard. An UNGUARDED bare ParmVarDecl operand
  // (the add_two_doubles/add_under_fast_math shape), or one guarded
  // only one-sided, is NOT such an operand: its window is the full,
  // NaN/infinity-admitting binary64 domain (a-plain-types.cpp's
  // echo_f64 seed) or an unclosed half-infinite one, and this
  // outward-rounding interval arithmetic is sound over neither — so a
  // recognized arithmetic site with any such operand still reports
  // undetermined, but the sentence now names the TRUE blocker: a
  // confirmed, unrefused premise names
  // "float-parameter-bound-not-derived" (is_iec559 IS read; what is
  // missing is a finite window for this operand, not the premise
  // itself), while a refused premise still names fast-math-band-refused
  // instead. echo_f64_under_premise (a bare `return x`, no arithmetic)
  // is unaffected either way — it is never a BinaryOperator this
  // visitor collects.
  //
  // The fast-math read is per-SITE via getFPFeaturesInEffect, which
  // resolves any `#pragma clang fp fast` / `#pragma float_control`
  // override stored on that specific expression, falling back to the
  // TU-wide LangOptions when no such pragma scopes it.
  //
  // LIMITATION, stated plainly: h-floats.cpp does not wrap
  // add_under_fast_math's `a + b` in any such pragma (checked: neither
  // `#pragma clang fp fast` nor `#pragma float_control` appears
  // anywhere in the file) — the fixture's own prose states it is
  // "compiled under -ffast-math" as a DISTINCT COMPILATION of the same
  // source text, not a pragma-scoped region within one compilation.
  // clang-tidy runs one invocation per TU under one flag set, so in a
  // single pass over this file siteLevelFastMathActive necessarily
  // reads the same value at add_two_doubles' addition and at
  // add_under_fast_math's addition — the source text gives this walk
  // no per-site signal that would tell the two apart today. add_two_doubles
  // (h-floats.cpp, unguarded operands) reports
  // float-parameter-bound-not-derived when no fast-math flag is set
  // (today's default fixture build); add_under_fast_math (h2-fastmath.cpp,
  // its own declared -ffast-math flag) reports fast-math-band-refused
  // instead, since the band itself is refused before any operand window
  // is asked for. The two rows are already distinct FILES with distinct
  // declared flags (h2-fastmath.cpp's own refined-cpp-flags line), so
  // this is a per-file compile-flag difference, not a same-invocation
  // ambiguity the way it would be if both additions lived in one TU.
  for (const FloatSiteCollector::ArithmeticSite &ArithSite :
       Collector.Arithmetic) {
    const clang::BinaryOperator *Site = ArithSite.Site;
    clang::SourceLocation Loc = Site->getBeginLoc();

    // The DISPATCH seam for this reader's own answer about Site,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // arithmetic site rather than per function, since without a span
    // open declineSpan writes onto no span at all — the Reports below
    // then reported an undetermined whose trace carried no declined
    // span, a reported undetermined always naming a blocking construct
    // that this span is where it gets written down.
    SpanScope Span("float-premise", Site);

    bool Refused = siteLevelFastMathActive(Site, LangOpts) ||
                   tuLevelFastMathActive(LangOpts);

    if (Refused) {
      // Read AND refused: a fast-math signal is actually active
      // (this expression's own FPOptions override, or the TU-wide
      // flags) — PLAN.md's "refuses the band rather than serving a
      // wrong answer" case. Declined unconditionally: no operand-window
      // read is even attempted once the band itself is refused.
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "fast-math-band-refused", Site, Site,
                     "a fast-math LangOptions/FPOptions field is active, "
                     "refusing the IEEE-754 premise fp.1/fp.3 requires")));
      continue;
    }

    if (!targetIsIEEEBinary64(Context)) {
      Report(Loc, "undetermined: ieee-premise-not-yet-read (is_iec559 "
                  "does not hold for this target's double format)");
      continue;
    }

    // Premise confirmed and unrefused. Try the arithmetic member: both
    // operands need a finite FloatWindow (Body may be null for a
    // non-CompoundStmt function body, e.g. a single-statement lambda
    // body — floatOperandWindow is skipped entirely then, since it
    // needs Body to read a local VarDecl's window; a bare ParmVarDecl
    // operand tries guardedFloatParamWindow against this site's own
    // EnclosingConditions).
    std::optional<FloatWindow> LHSWindow =
        Body ? floatOperandWindow(Context, *Body, Site->getLHS(),
                                   ArithSite.EnclosingConditions)
             : std::nullopt;
    std::optional<FloatWindow> RHSWindow =
        Body ? floatOperandWindow(Context, *Body, Site->getRHS(),
                                   ArithSite.EnclosingConditions)
             : std::nullopt;

    if (LHSWindow && RHSWindow) {
      FloatWindow Derived;
      switch (Site->getOpcode()) {
      case clang::BO_Add:
        Derived = derivedAdditionWindow(*LHSWindow, *RHSWindow);
        break;
      case clang::BO_Sub:
        Derived = derivedSubtractionWindow(*LHSWindow, *RHSWindow);
        break;
      case clang::BO_Mul:
        Derived = derivedMultiplicationWindow(*LHSWindow, *RHSWindow);
        break;
      default:
        // isAdditiveOp() covers exactly Add/Sub, and the collector's
        // own guard covers Mul beyond that — no other opcode reaches
        // here, but the switch stays exhaustive over the three rather
        // than trusting that invariant silently.
        Report(Loc,
               "undetermined: " +
                   projectedSentence(declineSpan(
                       Context, "float-parameter-bound-not-derived", Site,
                       Site,
                       "is_iec559 confirmed for this target, but no "
                       "binary64 member derives this operator's result "
                       "window")));
        continue;
      }
      Span.answered("[" + std::to_string(Derived.Lo) + ", " +
                    std::to_string(Derived.Hi) + "]");
      recordRefinedFloatWindow(Site->getSourceRange(), Derived,
                                Site->getType().getAsString());
      continue;
    }

    // The premise itself is confirmed and unrefused, and the binary64
    // arithmetic member for this operator DOES exist — the true
    // blocker is that at least one operand's window is not a finite,
    // NaN-excluding FloatWindow the member can enclose: an unguarded
    // bare ParmVarDecl operand, or one an enclosing guard narrows only
    // one-sided (`if (a >= 0.0)` alone leaves the upper bound at
    // +infinity — see guardedFloatParamWindow's own doc comment). The
    // premise is NOT the blocker here (is_iec559 confirmed, no
    // fast-math refusal), so the sentence names the operand-window gap
    // directly rather than reusing the premise-read name.
    Report(Loc,
           "undetermined: " +
               projectedSentence(declineSpan(
                   Context, "float-parameter-bound-not-derived", Site, Site,
                   "is_iec559 read; the operand is a bare double "
                   "parameter with no derived finite window")));
  }

  for (const clang::BinaryOperator *Division : Collector.ZeroDivisions) {
    Report(Division->getBeginLoc(),
           "undetermined: float-infinity-result-not-derived (the widened "
           "+-infinity/NaN result window has no binary64 division member "
           "yet)");
  }

  for (const clang::BinaryOperator *Comparison : Collector.Comparisons) {
    Report(Comparison->getBeginLoc(),
           "undetermined: nan-comparison-unordered-not-modeled (no "
           "NaN-aware narrowing member states what either branch admits)");
  }
}

} // namespace clang::tidy::refined
