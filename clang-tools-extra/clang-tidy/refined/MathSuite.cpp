#include "MathSuite.h"
#include "DeclNames.h"
#include "DerivationTrace.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

// ── the exact dyadic wire encoding, mirrored from Go's own decomposition ──

/// x, as {"num":N,"exp":0} for the special-cased -0/+-inf spellings
/// the kernel's wire vocabulary uses, or the exact dyadic pair every
/// other finite double is (num odd, or {0,0}) — read straight off the
/// IEEE 754 bits, mirroring primitives/dyadic_rationals.go's
/// DyadicOfNumber and kernelbridge/wire_format.go's WireNumberOf
/// exactly (same bit layout, same canonicalization loop, same special
/// cases) so a C++-built wire is byte-compatible with what the kernel
/// already accepts from the Go and Lean sides. NaN never reaches here:
/// every caller reads a FloatWindow first, whose own invariant
/// (FloatPremise.h) is both endpoints finite.
std::string wireNumber(double x) {
  if (std::isinf(x))
    return x > 0 ? R"("+inf")" : R"("-inf")";
  if (x == 0.0) {
    // IEEE 754 negative zero: std::signbit is what tells it apart from
    // +0 (x == 0.0 is true for both) — the kernel holds a separate
    // ExtendedReal constructor for it, the same split WireNumberOf's
    // own comment states.
    if (std::signbit(x))
      return R"("-0")";
    return R"({"num":0,"exp":0})";
  }
  bool Negative = std::signbit(x);
  double Magnitude = std::fabs(x);
  int RawExp = 0;
  double Mantissa = std::frexp(Magnitude, &RawExp);
  // frexp returns Mantissa in [0.5, 1) with Magnitude == Mantissa *
  // 2^RawExp; scaling Mantissa by 2^53 turns it into a 53-bit integer
  // (the implicit bit plus the 52 stored fraction bits) with an
  // exponent 53 lower — the same {num, exp} pair DyadicOfNumber reads
  // directly off the IEEE bit layout, reached here through the
  // portable frexp/ldexp pair instead of a manual bit-cast.
  double ScaledMantissa = std::ldexp(Mantissa, 53);
  int64_t Num = static_cast<int64_t>(ScaledMantissa);
  int64_t Exp = RawExp - 53;
  while (Num != 0 && Num % 2 == 0) {
    Num /= 2;
    Exp += 1;
  }
  if (Negative)
    Num = -Num;
  return "{\"num\":" + std::to_string(Num) + ",\"exp\":" + std::to_string(Exp) +
         "}";
}

/// The plain-window wire a FloatWindow states: an atLeast/atMost
/// conjunction over the exact endpoints, the same shape windowWire
/// (WindowNarrowing.h) states for an integer window, restated for a
/// double pair via wireNumber above. A point window (Lo == Hi) still
/// wires as the two-form conjunction — the kernel's own atLeast+atMost
/// meet already reads that as the singleton it is, so no separate
/// oneOf form is needed the way an integer's exact-equality guard
/// takes.
std::string floatWindowWire(const FloatWindow &Window) {
  return R"({"forms":[{"form":"atLeast","a":)" + wireNumber(Window.Lo) +
         R"(},{"form":"atMost","a":)" + wireNumber(Window.Hi) + "}]}";
}

/// The unary kernel_transfer wire: {"op":"<op>","A":<window>} — the
/// exact shape TransferWire (transfer_questions.go) writes for every
/// unary op, restated here since this check module has no Go-side
/// encoder to call into (the same "no Lean-side encoder to call into"
/// posture WindowNarrowing.h's own windowWire doc comment states).
std::string unaryTransferWire(llvm::StringRef Op, const FloatWindow &A) {
  return "{\"op\":\"" + Op.str() + "\",\"A\":" + floatWindowWire(A) + "}";
}

/// The binary kernel_transfer wire (hypot only, in this unit):
/// {"op":"<op>","A":<windowA>,"B":<windowB>}.
std::string binaryTransferWire(llvm::StringRef Op, const FloatWindow &A,
                                const FloatWindow &B) {
  return "{\"op\":\"" + Op.str() + "\",\"A\":" + floatWindowWire(A) +
         ",\"B\":" + floatWindowWire(B) + "}";
}

/// Reads ONE wire number at Pos — a dyadic pair {"num":N,"exp":0} (the
/// only exponent this unit's own operands and the kernel's exact
/// corners ever carry back for a finite value; a non-zero exponent
/// would need the full n*2^e reconstruction WireNumberOf's own encoder
/// performs, which this small parser does not attempt), or one of the
/// three bare-string specials WireNumber.MarshalJSON writes ("+inf",
/// "-inf", "-0") — mirroring kernelbridge/wire_format.go's own
/// MarshalJSON exactly so this reads back what that file's encoder (or
/// the kernel's own answer, built the same way) actually writes.
/// Returns the ending position past the parsed token via EndOut.
std::optional<double> readWireNumber(const std::string &Raw, size_t Pos,
                                     size_t &EndOut) {
  if (Pos >= Raw.size())
    return std::nullopt;
  if (Raw[Pos] == '"') {
    // one of "+inf" / "-inf" / "-0"
    size_t Close = Raw.find('"', Pos + 1);
    if (Close == std::string::npos)
      return std::nullopt;
    std::string Word = Raw.substr(Pos + 1, Close - Pos - 1);
    EndOut = Close + 1;
    if (Word == "+inf")
      return std::numeric_limits<double>::infinity();
    if (Word == "-inf")
      return -std::numeric_limits<double>::infinity();
    if (Word == "-0")
      return -0.0;
    return std::nullopt;
  }
  const std::string NumPrefix = R"({"num":)";
  if (Raw.compare(Pos, NumPrefix.size(), NumPrefix) != 0)
    return std::nullopt;
  size_t NumStart = Pos + NumPrefix.size();
  size_t NumEnd = Raw.find(',', NumStart);
  if (NumEnd == std::string::npos)
    return std::nullopt;
  const std::string ExpMarker = R"("exp":)";
  size_t ExpAt = Raw.find(ExpMarker, NumEnd);
  if (ExpAt == std::string::npos)
    return std::nullopt;
  size_t ExpStart = ExpAt + ExpMarker.size();
  size_t ExpEnd = Raw.find('}', ExpStart);
  if (ExpEnd == std::string::npos)
    return std::nullopt;
  // getAsInteger returns true ON FAILURE and never throws — this
  // codebase builds with exceptions disabled (LLVM's own convention),
  // so every numeric parse in this unit goes through it rather than
  // std::stoll/std::stod.
  int64_t Num = 0, Exp = 0;
  if (llvm::StringRef(Raw).substr(NumStart, NumEnd - NumStart)
          .getAsInteger(10, Num))
    return std::nullopt;
  if (llvm::StringRef(Raw).substr(ExpStart, ExpEnd - ExpStart)
          .getAsInteger(10, Exp))
    return std::nullopt;
  EndOut = ExpEnd + 1;
  return static_cast<double>(Num) * std::pow(2.0, static_cast<double>(Exp));
}

/// Reads a kernel_transfer answer back into a FloatWindow, over the
/// two kinds a numeric operand's bracket can come back as
/// (DecodeTransferAnswer's own switch, transfer_questions.go):
///
///  - {"kind":"values","values":[...]}: one or two exact corners (a
///    singleton reads as a point window; two values as the hull) —
///    the shape a fully-pinned corner or a two-endpoint enclosure
///    takes.
///  - {"kind":"set","set":{"forms":[...]}}: a general bounded set, the
///    shape a certified bracket over a genuine (non-singleton)
///    operand window takes. Reads the SAME two set shapes LoopWalk.cpp's
///    walkAnswerWindow reads (an atLeast+atMost conjunction, or a
///    single-element oneOf) — a set answering any other form
///    ("multipleOf", "union", "difference", a multi-element "oneOf",
///    ...) is NOT read here and declines honestly rather than
///    mis-decoding it.
///
/// Declines (std::nullopt) on "nan"/"unknown", or on any shape this
/// small parser does not recognize — this unit does not attempt a
/// general JSON parse, only the field shapes kernel_transfer's numeric
/// answers actually take.
std::optional<FloatWindow> transferAnswerWindow(const std::string &Raw) {
  if (Raw.find(R"("kind":"values")") != std::string::npos) {
    size_t ValuesAt = Raw.find("\"values\":[");
    if (ValuesAt == std::string::npos)
      return std::nullopt;
    size_t Pos = ValuesAt + std::string("\"values\":[").size();
    std::vector<double> Values;
    while (Pos < Raw.size() && Raw[Pos] != ']') {
      size_t End = Pos;
      std::optional<double> V = readWireNumber(Raw, Pos, End);
      if (!V)
        return std::nullopt;
      Values.push_back(*V);
      Pos = End;
      if (Pos < Raw.size() && Raw[Pos] == ',')
        Pos += 1;
    }
    if (Values.empty())
      return std::nullopt;
    if (Values.size() == 1)
      return FloatWindow{Values[0], Values[0]};
    return FloatWindow{
        *std::min_element(Values.begin(), Values.end()),
        *std::max_element(Values.begin(), Values.end())};
  }

  if (Raw.find(R"("kind":"set")") != std::string::npos) {
    const std::string AtLeastPrefix = R"("form":"atLeast","a":)";
    const std::string AtMostPrefix = R"("form":"atMost","a":)";
    size_t AtLeastAt = Raw.find(AtLeastPrefix);
    size_t AtMostAt = Raw.find(AtMostPrefix);
    if (AtLeastAt != std::string::npos && AtMostAt != std::string::npos) {
      size_t LoEnd = 0, HiEnd = 0;
      std::optional<double> Lo =
          readWireNumber(Raw, AtLeastAt + AtLeastPrefix.size(), LoEnd);
      std::optional<double> Hi =
          readWireNumber(Raw, AtMostAt + AtMostPrefix.size(), HiEnd);
      if (Lo && Hi)
        return FloatWindow{*Lo, *Hi};
      return std::nullopt;
    }
    const std::string OneOfPrefix = R"("form":"oneOf","w":[)";
    size_t OneOfAt = Raw.find(OneOfPrefix);
    if (OneOfAt != std::string::npos) {
      size_t End = 0;
      std::optional<double> V =
          readWireNumber(Raw, OneOfAt + OneOfPrefix.size(), End);
      if (V)
        return FloatWindow{*V, *V};
    }
    return std::nullopt;
  }

  return std::nullopt;
}

// ── recognizing a <cmath> free-function call ──

/// The FunctionDecl a CallExpr names, restricted to a free function
/// (not a method). NO namespace gate: an earlier isInStdNamespace()
/// check here made this unit miss every call in the sweep, because
/// libc++ resolves std::sqrt et al. through an inline namespace
/// (std::__1 on the toolchain this fork builds against) — a
/// FunctionDecl whose own immediate DeclContext names __1, not std, so
/// isInStdNamespace()'s "is the enclosing namespace literally std"
/// read (or an equivalent inline-namespace walk this fork's clang
/// version does not perform the way expected) refused every call.
/// Powers.cpp's own namesPowFunction is the landed, PROVEN fix for the
/// identical <cmath> recognition problem: match the callee's simpleName
/// alone, "matching however the call resolved (a std::pow qualified
/// call or a using-declared bare pow both name the same FunctionDecl
/// this way)" — restated here for the whole suite rather than one
/// function. isRecognizedMathName's own table is the actual gate
/// against false positives (an unrelated same-named free function),
/// the same trust isRecognizedMathName already carried before this fix.
/// Because the recognition above is by NAME alone, four of the names in
/// the table are also <chrono>'s own free functions: std::chrono::floor,
/// ceil, round and abs are the duration/time_point casts
/// ([time.duration.cast], [time.point.cast]), not the <cmath> roundings.
/// `std::chrono::floor<std::chrono::days>(t)` therefore entered this
/// suite as a "floor" call whose operand is a time_point — a value with
/// no float window at all — and the suite reported
/// math-operand-window-not-derived on a construct outside its domain,
/// at a position ChronoDurationWindow.cpp's own remainder reading
/// already answers.
///
/// The domain is stated by the RESULT: every derivation in this unit
/// produces a FloatWindow over an arithmetic value, and the integer
/// abs/min/max overloads are handed to the integer judgment by
/// checkMathSuite's own first gate. A callee returning a class type —
/// a duration, a time_point, or any other non-arithmetic result — is
/// not a value this unit can window, so it is not this unit's call.
bool returnsArithmeticValue(const clang::FunctionDecl *Callee) {
  clang::QualType Result = Callee->getReturnType();
  if (Result.isNull())
    return false;
  return Result.getNonReferenceType()
      .getCanonicalType()
      ->isArithmeticType();
}

const clang::FunctionDecl *stdFreeFunctionCallee(const clang::CallExpr *Call) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || clang::isa<clang::CXXMethodDecl>(Callee))
    return nullptr;
  if (!returnsArithmeticValue(Callee))
    return nullptr;
  return Callee;
}

/// One recognized <cmath> call: which named function, its own call
/// node (for the diagnostic location and recordRefinedFloatWindow's
/// range), its arguments, and the conditions enclosing it (so a
/// bare-parameter argument can still read a guarded window the same
/// way FloatPremise.cpp's arithmetic sites do).
struct MathCallSite {
  const clang::CallExpr *Call;
  std::string Name;
  std::vector<const clang::Expr *> Args;
  std::vector<const clang::Expr *> EnclosingConditions;
};

/// The <cmath> names this unit reads at all — math.1's approximated
/// family (kernel-asked), math.1's sqrt (exact), and math.3's
/// local-arithmetic family. hypot is handled separately (2-argument
/// arity) but still collected through this same table so one visitor
/// serves every shape.
bool isRecognizedMathName(llvm::StringRef Name) {
  static const llvm::StringRef Names[] = {
      "sqrt",  "cbrt", "exp",  "log",  "log2",  "log10",   "sin",
      "cos",   "tan",  "asin", "acos", "atan",  "atan2",   "sinh",
      "cosh",  "tanh", "hypot", "min", "max",   "abs",     "fabs",
      "fmin",  "fmax", "floor", "ceil", "round", "trunc",  "copysign",
  };
  for (llvm::StringRef N : Names)
    if (Name == N)
      return true;
  return false;
}

/// The two-argument names in the table above — everything else this
/// unit recognizes is unary. atan2 and hypot ask the kernel's own
/// binary transfer table; fmin/fmax/min/max fold locally.
bool isBinaryMathName(llvm::StringRef Name) {
  return Name == "hypot" || Name == "atan2" || Name == "min" ||
         Name == "max" || Name == "fmin" || Name == "fmax" ||
         Name == "copysign";
}

/// Collects every recognized <cmath> call inside a function body,
/// tracking enclosing THEN-branch conditions the same way
/// FloatPremise.cpp's FloatSiteCollector does — a call argument that
/// is a bare ParmVarDecl reads its window through the same
/// guardedFloatParamWindow machinery an arithmetic operand does.
class MathCallCollector
    : public clang::RecursiveASTVisitor<MathCallCollector> {
public:
  bool TraverseIfStmt(clang::IfStmt *If) {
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

  bool VisitCallExpr(clang::CallExpr *Call) {
    const clang::FunctionDecl *Callee = stdFreeFunctionCallee(Call);
    if (!Callee)
      return true;
    llvm::StringRef Name = simpleName(Callee);
    if (!isRecognizedMathName(Name))
      return true;
    std::vector<const clang::Expr *> Args;
    for (const clang::Expr *Arg : Call->arguments())
      Args.push_back(Arg);
    Sites.push_back({Call, Name.str(), std::move(Args), ActiveConditions});
    return true;
  }

  std::vector<MathCallSite> Sites;

private:
  std::vector<const clang::Expr *> ActiveConditions;
};

// ── the local, no-kernel-ask arithmetic family (math.3) ──

/// True for the four rounding names, whose exact endpoint function is
/// monotone (each's own \returns clause in the vendored numerics.tex
/// c.math.fpclass-adjacent synopsis defers to the C standard's
/// definitional rounding, which every one of floor/ceil/round/trunc is
/// monotone by definition — a larger input never rounds to a smaller
/// output under any of the four).
bool isRoundingName(llvm::StringRef Name) {
  return Name == "floor" || Name == "ceil" || Name == "round" ||
         Name == "trunc";
}

double applyRounding(llvm::StringRef Name, double X) {
  if (Name == "floor")
    return std::floor(X);
  if (Name == "ceil")
    return std::ceil(X);
  if (Name == "round")
    return std::round(X);
  return std::trunc(X);
}

/// min/max/abs/rounding's own window derivation: exact endpoint
/// arithmetic, asked of NO kernel seam. This is a DELIBERATE departure
/// from math_transfer.go's own posture — that file's min/max ask the
/// kernel FIRST (TransferOpMin/TransferOpMax) and fall back to a local
/// fold only when the operand cannot even be posed, a "kernel-first"
/// preference that exists there for cross-question caching and
/// cross-adapter consistency the TS engine's memoized question cache
/// provides. This unit has no such cache and no such consistency
/// obligation to another adapter's own local fold, and the four
/// operations here (pointwise min/max, the zero-straddle abs fold, and
/// the four monotone roundings) are each exactly computable from two
/// finite endpoints with no approximation and no question the kernel
/// could answer more precisely — so this unit computes them directly,
/// the same "no kernel ask needed" posture FloatPremise.cpp's own
/// arithmetic already takes once its operands are known finite.
/// min/max take the pointwise min/max of the two windows' own
/// endpoints (both are monotone in each argument independently); abs
/// folds a window straddling zero to [0, max(|Lo|,|Hi|)] and a window
/// entirely on one side simply flips or passes through; the four
/// roundings apply their own monotone function to both endpoints.
FloatWindow localArithmeticWindow(llvm::StringRef Name, const FloatWindow &A,
                                   const FloatWindow *B) {
  if ((Name == "min" || Name == "fmin") && B)
    return FloatWindow{std::min(A.Lo, B->Lo), std::min(A.Hi, B->Hi)};
  if ((Name == "max" || Name == "fmax") && B)
    return FloatWindow{std::max(A.Lo, B->Lo), std::max(A.Hi, B->Hi)};
  if (Name == "abs" || Name == "fabs") {
    if (A.Lo >= 0.0)
      return A;
    if (A.Hi <= 0.0)
      return FloatWindow{-A.Hi, -A.Lo};
    return FloatWindow{0.0, std::max(-A.Lo, A.Hi)};
  }
  // rounding: floor/ceil/round/trunc are each monotone, so the image
  // of [Lo, Hi] is [f(Lo), f(Hi)]
  return FloatWindow{applyRounding(Name, A.Lo), applyRounding(Name, A.Hi)};
}

/// The kernel_transfer op name for an approximated <cmath> function —
/// TransferOpExp/.../TransferOpCbrt's own string constants
/// (transfer_questions.go), reused verbatim since the certified
/// bracket theory behind them is the binary64 sort's own, not tied to
/// any one source language.
std::optional<std::string> approximatedTransferOp(llvm::StringRef Name) {
  if (Name == "cbrt")
    return "js.cbrt";
  if (Name == "exp")
    return "js.exp";
  if (Name == "log")
    return "js.log";
  if (Name == "log2")
    return "js.log2";
  if (Name == "log10")
    return "js.log10";
  if (Name == "sin")
    return "js.sin";
  if (Name == "cos")
    return "js.cos";
  if (Name == "tan")
    return "js.tan";
  if (Name == "asin")
    return "js.asin";
  if (Name == "acos")
    return "js.acos";
  if (Name == "atan")
    return "js.atan";
  if (Name == "sinh")
    return "js.sinh";
  if (Name == "cosh")
    return "js.cosh";
  if (Name == "tanh")
    return "js.tanh";
  return std::nullopt;
}

/// The kernel_transfer op name for an approximated TWO-argument
/// <cmath> function — transferOfOp2's own rows
/// (boundary/javascript.lean:185, :188).
std::optional<std::string> approximatedBinaryTransferOp(llvm::StringRef Name) {
  if (Name == "hypot")
    return "js.hypot";
  if (Name == "atan2")
    return "js.atan2";
  return std::nullopt;
}

/// The local, exactly-folded two-argument names: min/max and their
/// <cmath> fmin/fmax spellings. copysign is exact too but reads a SIGN
/// BIT rather than a window, so it takes its own arm.
bool isLocalMinMaxName(llvm::StringRef Name) {
  return Name == "min" || Name == "max" || Name == "fmin" || Name == "fmax";
}

/// The local, exactly-folded one-argument names: abs and its <cmath>
/// fabs spelling.
bool isLocalAbsName(llvm::StringRef Name) {
  return Name == "abs" || Name == "fabs";
}

/// True for the three functions whose pole/domain edge sits at 0 (log,
/// log2, log10) — math.2's domain-violation family for this unit.
/// log1p (edge at -1) is not one of the recognized names above, so it
/// is not reached here; it is left to a future row rather than
/// approximated.
bool isLogFamily(llvm::StringRef Name) {
  return Name == "log" || Name == "log2" || Name == "log10";
}

} // namespace

std::optional<FloatWindow>
noSeamMathCallWindow(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                      const clang::CallExpr *Call,
                      const std::vector<const clang::Expr *>
                          &EnclosingConditions) {
  const clang::FunctionDecl *Callee = stdFreeFunctionCallee(Call);
  if (!Callee)
    return std::nullopt;
  llvm::StringRef Name = simpleName(Callee);
  if (!isRecognizedMathName(Name))
    return std::nullopt;

  std::vector<const clang::Expr *> Args;
  for (const clang::Expr *Arg : Call->arguments())
    Args.push_back(Arg);

  // math.3: min/max/abs/rounding — local, exact, no kernel ask, the
  // same family checkMathSuite's own loop answers without a Seam.
  if (isLocalMinMaxName(Name) || isLocalAbsName(Name) ||
      isRoundingName(Name)) {
    if (isLocalMinMaxName(Name)) {
      if (Args.size() != 2)
        return std::nullopt;
      std::optional<FloatWindow> A =
          floatOperandWindow(Context, Body, Args[0], EnclosingConditions);
      std::optional<FloatWindow> B =
          floatOperandWindow(Context, Body, Args[1], EnclosingConditions);
      if (!A || !B)
        return std::nullopt;
      return localArithmeticWindow(Name, *A, &*B);
    }
    if (Args.size() != 1)
      return std::nullopt;
    std::optional<FloatWindow> A =
        floatOperandWindow(Context, Body, Args[0], EnclosingConditions);
    if (!A)
      return std::nullopt;
    return localArithmeticWindow(Name, *A, nullptr);
  }

  // math.1: sqrt is exactly pinned once is_iec559 is confirmed and the
  // operand's window is provably nonnegative — the same exact-corner
  // read checkMathSuite's own sqrt branch performs, restated here
  // without a diagnostic path (a negative or zero-straddling operand,
  // or an unconfirmed premise, declines rather than reporting, since
  // this read path serves a WINDOW to a caller composing it into a
  // larger derivation, not a diagnostic site of its own).
  if (Name == "sqrt") {
    if (Args.size() != 1 || !targetIsIEEEBinary64Public(Context))
      return std::nullopt;
    std::optional<FloatWindow> A =
        floatOperandWindow(Context, Body, Args[0], EnclosingConditions);
    if (!A || A->Lo < 0.0)
      return std::nullopt;
    return FloatWindow{std::sqrt(A->Lo), std::sqrt(A->Hi)};
  }

  // Every other recognized name (cbrt/exp/log/log2/log10/sin/cos/
  // tan/hypot) needs a KernelSeam this no-seam read path does not
  // carry — decline honestly rather than serve a wrong answer.
  return std::nullopt;
}

namespace {

/// Arg's own compile-time constant VALUE, finite OR not — [expr.const]'s
/// EvaluateAsFloat read directly, unlike floatLiteralValue
/// (FloatPremise.cpp) which deliberately excludes a non-finite result
/// (that reader's own claim is a FINITE FloatWindow endpoint, so an
/// infinite/NaN literal is correctly outside its scope). This reader's
/// own consumer (sqrt/sin/cos's own domain-split arms below) needs
/// exactly the finiteness fact floatLiteralValue throws away —
/// `std::sin(INFINITY)`'s own argument IS a compile-time constant, just
/// not a finite one, and INFINITY's own macro expansion is not always a
/// bare FloatingLiteral node (implementation-defined; may be a builtin
/// call or a folded constant expression), so EvaluateAsFloat is asked
/// directly rather than re-deriving another AST-shape peel.
std::optional<llvm::APFloat> constantFloatValue(clang::ASTContext &Context,
                                                 const clang::Expr *Arg) {
  if (Arg->isValueDependent())
    return std::nullopt;
  llvm::APFloat Result(0.0);
  if (!Arg->EvaluateAsFloat(Result, Context))
    return std::nullopt;
  return Result;
}

/// Arg's own compile-time-constant value as a plain double, when it
/// has one — constantFloatValue narrowed to the finite-or-not double
/// every pinned corner below compares against.
std::optional<double> constantDouble(clang::ASTContext &Context,
                                     const clang::Expr *Arg) {
  std::optional<llvm::APFloat> Value = constantFloatValue(Context, Arg);
  if (!Value)
    return std::nullopt;
  llvm::APFloat Wide(*Value);
  bool LostInfo = false;
  if (Wide.convert(llvm::APFloat::IEEEdouble(),
                   llvm::APFloat::rmNearestTiesToEven,
                   &LostInfo) == llvm::APFloat::opInvalidOp)
    return std::nullopt;
  return Wide.convertToDouble();
}

/// True when E provably names a NaN — the three shapes a fixture or
/// ordinary source spells one as. A compile-time-constant NaN reads
/// straight off the constant evaluator; `std::nan("")`/`nanf`/`nanl`
/// is [c.math]'s own NaN-producing call, whose result is a quiet NaN
/// by that clause regardless of the tag string it is handed; and a
/// local initialized by either of those carries it forward (the
/// A2.xfer.minmax spelling, `double nan = std::nan(""); ...
/// std::fmax(0.5, nan)`). Anything else answers false — this is a
/// PROOF that a value is NaN, never a guess that it might be.
bool namesNaN(clang::ASTContext &Context, const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (!E->isValueDependent()) {
    llvm::APFloat Constant(0.0);
    if (E->EvaluateAsFloat(Constant, Context) && Constant.isNaN())
      return true;
  }
  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(E)) {
    if (const clang::FunctionDecl *Callee = stdFreeFunctionCallee(Call)) {
      llvm::StringRef Name = simpleName(Callee);
      if (Name == "nan" || Name == "nanf" || Name == "nanl")
        return true;
    }
  }
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(E)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Var->isLocalVarDecl() && !clang::isa<clang::ParmVarDecl>(Var) &&
          Var->hasInit())
        return namesNaN(Context, Var->getInit());
    }
  }
  return false;
}

/// The value [c.math] pins EXACTLY for Name at the constant argument
/// X, when it pins one — the corners where the standard states a
/// result outright rather than deferring to an approximation:
/// cos(±0) == 1, tan(±0) == ±0, asin(±0) == ±0, acos(1) == +0,
/// sin(±0) == ±0, sinh(±0) == ±0, tanh(±0) == ±0, cosh(±0) == 1,
/// exp(±0) == 1, log(1) == +0, log2(1) == +0, log10(1) == +0,
/// cbrt(±0) == ±0, atan(±0) == ±0. Each is a value no bracket needs
/// to enclose, so it is answered here instead of asked. std::nullopt
/// when Name/X is not one of these corners.
std::optional<double> pinnedExactCorner(llvm::StringRef Name, double X) {
  if (X == 0.0) {
    if (Name == "cos" || Name == "cosh" || Name == "exp")
      return 1.0;
    if (Name == "sin" || Name == "tan" || Name == "asin" || Name == "atan" ||
        Name == "sinh" || Name == "tanh" || Name == "cbrt")
      return 0.0;
  }
  if (X == 1.0) {
    if (Name == "acos")
      return 0.0;
    if (Name == "log" || Name == "log2" || Name == "log10")
      return 0.0;
  }
  return std::nullopt;
}

/// The set of integers f maps [Lo, Hi] onto, for a monotone
/// integer-valued rounding f — the exact member list the four
/// roundings produce, since f(Lo) and f(Hi) are integers and every
/// integer between them is attained. Declines when the run is longer
/// than this many members, in which case the caller keeps the plain
/// hull window instead (the members would state nothing the interval
/// does not).
std::optional<std::vector<double>> roundingMembers(llvm::StringRef Name,
                                                   const FloatWindow &A) {
  double LoImage = applyRounding(Name, A.Lo);
  double HiImage = applyRounding(Name, A.Hi);
  if (!std::isfinite(LoImage) || !std::isfinite(HiImage))
    return std::nullopt;
  double Span = HiImage - LoImage;
  if (Span < 0.0 || Span > 8.0)
    return std::nullopt;
  std::vector<double> Members;
  for (double V = LoImage; V <= HiImage; V += 1.0)
    Members.push_back(V);
  if (Members.empty())
    return std::nullopt;
  return Members;
}

/// Value rounded to Digits decimal places and printed with trailing
/// zeros dropped — what turns a certified bracket endpoint like
/// 2.0000000000000004 into the "2" a reader recognizes, and
/// 1.5707963267948966 into "1.5708". Printed through snprintf's own
/// %.*f (no locale-dependent formatting reaches here: clang-tidy runs
/// under the C locale) rather than APFloat's shortest-round-trip
/// spelling, which would keep every bit of the bracket's own noise.
std::string roundedDecimal(double Value, int Digits) {
  char Buffer[64];
  std::snprintf(Buffer, sizeof(Buffer), "%.*f", Digits, Value);
  std::string Text(Buffer);
  if (Text.find('.') != std::string::npos) {
    while (!Text.empty() && Text.back() == '0')
      Text.pop_back();
    if (!Text.empty() && Text.back() == '.')
      Text.pop_back();
  }
  if (Text == "-0")
    return "0";
  return Text;
}

/// The decimal precision a bracket's own endpoints are printed at:
/// four places, always. Four is what spells asin's upper corner as
/// the 1.5708 a reader recognizes rather than the full
/// 1.5707963267948966, and it is enough to keep two endpoints that
/// genuinely differ from collapsing into one number — a bracket
/// spanning [-2.3562, -2] must not print as "around -2", which would
/// state a pin the certified bracket does not carry.
constexpr int EndpointDigits = 4;

/// True when the bracket's two ends are the SAME number at the
/// printed precision — the operation's true result is one value,
/// known only to within the bracket, so the sentence names that value
/// rather than a degenerate interval.
bool endpointsAgree(const FloatWindow &Window) {
  double Scale = std::pow(10.0, EndpointDigits);
  return std::round(Window.Lo * Scale) == std::round(Window.Hi * Scale);
}

} // namespace

std::string approximatedWindowSpelling(const FloatWindow &Window) {
  std::string Lo = roundedDecimal(Window.Lo, EndpointDigits);
  std::string Hi = roundedDecimal(Window.Hi, EndpointDigits);
  if (endpointsAgree(Window))
    return "a k-ulp window around " + Lo;
  return "a k-ulp window around [" + Lo + ", " + Hi + "]";
}

std::optional<FloatImage>
mathCallImage(clang::ASTContext &Context, KernelSeam *Seam,
              const clang::CompoundStmt *Body, const clang::CallExpr *Call,
              const std::vector<const clang::Expr *> &EnclosingConditions) {
  const clang::FunctionDecl *Callee = stdFreeFunctionCallee(Call);
  if (!Callee)
    return std::nullopt;
  llvm::StringRef Name = simpleName(Callee);
  if (!isRecognizedMathName(Name))
    return std::nullopt;
  unsigned Arity = isBinaryMathName(Name) ? 2u : 1u;
  if (Call->getNumArgs() != Arity)
    return std::nullopt;

  // copysign(m, s): the answer is |m| carrying s's own SIGN BIT. This
  // is the one shape in the suite a window reader cannot state, since
  // +0 and −0 occupy the same window but not the same sign bit —
  // A2.xfer.sign's own copysign_negative_zero_outside turns on exactly
  // that difference (copysign(1, −0.0) is {−1}, and a checker reading
  // −0.0 as a plain zero computes {1} and misses it). std::signbit is
  // what reads the bit; the constant evaluator preserves it, so a
  // constant s answers one signed value and a non-constant s answers
  // the exact two-member set.
  if (Name == "copysign") {
    std::optional<double> Magnitude =
        constantDouble(Context, Call->getArg(0));
    if (!Magnitude || !std::isfinite(*Magnitude))
      return std::nullopt;
    double Size = std::fabs(*Magnitude);
    if (std::optional<double> Sign = constantDouble(Context, Call->getArg(1))) {
      double Value = std::signbit(*Sign) ? -Size : Size;
      FloatImage Image{FloatWindow{Value, Value}, /*AdmitsNaN=*/false};
      Image.Exact = std::vector<double>{Value};
      return Image;
    }
    FloatImage Image{FloatWindow{-Size, Size}, /*AdmitsNaN=*/false};
    Image.Exact = std::vector<double>{-Size, Size};
    return Image;
  }

  // fmin/fmax with one NaN operand: [c.math] pins the answer to the
  // OTHER operand — "if one argument is a NaN, fmax returns the other
  // argument" (numerics.tex's c.math synopsis, deferring to the C
  // standard's own 7.12.12 rows). This is the one min/max shape a
  // window fold cannot state, since the NaN operand has no window at
  // all; read it before the fold below rather than declining on it.
  if ((Name == "fmax" || Name == "fmin") && Body) {
    for (unsigned Side = 0; Side < 2; ++Side) {
      if (!namesNaN(Context, Call->getArg(Side)))
        continue;
      std::optional<FloatWindow> Other = floatOperandWindow(
          Context, *Body, Call->getArg(1 - Side), EnclosingConditions);
      if (!Other)
        return std::nullopt;
      FloatImage Image{*Other, /*AdmitsNaN=*/false};
      if (Other->Lo == Other->Hi)
        Image.Exact = std::vector<double>{Other->Lo};
      return Image;
    }
  }

  // The exactly-pinned corners, read before any window derivation or
  // kernel ask: a constant argument the standard fixes a value for
  // answers that value outright.
  if (Arity == 1) {
    if (std::optional<double> X = constantDouble(Context, Call->getArg(0))) {
      if (std::isfinite(*X)) {
        if (std::optional<double> Pinned = pinnedExactCorner(Name, *X)) {
          FloatImage Image{FloatWindow{*Pinned, *Pinned}, /*AdmitsNaN=*/false};
          Image.Exact = std::vector<double>{*Pinned};
          return Image;
        }
      }
    }
  }

  if (Name == "sin" || Name == "cos") {
    // A compile-time-constant argument that is itself infinite or NaN
    // pins the WHOLE result to NaN outright ([c.math]'s own
    // NaN-propagation/pole-at-infinity convention, MathSuite.h's own
    // doc comment on this fact) — no finite half survives, unlike the
    // ordinary case just below (A2.xfer.trig's own sin_infinity_outside:
    // `std::sin(INFINITY)` is EXACTLY {NaN}, not [-1, 1] union {NaN}).
    if (std::optional<llvm::APFloat> Constant =
            constantFloatValue(Context, Call->getArg(0))) {
      if (!Constant->isFinite()) {
        FloatImage Image{FloatWindow{0.0, 0.0}, /*AdmitsNaN=*/true};
        Image.NaNOnly = true;
        return Image;
      }
    }
    // No operand window is read for the ordinary case: sin/cos are
    // bounded over their WHOLE domain (see this function's own doc
    // comment in MathSuite.h for the [c.math] citation and the
    // IEEE-754 NaN-propagation argument), so the answer does not depend
    // on what floatOperandWindow would say about a FINITE argument.
    return FloatImage{FloatWindow{-1.0, 1.0}, /*AdmitsNaN=*/true};
  }

  if (Name == "sqrt") {
    if (!targetIsIEEEBinary64Public(Context) || !Body)
      return std::nullopt;
    std::optional<FloatWindow> Operand = floatOperandWindow(
        Context, *Body, Call->getArg(0), EnclosingConditions);
    if (!Operand)
      return std::nullopt;
    // [c.math]'s own domain-error convention (math_errhandling):
    // sqrt of a negative value returns NaN, with no finite branch
    // reachable — MathSuite.cpp's own checkMathSuite diagnostic already
    // states this fact for its own report; this is the SAME split,
    // read here as a containment-ready FloatImage instead of a bare
    // diagnostic sentence.
    if (Operand->Hi < 0.0) {
      FloatImage Image{FloatWindow{0.0, 0.0}, /*AdmitsNaN=*/true};
      Image.NaNOnly = true;
      return Image;
    }
    if (Operand->Lo >= 0.0)
      return FloatImage{FloatWindow{std::sqrt(Operand->Lo),
                                     std::sqrt(Operand->Hi)},
                        /*AdmitsNaN=*/false};
    // Straddles zero: the negative sub-range contributes NaN, the
    // nonnegative sub-range contributes its own exact sqrt image —
    // sqrt is monotone over the nonnegative half, so [0, Operand->Hi]'s
    // own image is [0, sqrt(Operand->Hi)].
    return FloatImage{FloatWindow{0.0, std::sqrt(Operand->Hi)},
                      /*AdmitsNaN=*/true};
  }

  if (!Body)
    return std::nullopt;

  // Both operands' own finite windows, read the same way every other
  // site in this unit reads them.
  std::optional<FloatWindow> A =
      floatOperandWindow(Context, *Body, Call->getArg(0), EnclosingConditions);
  if (!A)
    return std::nullopt;
  std::optional<FloatWindow> B;
  if (Arity == 2) {
    B = floatOperandWindow(Context, *Body, Call->getArg(1),
                            EnclosingConditions);
    if (!B)
      return std::nullopt;
  }

  // The local, exactly-folded families: min/max/abs fold their
  // endpoints, and the four roundings answer their exact integer
  // member list. No kernel ask: each is exactly computable from two
  // finite endpoints, and asking for a bracket over a value the
  // arithmetic already pins would state less than is known.
  if (isLocalMinMaxName(Name) || isLocalAbsName(Name)) {
    return FloatImage{localArithmeticWindow(Name, *A, B ? &*B : nullptr),
                      /*AdmitsNaN=*/false};
  }
  if (isRoundingName(Name)) {
    FloatImage Image{localArithmeticWindow(Name, *A, nullptr),
                     /*AdmitsNaN=*/false};
    Image.Exact = roundingMembers(Name, *A);
    return Image;
  }

  // The log family's domain edge at 0: a window entirely at or below
  // 0 is a fully decided domain violation, exactly {NaN}
  // (math_errhandling's convention, the same split std::sqrt's own
  // negative half takes above). Read BEFORE the ask, since no bracket
  // encloses a result that is not a real number.
  if (isLogFamily(Name) && A->Hi <= 0.0) {
    FloatImage Image{FloatWindow{0.0, 0.0}, /*AdmitsNaN=*/true};
    Image.NaNOnly = true;
    return Image;
  }

  // The approximated family: ask the kernel for the certified bracket
  // it already proves. [c.math] pins none of these exactly (it defers
  // to the C standard, which allows an implementation-approximated
  // result), so the answer carries the k-ulp phrasing rather than
  // claiming the bracket's own endpoints as the result.
  std::optional<std::string> Op =
      Arity == 2 ? approximatedBinaryTransferOp(Name)
                 : approximatedTransferOp(Name);
  if (!Op)
    return std::nullopt;
  if (!Seam || !Seam->IsLive())
    return std::nullopt;
  std::optional<std::string> Answer =
      Arity == 2
          ? Seam->Ask1("kernel_transfer", binaryTransferWire(*Op, *A, *B))
          : Seam->Ask1("kernel_transfer", unaryTransferWire(*Op, *A));
  if (!Answer)
    return std::nullopt;
  std::optional<FloatWindow> Window = transferAnswerWindow(*Answer);
  if (!Window)
    return std::nullopt;
  FloatImage Image{*Window, /*AdmitsNaN=*/false};
  Image.Spelling = approximatedWindowSpelling(*Window);
  return Image;
}

void checkMathSuite(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  clang::ASTContext &Context = Function->getASTContext();
  MathCallCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const MathCallSite &Site : Collector.Sites) {
    clang::SourceLocation Loc = Site.Call->getBeginLoc();
    llvm::StringRef Name = Site.Name;

    // An INTEGER-typed abs/min/max belongs to the integer window
    // judgment (DeclaredJudgment.cpp's own transfer arms) — the
    // [c.math.abs] integer overloads are exact on ints, and a
    // float-window decline here would restate a question the integer
    // judge already answers.
    if (isLocalAbsName(Name) || isLocalMinMaxName(Name)) {
      // An argument is integer either directly, or — for the
      // initializer-list overload `std::max({a, b, c})` ([alg.min.max]
      // takes an `initializer_list<T>`) — when every element of the list
      // is. The list itself is a class type, so testing only the
      // argument's own type read the braced spelling as non-integer and
      // let the float judge answer a question the integer judge owns.
      auto isIntegerOperand = [](const clang::Expr *Arg) {
        const clang::Expr *Bare = Arg->IgnoreParenImpCasts();
        if (Bare->getType()->isIntegerType())
          return true;
        // The braced list reaches its InitListExpr through the
        // initializer_list construction wrapping ([dcl.init.list]).
        const clang::Expr *Cursor = Bare;
        for (int Steps = 0; Steps < 6; ++Steps) {
          Cursor = Cursor->IgnoreParenImpCasts();
          if (const auto *StdList =
                  clang::dyn_cast<clang::CXXStdInitializerListExpr>(Cursor)) {
            Cursor = StdList->getSubExpr();
            continue;
          }
          if (const auto *Materialize =
                  clang::dyn_cast<clang::MaterializeTemporaryExpr>(Cursor)) {
            Cursor = Materialize->getSubExpr();
            continue;
          }
          if (const auto *Cleanups =
                  clang::dyn_cast<clang::ExprWithCleanups>(Cursor)) {
            Cursor = Cleanups->getSubExpr();
            continue;
          }
          break;
        }
        const auto *List = clang::dyn_cast<clang::InitListExpr>(
            Cursor->IgnoreParenImpCasts());
        if (!List || List->getNumInits() == 0)
          return false;
        for (const clang::Expr *Element : List->inits())
          if (!Element->IgnoreParenImpCasts()->getType()->isIntegerType())
            return false;
        return true;
      };
      bool AllIntegerArgs = !Site.Args.empty();
      for (const clang::Expr *Arg : Site.Args)
        if (!isIntegerOperand(Arg))
          AllIntegerArgs = false;
      if (AllIntegerArgs)
        continue;
    }

    // ONE derivation serves this loop and the judgment layer alike:
    // mathCallImage answers every shape the suite reads (the pinned
    // corners, copysign's sign-bit read, the local min/max/abs/rounding
    // fold, sqrt's exact domain split, the log family's domain edge,
    // and the kernel-asked certified brackets). This loop's own job is
    // only to RECORD the determined window for coverage and to name
    // the blocking construct when nothing answers — never to re-derive
    // what the image reader already derives, and never to print a
    // determination, which is not an error and lands at a line no
    // marker designates.
    // This suite is a DISPATCH seam like every other judging entry: the
    // span carries the call it is deriving, and the readers beneath it
    // record into it. Without one, a position blocked here produced a
    // bare root — a trace naming no reader, no gate, and no operand, so
    // the work item it stands for could not be read off the document.
    SpanScope Span("math-call-window", Site.Call);

    std::optional<FloatImage> Image =
        mathCallImage(Context, Seam, Body, Site.Call, Site.EnclosingConditions);
    if (Image) {
      // A NaN-admitting image carries no plain FloatWindow to record —
      // the containment judge at the value's own sink is what reads it.
      if (!Image->AdmitsNaN)
        recordRefinedFloatWindow(Site.Call->getSourceRange(), Image->Window,
                                 "double");
      // What the span records is what the image states: the k-ulp
      // phrasing when the producer set one, "{NaN}" for a fully-decided
      // NaN-only result, the finite interval otherwise.
      if (Image->Spelling)
        Span.answered(*Image->Spelling);
      else if (Image->NaNOnly)
        Span.answered("{NaN}");
      else
        Span.answered("[" + roundedDecimal(Image->Window.Lo, EndpointDigits) +
                      ", " + roundedDecimal(Image->Window.Hi, EndpointDigits) +
                      "]");
      continue;
    }

    if (Name == "hypot" && Site.Args.size() != 2) {
      Report(Loc, "undetermined: " +
                      declineSpan(Context, "math-overload-arity-not-read",
                                  Site.Call, Site.Call,
                                  "no window — std::hypot's 3-argument "
                                  "overload is not read by this unit"));
      continue;
    }
    if (Name == "sqrt" && !targetIsIEEEBinary64Public(Context)) {
      Report(Loc, "undetermined: " +
                      declineSpan(Context, "ieee-premise-not-yet-read",
                                  Site.Call, Site.Call,
                                  "no window — is_iec559 does not hold for "
                                  "this target's double format"));
      continue;
    }
    if (approximatedTransferOp(Name) || approximatedBinaryTransferOp(Name)) {
      if (!Seam || !Seam->IsLive()) {
        Report(Loc, "undetermined: " +
                        declineSpan(Context, "kernel-seam-not-live", Site.Call,
                                    Site.Call,
                                    "no window — the approximated-function "
                                    "bracket could not be asked"));
        continue;
      }
    }
    // The operand the derivation stopped on: the first argument with no
    // readable window of its own, which is the one to fix. A reader
    // beneath this seam may have named a deeper gate on that operand;
    // projectedSentence makes that deeper projection the printed
    // sentence, and with no trace installed this site's own sentence
    // stands.
    const clang::Expr *Blocking = Site.Call;
    for (const clang::Expr *Arg : Site.Args) {
      if (!floatOperandWindow(Context, *Body, Arg, Site.EnclosingConditions)) {
        Blocking = Arg;
        break;
      }
    }
    Report(Loc, "undetermined: " +
                    projectedSentence(declineSpan(
                        Context, "math-operand-window-not-derived", Site.Call,
                        Blocking,
                        "no window — an operand is not a literal, guarded "
                        "parameter, or straight-line local with a derivable "
                        "finite window")));
  }
}

} // namespace clang::tidy::refined
