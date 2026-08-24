//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "MathSuite.h"
#include "DeclNames.h"
#include "FloatPremise.h"
#include "KernelSeam.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cmath>
#include <cstdint>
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
const clang::FunctionDecl *stdFreeFunctionCallee(const clang::CallExpr *Call) {
  const clang::FunctionDecl *Callee = Call->getDirectCallee();
  if (!Callee || clang::isa<clang::CXXMethodDecl>(Callee))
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
      "sqrt", "cbrt", "exp", "log", "log2", "log10", "sin",
      "cos",  "tan",  "hypot", "min", "max", "abs", "floor",
      "ceil", "round", "trunc",
  };
  for (llvm::StringRef N : Names)
    if (Name == N)
      return true;
  return false;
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
  if (Name == "min" && B)
    return FloatWindow{std::min(A.Lo, B->Lo), std::min(A.Hi, B->Hi)};
  if (Name == "max" && B)
    return FloatWindow{std::max(A.Lo, B->Lo), std::max(A.Hi, B->Hi)};
  if (Name == "abs") {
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
  return std::nullopt;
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
  if (Name == "min" || Name == "max" || Name == "abs" ||
      isRoundingName(Name)) {
    if (Name == "min" || Name == "max") {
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

std::optional<FloatImage> mathCallImage(const clang::CallExpr *Call) {
  const clang::FunctionDecl *Callee = stdFreeFunctionCallee(Call);
  if (!Callee)
    return std::nullopt;
  llvm::StringRef Name = simpleName(Callee);
  if (Name != "sin" && Name != "cos")
    return std::nullopt;
  if (Call->getNumArgs() != 1)
    return std::nullopt;
  // No operand window is read at all: sin/cos are bounded over their
  // WHOLE domain (see this function's own doc comment in MathSuite.h
  // for the [c.math] citation and the IEEE-754 NaN-propagation
  // argument), so the answer does not depend on what floatOperandWindow
  // would say about the argument.
  return FloatImage{FloatWindow{-1.0, 1.0}, /*AdmitsNaN=*/true};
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
    if (Name == "abs" || Name == "min" || Name == "max") {
      bool AllIntegerArgs = !Site.Args.empty();
      for (const clang::Expr *Arg : Site.Args)
        if (!Arg->IgnoreParenImpCasts()->getType()->isIntegerType())
          AllIntegerArgs = false;
      if (AllIntegerArgs)
        continue;
    }

    // hypot: 2-argument only (c.math.hypot3's 3-argument overload is
    // not read); both operands need a finite FloatWindow.
    if (Name == "hypot") {
      if (Site.Args.size() != 2) {
        Report(Loc, "undetermined: math-operand-window-not-derived "
                    "(std::hypot's 3-argument overload is not read by "
                    "this unit)");
        continue;
      }
      std::optional<FloatWindow> A = floatOperandWindow(
          Context, *Body, Site.Args[0], Site.EnclosingConditions);
      std::optional<FloatWindow> B = floatOperandWindow(
          Context, *Body, Site.Args[1], Site.EnclosingConditions);
      if (!A || !B) {
        Report(Loc, "undetermined: math-operand-window-not-derived (an "
                    "operand is not a literal, guarded parameter, or "
                    "straight-line local with a derivable finite window)");
        continue;
      }
      if (!Seam || !Seam->IsLive()) {
        Report(Loc, "undetermined: the kernel seam did not answer (the "
                    "hypot bracket could not be asked)");
        continue;
      }
      std::optional<std::string> Answer =
          Seam->Ask1("kernel_transfer", binaryTransferWire("js.hypot", *A, *B));
      std::optional<FloatWindow> Window =
          Answer ? transferAnswerWindow(*Answer) : std::nullopt;
      if (!Window) {
        Report(Loc, "undetermined: the kernel seam did not answer (the "
                    "hypot bracket question returned nothing usable)");
        continue;
      }
      recordRefinedFloatWindow(Site.Call->getSourceRange(), *Window, "double");
      continue;
    }

    if (Site.Args.size() != 1) {
      // min/max take two arguments; every other recognized name is
      // unary. A min/max call falls through to the two-argument branch
      // below instead.
      if (!(Name == "min" || Name == "max") || Site.Args.size() != 2) {
        Report(Loc, "undetermined: math-operand-window-not-derived "
                    "(an unexpected argument count for a recognized "
                    "<cmath> name)");
        continue;
      }
    }

    std::optional<FloatWindow> A = floatOperandWindow(
        Context, *Body, Site.Args[0], Site.EnclosingConditions);
    std::optional<FloatWindow> B;
    if (Site.Args.size() == 2)
      B = floatOperandWindow(Context, *Body, Site.Args[1],
                              Site.EnclosingConditions);

    // sin/cos over an operand with no derivable finite window: the
    // whole-domain [-1, 1] union {NaN} fact IS derivable here (see
    // mathCallImage's own doc comment for the [c.math] citation and
    // the IEEE-754 argument), but this loop only ever REPORTS a
    // FloatWindow (recordRefinedFloatWindow) or a plain diagnostic
    // sentence — neither carries a NaN-admitting set, and printing the
    // fact as a diagnostic here would be reporting a claim no
    // containment judge has actually consumed, exactly the
    // moved-between-buckets outcome this checker's own doctrine
    // forbids. So this site still falls through to the generic decline
    // below (a real undetermined, not a dressed-up one) until
    // DeclaredJudgment's float containment ladder is the one asking for
    // the fact through mathCallImage below.
    if (!A || (Site.Args.size() == 2 && !B)) {
      Report(Loc, "undetermined: math-operand-window-not-derived (an "
                  "operand is not a literal, guarded parameter, or "
                  "straight-line local with a derivable finite window)");
      continue;
    }

    // math.3: min/max/abs/rounding — local, exact, no kernel ask.
    if (Name == "min" || Name == "max" || Name == "abs" ||
        isRoundingName(Name)) {
      FloatWindow Window =
          localArithmeticWindow(Name, *A, B ? &*B : nullptr);
      recordRefinedFloatWindow(Site.Call->getSourceRange(), Window, "double");
      continue;
    }

    // math.2: log family's domain edge at 0. A window entirely at or
    // below 0 is a fully decided domain violation — DETERMINED, not
    // undetermined, per this unit's own header comment: math_errhandling
    // (numerics.tex's c.math synopsis, MATH_ERRNO/MATH_ERREXCEPT) is the
    // deferred-to-C convention this decision cites truthfully rather
    // than inventing a C++-specific rule; sqrt(negative) below takes
    // the mirrored NaN outcome.
    if (isLogFamily(Name) && A->Hi <= 0.0) {
      Report(Loc,
             "determined: log-domain-error (the argument's window is "
             "entirely at or below 0; std::log/log2/log10 defer to the "
             "C standard's math_errhandling pole/domain-error convention "
             "for this input — a pole error at exactly 0, a domain error "
             "for a negative argument)");
      continue;
    }

    // math.1: sqrt is exactly pinned once is_iec559 is confirmed —
    // IEC 60559 requires sqrt to be correctly rounded, so the exact
    // endpoint images are the answer, not a certified bracket.
    if (Name == "sqrt") {
      if (!targetIsIEEEBinary64Public(Context)) {
        Report(Loc, "undetermined: ieee-premise-not-yet-read (is_iec559 "
                    "does not hold for this target's double format)");
        continue;
      }
      if (A->Hi < 0.0) {
        Report(Loc,
               "determined: sqrt-domain-error (the argument's window is "
               "entirely negative; C's domain-error convention returns "
               "NaN for std::sqrt of a negative argument, per this "
               "unit's own math_errhandling comment)");
        continue;
      }
      if (A->Lo < 0.0) {
        // straddles zero: the walk does not yet split a domain-crossing
        // sqrt operand into its nonnegative image plus a NaN half (the
        // same split the Go adapter's domainSplitImage performs) — name
        // the construct rather than approximate it.
        Report(Loc, "undetermined: math-operand-window-not-derived "
                    "(std::sqrt's argument window straddles zero; the "
                    "split into a nonnegative exact image and a "
                    "negative-domain NaN is not built)");
        continue;
      }
      FloatWindow Window{std::sqrt(A->Lo), std::sqrt(A->Hi)};
      recordRefinedFloatWindow(Site.Call->getSourceRange(), Window, "double");
      continue;
    }

    // math.1: the approximated family — cbrt/exp/log/log2/log10/sin/
    // cos/tan past their domain edge — asks the kernel seam for the
    // certified bracket, exactly mirroring the Go adapter's own
    // unaryTransfer.
    std::optional<std::string> Op = approximatedTransferOp(Name);
    if (!Op) {
      Report(Loc, "undetermined: math-operand-window-not-derived "
                  "(an unrecognized <cmath> shape)");
      continue;
    }
    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "approximated-function bracket could not be asked)");
      continue;
    }
    std::optional<std::string> Answer =
        Seam->Ask1("kernel_transfer", unaryTransferWire(*Op, *A));
    std::optional<FloatWindow> Window =
        Answer ? transferAnswerWindow(*Answer) : std::nullopt;
    if (!Window) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "approximated-function bracket question returned "
                  "nothing usable)");
      continue;
    }
    recordRefinedFloatWindow(Site.Call->getSourceRange(), *Window, "double");
  }
}

} // namespace clang::tidy::refined
