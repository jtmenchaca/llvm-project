//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "FactExport.h"
#include "FloatPremise.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclBase.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/OperationKinds.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/Twine.h"
#include "llvm/Support/Casting.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <functional>
#include <optional>
#include <string>
#include <system_error>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// The RULED cases-schema's own identity fields — the same three
/// values every producer states (docs/one-checker/fact-schema.md).
/// `language` "cpp" and `runtime.band` "c++17" mirror EXACTLY the
/// constants the consumer checks against
/// (foreign_edge_artifact.rs::COMPILED_BINARY_ARTIFACT_LANGUAGE,
/// COMPILED_BINARY_RUNTIME_BAND) — a mismatch here is a decline there,
/// not a degraded read.
const char *const ArtifactKind = "fact-artifact";
const char *const ArtifactLanguage = "cpp";
const char *const RuntimeBand = "c++17";

/// One Case, as this unit ever emits it: the wire's `{"sort":"number",
/// "set":{"forms":[...]}}` shape (`fact-schema.md`'s Case union) built
/// directly off a derived SignedWindow through the SAME atLeast/atMost
/// wire pair WindowNarrowing.h's own windowWire spells for a diagnostic
/// string — reused here as structured llvm::json rather than a second
/// string-templated encoder. Every window this unit derives is an
/// INTEGER window (SignedWindow, WindowNarrowing.h's own scope), so
/// "number" is the only sort this file's Case ever states; "string" /
/// "boolean" / "null" / "object" are the schema's other sorts, never
/// reached by an integer-only exporter.
llvm::json::Value numberCaseJson(const SignedWindow &Window) {
  llvm::json::Array Forms;
  Forms.push_back(llvm::json::Object{
      {"form", "atLeast"},
      {"a", llvm::json::Object{{"num", Window.Lo}, {"exp", 0}}},
  });
  Forms.push_back(llvm::json::Object{
      {"form", "atMost"},
      {"a", llvm::json::Object{{"num", Window.Hi}, {"exp", 0}}},
  });
  return llvm::json::Object{
      {"sort", "number"},
      {"set", llvm::json::Object{{"forms", std::move(Forms)}}},
  };
}

/// One position's own `"cases"` array — a single derived window still
/// spells as the one-element list the schema requires (fact-schema.md:
/// "a single case still spells as a one-element list").
llvm::json::Value casesArrayJson(const SignedWindow &Window) {
  llvm::json::Array Cases;
  Cases.push_back(numberCaseJson(Window));
  return Cases;
}

/// V's own exact dyadic pair {Num, Exp} with `V == Num * 2^Exp` —
/// the bit-exact decomposition every finite IEEE-754 binary64 value
/// has, read straight off the value's own bit pattern (the same
/// algorithm the kernel bridge's own encoder runs for a TypeScript
/// number, kernelbridge/primitives/dyadic_rationals.go's
/// DyadicOfNumber, restated here in C++ since this exporter has no
/// dependency on that Go package). Canonical form: Num is odd, or the
/// pair is {0, 0} — the same canonicalization DyadicOfNumber's own
/// doc comment states, so two dyadics denote the same value exactly
/// when their canonical forms are equal. V must be finite: a
/// FloatWindow's own invariant (FloatPremise.h) is that both endpoints
/// are always finite, so this function is never asked to encode NaN
/// or +-infinity — the two non-finite wire spellings ("-inf"/"+inf"/
/// "-0") that wire_format.go's WireNumber union also carries are
/// therefore never reached from this exporter's own derivation.
struct Dyadic {
  int64_t Num;
  int64_t Exp;
};

Dyadic dyadicOfDouble(double V) {
  if (V == 0.0)
    return Dyadic{0, 0};

  uint64_t Bits = 0;
  static_assert(sizeof(Bits) == sizeof(V), "double is not 8 bytes");
  std::memcpy(&Bits, &V, sizeof(Bits));

  bool Negative = (Bits >> 63) != 0;
  uint64_t Biased = (Bits >> 52) & 0x7ffULL;
  int64_t Num = static_cast<int64_t>(Bits & 0xfffffffffffffULL); // low 52 bits
  int64_t Exp;
  if (Biased == 0) {
    Exp = -1074; // subnormal: no implicit leading bit
  } else {
    Num += static_cast<int64_t>(1) << 52; // the implicit leading 1.
    Exp = static_cast<int64_t>(Biased) - 1075;
  }
  while (Num % 2 == 0 && Num != 0) {
    Num /= 2;
    Exp += 1;
  }
  if (Negative)
    Num = -Num;
  return Dyadic{Num, Exp};
}

/// One Case over a FloatWindow — the wire's `{"sort":"number",
/// "set":{"forms":[...]}}` shape, endpoints spelled as the exact
/// dyadic pair dyadicOfDouble reads off each bound rather than the
/// decimal-string/exp-0 spelling the integer-only numberCaseJson
/// above uses (an arbitrary binary64 bound is not, in general, an
/// integer, so exp is not always 0 here).
llvm::json::Value numberCaseJson(const FloatWindow &Window) {
  Dyadic Lo = dyadicOfDouble(Window.Lo);
  Dyadic Hi = dyadicOfDouble(Window.Hi);
  llvm::json::Array Forms;
  Forms.push_back(llvm::json::Object{
      {"form", "atLeast"},
      {"a", llvm::json::Object{{"num", Lo.Num}, {"exp", Lo.Exp}}},
  });
  Forms.push_back(llvm::json::Object{
      {"form", "atMost"},
      {"a", llvm::json::Object{{"num", Hi.Num}, {"exp", Hi.Exp}}},
  });
  return llvm::json::Object{
      {"sort", "number"},
      {"set", llvm::json::Object{{"forms", std::move(Forms)}}},
  };
}

/// One position's own `"cases"` array over a FloatWindow — the
/// float-sort restatement of the integer casesArrayJson above.
llvm::json::Value casesArrayJson(const FloatWindow &Window) {
  llvm::json::Array Cases;
  Cases.push_back(numberCaseJson(Window));
  return Cases;
}

/// One entry position: `{"name": ..., "cases": [...]}` — the scalar
/// entry shape (fact-schema.md); this exporter never states a sequence
/// entry (no landed reader derives an element window for a container
/// parameter today).
llvm::json::Value entryRowJson(llvm::StringRef Name,
                                const SignedWindow &Window) {
  return llvm::json::Object{
      {"name", Name.str()},
      {"cases", casesArrayJson(Window)},
  };
}

/// The hull of two windows — [min(Lo,Lo'), max(Hi,Hi')] — the window a
/// function's own set of `return` statements admits when more than one
/// is read: any one of them may be the value that actually returns, so
/// the fact must cover every one, the same join
/// localVarWindowAtUse's own if-branch join (WindowNarrowing.h) applies
/// to two values that might each hold at a use site.
SignedWindow hull(const SignedWindow &A, const SignedWindow &B) {
  return SignedWindow{std::min(A.Lo, B.Lo), std::max(A.Hi, B.Hi)};
}

/// The float-sort restatement of hull, over two FloatWindows.
FloatWindow hull(const FloatWindow &A, const FloatWindow &B) {
  return FloatWindow{std::min(A.Lo, B.Lo), std::max(A.Hi, B.Hi)};
}

/// One function's derivable facts: the entry windows (parallel to
/// `Function->parameters()`) and the return window, when every position
/// this unit visits reads.
struct FunctionFacts {
  std::vector<SignedWindow> EntryWindows;
  SignedWindow ReturnWindow;
};

/// One double/float-returning function's derivable facts: every
/// parameter is still a fixed-width signed integer (EntryWindows,
/// exactly the same shape/rule FunctionFacts states — this exporter
/// has no declared-type window for an unguarded double/float
/// parameter, since its own domain is the full NaN/infinity-admitting
/// binary64 range, not a finite window; only a return-site guard
/// narrows one, via guardedFloatParamWindow, and that narrowing is
/// per-use-site, not a caller-facing entry contract), and the return
/// window is a FloatWindow, Sort naming which of "double"/"float" the
/// function's own return type spells.
struct FloatFunctionFacts {
  std::vector<SignedWindow> EntryWindows;
  FloatWindow ReturnWindow;
  std::string Sort;
};

/// Every `if` whose THEN-branch encloses `Target` inside `Body`'s own
/// top-level statement list, collected outside-in — the same
/// enclosing-condition walk `DivisionCollector`/`IndexCollector`
/// (GuardedDivide.cpp, GuardedIndex.cpp) run for their own constructs,
/// applied here to a ReturnStmt instead. A single-level, non-nested
/// walk: this reads exactly the shape `narrowWindowByCondition` itself
/// is documented to narrow (a straight-line function body with a
/// return sitting inside zero or more enclosing `if` THEN-branches).
void collectEnclosingConditions(const clang::Stmt *Body,
                                 const clang::Stmt *Target,
                                 std::vector<const clang::Expr *> &Out) {
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body)) {
    for (const clang::Stmt *S : Compound->body()) {
      if (S == Target ||
          S->getSourceRange().fullyContains(Target->getSourceRange())) {
        if (const auto *If = clang::dyn_cast<clang::IfStmt>(S))
          if (If->getThen())
            collectEnclosingConditions(If->getThen(), Target, Out);
        return;
      }
    }
    return;
  }
  if (const auto *If = clang::dyn_cast<clang::IfStmt>(Body)) {
    if (If->getCond())
      Out.push_back(If->getCond());
    if (If->getThen())
      collectEnclosingConditions(If->getThen(), Target, Out);
  }
}

/// One `return <expr>;`'s own window, read through the three readers
/// this unit's header names, tried in order — the first that answers
/// wins:
///   1. the returned expression is a fixed-width signed integer
///      ParmVarDecl (signedParam/signedIntegerWindow), narrowed by any
///      enclosing if-guard's comparisons (narrowWindowByCondition).
///   2. the returned expression is a local VarDecl whose window
///      localVarWindowAtUse derives at the return site.
///   3. the returned expression is itself an integer literal — the
///      single-value window {N, N}.
/// Anything else (a call result, a field access, a compound
/// expression, a non-integer type) answers std::nullopt: not one of
/// the three shapes this unit reads.
std::optional<SignedWindow>
returnStmtWindow(clang::ASTContext &Context, const clang::CompoundStmt &Body,
                  const clang::ReturnStmt &Return) {
  const clang::Expr *Value = Return.getRetValue();
  if (!Value)
    return std::nullopt;
  Value = Value->IgnoreParenImpCasts();

  std::vector<const clang::Expr *> EnclosingConditions;
  collectEnclosingConditions(&Body, &Return, EnclosingConditions);

  if (const clang::ParmVarDecl *Param = signedParam(Value)) {
    std::optional<SignedWindow> Window =
        signedIntegerWindow(Context, Param->getType());
    if (!Window)
      return std::nullopt;
    SignedWindow Narrowed = *Window;
    for (const clang::Expr *Cond : EnclosingConditions)
      narrowWindowByCondition(Cond, Param, Narrowed);
    return Narrowed;
  }

  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Value)) {
    if (const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl())) {
      if (Var->isLocalVarDecl())
        return localVarWindowAtUse(Context, Body, *Var, Ref->getBeginLoc());
    }
  }

  if (std::optional<int64_t> Literal = integerLiteralValue(Value))
    return SignedWindow{*Literal, *Literal};

  return std::nullopt;
}

/// True for the three binary operator kinds derivedAdditionWindow /
/// derivedSubtractionWindow / derivedMultiplicationWindow (FloatPremise.h)
/// each cover — the same three FloatSiteCollector recognizes as an
/// arithmetic site in FloatPremise.cpp.
bool isDerivableFloatArithmeticOp(clang::BinaryOperatorKind Op) {
  return Op == clang::BO_Add || Op == clang::BO_Sub || Op == clang::BO_Mul;
}

/// One `return <expr>;`'s own FloatWindow, read through the FloatPremise
/// machinery this exporter now consumes rather than re-derives:
///   1. `Value` is itself a `+`/`-`/`*` over two double/float operands —
///      each operand's own window is read via floatOperandWindow
///      (a float literal; a local double/float VarDecl's straight-line
///      window; or a bare ParmVarDecl dominated by a two-sided
///      enclosing guard, against EnclosingConditions), then the
///      matching outward-rounded arithmetic member combines them.
///   2. `Value` is itself one of floatOperandWindow's three directly-
///      readable operand shapes (a float literal, a local double/float
///      VarDecl, or a two-sided-guarded ParmVarDecl) — the same three
///      shapes, read directly rather than as an arithmetic operand.
/// `Blocked`, when set, names the first construct that stopped this
/// return statement from deriving — "float-call-transfer-not-built:
/// <callee>" for a call, "float-arithmetic-operator-not-built: <op>"
/// for an arithmetic op this member set does not cover (division,
/// unary +/-, ...), or "float-operand-window-not-derived" when the
/// shape IS one of the two read here but an operand's own window did
/// not resolve (an unguarded or one-sided-guarded parameter, an
/// unreadable local, ...). `Blocked` is left untouched when `Value` is
/// nullptr (a bare `return;`) or the return type is not itself
/// double/float — those are the caller's own checks, not this
/// reader's.
std::optional<FloatWindow>
floatReturnStmtWindow(clang::ASTContext &Context,
                       const clang::CompoundStmt &Body,
                       const clang::ReturnStmt &Return,
                       std::string &Blocked) {
  const clang::Expr *Value = Return.getRetValue();
  if (!Value)
    return std::nullopt;
  Value = Value->IgnoreParenImpCasts();

  std::vector<const clang::Expr *> EnclosingConditions;
  collectEnclosingConditions(&Body, &Return, EnclosingConditions);

  if (const auto *Call = clang::dyn_cast<clang::CallExpr>(Value)) {
    std::string Callee = "<call>";
    if (const clang::FunctionDecl *Callee_ = Call->getDirectCallee())
      Callee = Callee_->getQualifiedNameAsString();
    Blocked = "float-call-transfer-not-built: " + Callee;
    return std::nullopt;
  }

  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Value)) {
    if (!isDerivableFloatArithmeticOp(BO->getOpcode())) {
      Blocked = "float-arithmetic-operator-not-built: " +
                clang::BinaryOperator::getOpcodeStr(BO->getOpcode()).str();
      return std::nullopt;
    }
    std::optional<FloatWindow> LHS = floatOperandWindow(
        Context, Body, BO->getLHS(), EnclosingConditions);
    std::optional<FloatWindow> RHS = floatOperandWindow(
        Context, Body, BO->getRHS(), EnclosingConditions);
    if (!LHS || !RHS) {
      Blocked = "float-operand-window-not-derived";
      return std::nullopt;
    }
    switch (BO->getOpcode()) {
    case clang::BO_Add:
      return derivedAdditionWindow(*LHS, *RHS);
    case clang::BO_Sub:
      return derivedSubtractionWindow(*LHS, *RHS);
    case clang::BO_Mul:
      return derivedMultiplicationWindow(*LHS, *RHS);
    default:
      Blocked = "float-arithmetic-operator-not-built: " +
                clang::BinaryOperator::getOpcodeStr(BO->getOpcode()).str();
      return std::nullopt;
    }
  }

  std::optional<FloatWindow> Direct =
      floatOperandWindow(Context, Body, Value, EnclosingConditions);
  if (Direct)
    return Direct;
  Blocked = "float-operand-window-not-derived";
  return std::nullopt;
}

/// `Function`'s own derivable facts, or std::nullopt when any position
/// this exporter's own scope covers does not read: any parameter whose
/// type is not a fixed-width signed integer, or no `return <expr>;`
/// this unit's three readers can all agree a window for (every
/// recognized return statement must itself answer; one unreadable
/// return statement among several stops the whole function, since a
/// fact that covers only SOME of a function's own return sites is not
/// a fact about what the function returns).
std::optional<FunctionFacts> functionFactsOf(const clang::FunctionDecl &Function) {
  if (!Function.hasBody())
    return std::nullopt;
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function.getBody());
  if (!Body)
    return std::nullopt;

  clang::ASTContext &Context = Function.getASTContext();

  FunctionFacts Facts;
  if (Function.parameters().empty())
    return std::nullopt;
  for (const clang::ParmVarDecl *Param : Function.parameters()) {
    std::optional<SignedWindow> Window =
        signedIntegerWindow(Context, Param->getType());
    if (!Window)
      return std::nullopt;
    Facts.EntryWindows.push_back(*Window);
  }

  std::optional<SignedWindow> Joined;
  bool SawUnreadableReturn = false;
  // A straight-line walk of every ReturnStmt reachable from Body,
  // without descending into a nested function/lambda — the same
  // reach WindowNarrowing.h's own readers assume of the body they are
  // handed.
  std::vector<const clang::ReturnStmt *> Returns;
  {
    std::vector<const clang::Stmt *> Frontier{Body};
    while (!Frontier.empty()) {
      const clang::Stmt *Current = Frontier.back();
      Frontier.pop_back();
      if (!Current)
        continue;
      if (const auto *Return = clang::dyn_cast<clang::ReturnStmt>(Current)) {
        Returns.push_back(Return);
        continue;
      }
      if (clang::isa<clang::LambdaExpr>(Current))
        continue;
      for (const clang::Stmt *Child : Current->children())
        Frontier.push_back(Child);
    }
  }
  if (Returns.empty())
    return std::nullopt;

  for (const clang::ReturnStmt *Return : Returns) {
    std::optional<SignedWindow> Window = returnStmtWindow(Context, *Body, *Return);
    if (!Window) {
      SawUnreadableReturn = true;
      break;
    }
    Joined = Joined ? hull(*Joined, *Window) : *Window;
  }
  if (SawUnreadableReturn || !Joined)
    return std::nullopt;
  Facts.ReturnWindow = *Joined;
  return Facts;
}

/// True when T is `double` or `float`'s own canonical BuiltinType kind
/// — the same two sorts FloatPremise.h's own isBinaryFloatType
/// recognizes, restated as a one-line QualType check on the RETURN
/// type rather than delegated, since this call site needs the sort's
/// own name ("double"/"float") alongside the true/false answer and
/// isBinaryFloatType states only the latter.
std::optional<std::string> floatReturnSort(clang::QualType T) {
  const auto *BT = T.getCanonicalType()->getAs<clang::BuiltinType>();
  if (!BT)
    return std::nullopt;
  if (BT->getKind() == clang::BuiltinType::Double)
    return std::string("double");
  if (BT->getKind() == clang::BuiltinType::Float)
    return std::string("float");
  return std::nullopt;
}

/// The first loop construct (`for`/`while`/`do`) reachable from Body
/// without descending into a nested function/lambda, named as
/// "float-loop-not-built" — the shape neither returnStmtWindow's
/// integer path nor floatReturnStmtWindow's float path attempts (both
/// read a straight-line-plus-one-if body only), reported BEFORE the
/// per-return walk runs so a loop-bearing function's refusal names the
/// loop itself rather than whatever construct happens to sit inside a
/// `return` the walk never reaches straight-line. cpp_level's own
/// `level()` (the accumulation `for (double sample : samples) { ... }`
/// building `total`) is exactly this shape.
std::optional<std::string> firstBlockingLoop(const clang::Stmt *Body) {
  std::vector<const clang::Stmt *> Frontier{Body};
  while (!Frontier.empty()) {
    const clang::Stmt *Current = Frontier.back();
    Frontier.pop_back();
    if (!Current)
      continue;
    if (clang::isa<clang::ForStmt>(Current) ||
        clang::isa<clang::CXXForRangeStmt>(Current) ||
        clang::isa<clang::WhileStmt>(Current) ||
        clang::isa<clang::DoStmt>(Current))
      return std::string("float-loop-not-built");
    if (clang::isa<clang::LambdaExpr>(Current))
      continue;
    for (const clang::Stmt *Child : Current->children())
      Frontier.push_back(Child);
  }
  return std::nullopt;
}

/// `Function`'s own derivable facts for a double/float RETURN type, or
/// std::nullopt (with `Blocked` naming the first construct that
/// stopped the derivation) when any position this exporter's float
/// scope covers does not read:
///   - any parameter whose type is not a fixed-width signed integer —
///     this exporter has no declared-type window for an unguarded
///     double/float parameter (see FloatFunctionFacts' own doc
///     comment), so a double/float (or any other non-integer)
///     parameter stops the whole function the same all-or-nothing way
///     the integer path's own entry rule does.
///   - a loop anywhere in the body (firstBlockingLoop) — reported
///     before any return is even read.
///   - no `return <expr>;` at all, or one that floatReturnStmtWindow
///     cannot derive (a call, an unbuilt arithmetic operator, an
///     operand whose own window does not resolve) — the same
///     all-or-nothing rule the integer path's SawUnreadableReturn
///     applies: a fact that covers only SOME of a function's own
///     return sites is not a fact about what the function returns.
std::optional<FloatFunctionFacts>
floatFunctionFactsOf(const clang::FunctionDecl &Function,
                      std::string &Blocked) {
  std::optional<std::string> Sort = floatReturnSort(Function.getReturnType());
  if (!Sort)
    return std::nullopt;

  if (!Function.hasBody())
    return std::nullopt;
  const auto *Body = clang::dyn_cast<clang::CompoundStmt>(Function.getBody());
  if (!Body)
    return std::nullopt;

  clang::ASTContext &Context = Function.getASTContext();

  FloatFunctionFacts Facts;
  Facts.Sort = *Sort;
  if (Function.parameters().empty())
    return std::nullopt;
  for (const clang::ParmVarDecl *Param : Function.parameters()) {
    std::optional<SignedWindow> Window =
        signedIntegerWindow(Context, Param->getType());
    if (!Window) {
      Blocked = "float-non-integer-parameter-not-built: " +
                Param->getType().getAsString();
      return std::nullopt;
    }
    Facts.EntryWindows.push_back(*Window);
  }

  if (std::optional<std::string> Loop = firstBlockingLoop(Body)) {
    Blocked = *Loop;
    return std::nullopt;
  }

  std::vector<const clang::ReturnStmt *> Returns;
  {
    std::vector<const clang::Stmt *> Frontier{Body};
    while (!Frontier.empty()) {
      const clang::Stmt *Current = Frontier.back();
      Frontier.pop_back();
      if (!Current)
        continue;
      if (const auto *Return = clang::dyn_cast<clang::ReturnStmt>(Current)) {
        Returns.push_back(Return);
        continue;
      }
      if (clang::isa<clang::LambdaExpr>(Current))
        continue;
      for (const clang::Stmt *Child : Current->children())
        Frontier.push_back(Child);
    }
  }
  if (Returns.empty()) {
    Blocked = "float-no-return-statement-not-built";
    return std::nullopt;
  }

  std::optional<FloatWindow> Joined;
  for (const clang::ReturnStmt *Return : Returns) {
    std::string ThisBlocked;
    std::optional<FloatWindow> Window =
        floatReturnStmtWindow(Context, *Body, *Return, ThisBlocked);
    if (!Window) {
      Blocked = ThisBlocked.empty() ? "float-operand-window-not-derived"
                                     : ThisBlocked;
      return std::nullopt;
    }
    Joined = Joined ? hull(*Joined, *Window) : *Window;
  }
  Facts.ReturnWindow = *Joined;
  return Facts;
}

/// One function's own `{"entry": [...], "return": {...}, "provenance":
/// {...}}` row — `fact-schema.md`'s per-function shape.
/// `stdoutPure` states `false` unconditionally: this unit runs no scan
/// of the function's own body for a stdout write (fact_export.rs's
/// `writes_nothing_to_stdout` counterpart is a stated remainder, not
/// this lane's), and a purity claim this exporter has not itself
/// checked must never cross as `true`.
llvm::json::Value functionRowJson(const clang::FunctionDecl &Function,
                                   const FunctionFacts &Facts) {
  llvm::json::Array Entry;
  size_t Index = 0;
  for (const clang::ParmVarDecl *Param : Function.parameters()) {
    Entry.push_back(entryRowJson(Param->getName(), Facts.EntryWindows[Index]));
    ++Index;
  }

  clang::ASTContext &Context = Function.getASTContext();
  unsigned Line =
      Context.getSourceManager().getSpellingLineNumber(Function.getLocation());
  std::string Said =
      ("the landed window readers derive this function's return as " +
       llvm::Twine(Facts.ReturnWindow.Lo) + " to " +
       llvm::Twine(Facts.ReturnWindow.Hi))
          .str();

  return llvm::json::Object{
      {"entry", std::move(Entry)},
      {"return", llvm::json::Object{{"cases", casesArrayJson(Facts.ReturnWindow)},
                                     {"stdoutPure", false}}},
      {"provenance", llvm::json::Object{{"line", static_cast<int64_t>(Line)},
                                         {"said", std::move(Said)}}},
  };
}

/// One double/float-returning function's own `{"entry": [...],
/// "return": {...}, "provenance": {...}}` row — the float-sort
/// restatement of functionRowJson above. `provenance.said` states the
/// derivation path (binary64 outward-rounded arithmetic over
/// literal/local/guarded-parameter operand windows), never a source
/// comment — the RULED provenance discipline the task's own
/// instruction names ("never source comments").
llvm::json::Value functionRowJson(const clang::FunctionDecl &Function,
                                   const FloatFunctionFacts &Facts) {
  llvm::json::Array Entry;
  size_t Index = 0;
  for (const clang::ParmVarDecl *Param : Function.parameters()) {
    Entry.push_back(entryRowJson(Param->getName(), Facts.EntryWindows[Index]));
    ++Index;
  }

  clang::ASTContext &Context = Function.getASTContext();
  unsigned Line =
      Context.getSourceManager().getSpellingLineNumber(Function.getLocation());
  std::string Said =
      "derived: literal/guard windows through binary64 outward-rounded "
      "members (" +
      std::to_string(Facts.ReturnWindow.Lo) + " to " +
      std::to_string(Facts.ReturnWindow.Hi) + ")";

  return llvm::json::Object{
      {"entry", std::move(Entry)},
      {"return", llvm::json::Object{{"cases", casesArrayJson(Facts.ReturnWindow)},
                                     {"stdoutPure", false}}},
      {"provenance", llvm::json::Object{{"line", static_cast<int64_t>(Line)},
                                         {"said", std::move(Said)}}},
  };
}

/// Finds `Calls` inside `Context` and every namespace it contains,
/// recursively — `cpp_level.cpp`'s own `level()` sits inside an
/// anonymous `namespace { ... }`, so a plain top-level
/// `TU->decls()` walk (which yields the NamespaceDecl itself, not
/// the functions inside it) would never reach it. Answers the first
/// match with a body and a name equal to `Calls`, in declaration
/// order.
const clang::FunctionDecl *findCalledFunction(const clang::DeclContext *Context,
                                               llvm::StringRef Calls) {
  for (const clang::Decl *D : Context->decls()) {
    if (const auto *Function = clang::dyn_cast<clang::FunctionDecl>(D)) {
      // getIdentifier() is null for a special member name (a
      // destructor/operator/conversion function's DeclarationName is
      // not a simple identifier) — NamedDecl::getName() asserts on
      // those. Calls is always a plain identifier the caller typed
      // (FactExportCalls), so a special-named function can never be
      // the one it names; the identifier guard declines that walk
      // step instead of crashing on it.
      if (Function->hasBody() && Function->getIdentifier() &&
          Function->getName() == Calls)
        return Function;
      continue;
    }
    if (const auto *Namespace = clang::dyn_cast<clang::NamespaceDecl>(D)) {
      if (const clang::FunctionDecl *Found =
              findCalledFunction(Namespace, Calls))
        return Found;
    }
  }
  return nullptr;
}

} // namespace

void exportFacts(
    const clang::TranslationUnitDecl *TU, llvm::StringRef Calls,
    llvm::StringRef OutputPath,
    const std::function<void(llvm::StringRef, llvm::StringRef)> &Report) {
  llvm::json::Object Functions;
  const clang::FunctionDecl *CalledFunction = nullptr;
  llvm::json::Value Row = nullptr;

  // findCalledFunction's own identifier guard means Function below is
  // always simple-identifier-named — the two ->getName() reads further
  // down (Report(...) and Functions[...]) rely on that invariant rather
  // than repeating the guard; a future caller passing an unmatched
  // FunctionDecl in here would need to add its own.
  if (const clang::FunctionDecl *Function = findCalledFunction(TU, Calls)) {
    if (std::optional<FunctionFacts> Facts = functionFactsOf(*Function)) {
      CalledFunction = Function;
      Row = functionRowJson(*Function, *Facts);
    } else {
      // The integer path found no fact. A double/float RETURN type is
      // the one shape this exporter now has a second reader for — try
      // it, and report the first construct that blocked it either way
      // (a determined float fact, or a named refusal) rather than
      // falling silent the way an unreadable-integer-return function
      // still does (no refusal reader exists for that shape; only the
      // float path is asked to name its own blocker here).
      if (floatReturnSort(Function->getReturnType())) {
        std::string Blocked;
        if (std::optional<FloatFunctionFacts> FloatFacts =
                floatFunctionFactsOf(*Function, Blocked)) {
          CalledFunction = Function;
          Row = functionRowJson(*Function, *FloatFacts);
        } else if (Report) {
          Report(Function->getName(),
                 Blocked.empty() ? "float-operand-window-not-derived"
                                  : Blocked);
        }
      }
    }
  }

  // Nothing is written when the one function `surface.calls` would
  // name has no derivable fact — an envelope naming a function absent
  // from its own `functions` object earns a decline from the consumer
  // rather than a fact it could use, so writing that envelope states
  // nothing true a caller could not already see by the missing file.
  if (!CalledFunction)
    return;

  Functions[CalledFunction->getName()] = std::move(Row);

  llvm::json::Object Artifact{
      {"refined", llvm::json::Object{{"kind", ArtifactKind}}},
      {"language", ArtifactLanguage},
      {"runtime", llvm::json::Object{{"band", RuntimeBand}}},
      {"surface", llvm::json::Object{{"kind", "stdin-json"},
                                      {"stdin", "json"},
                                      {"stdout", "json"},
                                      {"calls", Calls.str()}}},
      {"functions", std::move(Functions)},
  };

  std::error_code EC;
  llvm::raw_fd_ostream Out(OutputPath, EC, llvm::sys::fs::OF_Text);
  if (EC)
    return;
  Out << llvm::json::Value(std::move(Artifact));
  Out << "\n";
}

} // namespace clang::tidy::refined
