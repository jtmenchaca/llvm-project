//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "ChronoInstant.h"
#include "DeclNames.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when Method is a static member function named MethodName on a
/// class named ClassName inside namespace std::chrono — the shape
/// `std::chrono::system_clock::now()`'s CalleeDecl carries. Namespace
/// membership is checked the same way stdStringElementSort
/// (StringIndexBounds.cpp) checks `isInStdNamespace()`, extended one
/// level to `chrono` (there is no `isInStdChronoNamespace()`
/// convenience on Decl, so this walks the enclosing DeclContext chain
/// directly: chrono's own namespace, nested inside std's).
bool isStdChronoStaticCall(const clang::FunctionDecl *Method,
                            llvm::StringRef ClassName,
                            llvm::StringRef MethodName) {
  if (!Method || simpleName(Method) != MethodName || !Method->isStatic())
    return false;
  const auto *Record = clang::dyn_cast<clang::CXXRecordDecl>(
      Method->getDeclContext());
  if (!Record || Record->getName() != ClassName)
    return false;
  const auto *ChronoNs =
      clang::dyn_cast<clang::NamespaceDecl>(Record->getDeclContext());
  if (!ChronoNs || ChronoNs->getName() != "chrono")
    return false;
  const auto *StdNs =
      clang::dyn_cast<clang::NamespaceDecl>(ChronoNs->getDeclContext());
  return StdNs && StdNs->isStdNamespace();
}

/// True when Method is `duration<Rep,Period>::count()` — the one
/// chrono member call whose OWN RETURN TYPE (not its receiver's
/// runtime value) is a window this unit reads, independent of which
/// clock or duration produced the receiver.
/// `time_point<Clock,Duration>::time_since_epoch()` is deliberately
/// NOT read the same way: its return type is `duration<Rep,Period>`
/// itself, a class type, not the fixed-width scalar count() unwraps
/// it to — reading it here would try signedIntegerWindow on a
/// non-integer type and always report the not-fixed-width remainder,
/// so a `x.time_since_epoch().count()` chain is read at its OWN
/// `count()` call site only, the same "read the site the fact is
/// actually about" discipline the rest of this unit takes. Lives in
/// namespace std::chrono the same way isStdChronoStaticCall's callees
/// do, but is a non-static instance method, so the recognition is a
/// separate (simpler) shape: name plus enclosing-namespace check
/// only, no class-name pin (duration is one template, not several
/// classes sharing the name the way system_clock/steady_clock would).
bool isStdChronoInstanceCall(const clang::CXXMethodDecl *Method,
                              llvm::StringRef MethodName) {
  if (!Method || simpleName(Method) != MethodName || Method->isStatic())
    return false;
  const auto *ChronoNs = clang::dyn_cast<clang::NamespaceDecl>(
      Method->getDeclContext()->getEnclosingNamespaceContext());
  // getEnclosingNamespaceContext on a CXXMethodDecl whose DeclContext
  // is the class itself returns the class's own enclosing namespace,
  // skipping the class — exactly the `chrono` namespace for a chrono
  // library type, without needing a separate CXXRecordDecl step the
  // way the static-call check above takes (that check pins ONE named
  // class; this one accepts every chrono class exposing the method).
  if (!ChronoNs || ChronoNs->getName() != "chrono")
    return false;
  const auto *StdNs =
      clang::dyn_cast<clang::NamespaceDecl>(ChronoNs->getDeclContext());
  return StdNs && StdNs->isStdNamespace();
}

struct Found {
  const clang::Expr *Expr;
  enum class Kind { NowCall, DurationCount } Kind;
};

class ChronoInstantCollector
    : public clang::RecursiveASTVisitor<ChronoInstantCollector> {
public:
  bool VisitCallExpr(clang::CallExpr *Call) {
    // `system_clock::now()` / `steady_clock::now()` / any chrono
    // clock's `now()` — a static call, so getCalleeDecl resolves to
    // the FunctionDecl directly, no CXXMemberCallExpr/implicit-object
    // machinery involved.
    if (const auto *Callee =
            clang::dyn_cast_or_null<clang::FunctionDecl>(
                Call->getCalleeDecl())) {
      if (isStdChronoStaticCall(Callee, "system_clock", "now") ||
          isStdChronoStaticCall(Callee, "steady_clock", "now") ||
          isStdChronoStaticCall(Callee, "utc_clock", "now") ||
          isStdChronoStaticCall(Callee, "high_resolution_clock", "now")) {
        Found_.push_back({Call, Found::Kind::NowCall});
        return true;
      }
    }

    if (const auto *MemberCall =
            clang::dyn_cast<clang::CXXMemberCallExpr>(Call)) {
      const clang::CXXMethodDecl *Method = MemberCall->getMethodDecl();
      if (isStdChronoInstanceCall(Method, "count"))
        Found_.push_back({MemberCall, Found::Kind::DurationCount});
    }
    return true;
  }

  std::vector<Found> Found_;
};

} // namespace

void checkChronoInstants(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  ChronoInstantCollector Collector;
  Collector.TraverseStmt(Function->getBody());

  for (const Found &Item : Collector.Found_) {
    if (Item.Kind == Found::Kind::NowCall) {
      // [time.clock.system]p2/[time.clock.general]: `now()` reads the
      // live wall clock (or a live steady-clock tick) — no static
      // analysis pins a window to a value the running program has not
      // yet observed. This is not a construct the walk declines to
      // read; it is a construct whose determined answer IS "no window,
      // it is a live read" (the standard leaves the exact instant
      // completely unspecified beyond "represents wall clock time").
      Report(Item.Expr->getBeginLoc(),
             "undetermined: clock-read-is-live (system_clock::now() and "
             "its sibling clocks return a live wall/steady-clock "
             "instant no static window can pin)");
      continue;
    }

    // `.count()`: [time.duration.observer]p1 returns exactly
    // `\exposid{rep_}` — a plain accessor with no transformation, so
    // the call expression's own static return type IS the window,
    // read the same way SignedOverflow.cpp reads any other
    // expression's declared type. [time.syn]p1's synopsis pins
    // `days`' rep to "a signed integer type of at least 25 bits" —
    // whichever concrete fixed-width type the standard library
    // actually aliases it to, signedIntegerWindow reads it off
    // ASTContext::getIntWidth the same way it reads int32_t elsewhere.
    std::optional<SignedWindow> ResultWindow =
        signedIntegerWindow(Function->getASTContext(), Item.Expr->getType());
    if (!ResultWindow) {
      // A non-fixed-width or non-integer rep (a floating-point
      // duration's count(), e.g.) is outside this unit's determined
      // floor — named, not silently passed through.
      Report(Item.Expr->getBeginLoc(),
             "undetermined: chrono-duration-rep-not-fixed-width (this "
             "duration's rep is not a fixed-width signed integer type "
             "this unit reads a window for)");
      continue;
    }
    recordRefinedWindow(Item.Expr->getSourceRange(), *ResultWindow,
                        Item.Expr->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
