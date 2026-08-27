#include "ChronoInstant.h"
#include "DeclNames.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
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
  enum class Kind { NowCall, DurationCount, WeekdayEncoding } Kind;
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
      else if (isStdChronoInstanceCall(Method, "c_encoding"))
        Found_.push_back({MemberCall, Found::Kind::WeekdayEncoding});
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
    // The DISPATCH seam for this reader's own answer about Item. The
    // blocked arms below record their gate into this span; the
    // determined arms record their window through recordRefinedWindow,
    // as they already did.
    //
    // Opened per item rather than per function: without a span open,
    // declineSpan writes onto no span at all (DerivationTrace's own
    // current() never returns the root), so each of the three blocked
    // arms below recorded NOTHING and the trace carried no declined
    // span for a position this reader had in fact reported undetermined
    // — the blank leaf the harvester records as "the trace carries no
    // declined span". A reported undetermined always has a blocking
    // construct; the span is where it is written down.
    SpanScope Span("chrono-instant", Item.Expr);

    if (Item.Kind == Found::Kind::NowCall) {
      // [time.clock.system]p2/[time.clock.general]: `now()` reads the
      // live wall clock (or a live steady-clock tick) — no static
      // analysis pins a window to a value the running program has not
      // yet observed. This is not a construct the walk declines to
      // read; it is a construct whose determined answer IS "no window,
      // it is a live read" (the standard leaves the exact instant
      // completely unspecified beyond "represents wall clock time").
      Report(Item.Expr->getBeginLoc(),
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(), "clock-read-is-live",
                     Item.Expr, Item.Expr,
                     "no window — system_clock::now() and its sibling "
                     "clocks return a live wall/steady-clock instant no "
                     "static window can pin")));
      continue;
    }

    if (Item.Kind == Found::Kind::WeekdayEncoding) {
      // `weekday::c_encoding()` — [time.cal.wd] (specifications/cpp/
      // source/time.tex line 5100): "Returns: wd_", the exposition-only
      // `unsigned char wd_` the class stores (line 4914). The accessor
      // performs no transformation at all, so the value is exactly what
      // that member holds, and the window is that member's own storage
      // range.
      //
      // NOT [0, 6]. That interval is the WEEKDAY'S OWN `ok()` predicate
      // (line 5128: "Returns: wd_ <= 6"), which is a question asked
      // about a weekday, not an invariant every weekday satisfies: the
      // constructor (line 4968) initializes wd_ with `wd == 7 ? 0 : wd`
      // and clamps nothing, so `weekday{9}` holds 9 and its c_encoding()
      // returns 9. Reading [0, 6] here would claim a bound the standard
      // does not state, so the stored type's own range is what is read —
      // an ordinary `ok()` guard, or a switch over the encoding, then
      // narrows it exactly the way any other integer window narrows.
      std::optional<SignedWindow> ResultWindow = signedIntegerWindow(
          Function->getASTContext(), Item.Expr->getType());
      if (!ResultWindow) {
        Report(Item.Expr->getBeginLoc(),
               "undetermined: " +
                   projectedSentence(declineSpan(
                       Function->getASTContext(),
                       "chrono-weekday-encoding-rep-not-fixed-width",
                       Item.Expr, Item.Expr,
                       "no window — this weekday encoding's type is not a "
                       "fixed-width integer type this unit reads a window "
                       "for")));
        continue;
      }
      // The span this item opened closes ANSWERED, carrying the window
      // just recorded. Without this the determined arm returned with the
      // span still unmarked, and a span that is neither answered nor
      // declined-with-a-gate reads as a decline naming no construct at
      // all — which is what the trace showed at every c_encoding
      // position this arm in fact determined.
      Span.answered(declared_judgment::windowSpelling(*ResultWindow));
      recordRefinedWindow(Item.Expr->getSourceRange(), *ResultWindow,
                          Item.Expr->getType().getAsString());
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
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(),
                     "chrono-duration-rep-not-fixed-width", Item.Expr,
                     Item.Expr,
                     "no window — this duration's rep is not a fixed-width "
                     "signed integer type this unit reads a window for")));
      continue;
    }
    // The `.count()` arm closes its span ANSWERED for the same reason
    // the c_encoding arm above does: this reader read the construct and
    // states its window, so the span carries that window rather than
    // closing unmarked.
    Span.answered(declared_judgment::windowSpelling(*ResultWindow));
    recordRefinedWindow(Item.Expr->getSourceRange(), *ResultWindow,
                        Item.Expr->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
