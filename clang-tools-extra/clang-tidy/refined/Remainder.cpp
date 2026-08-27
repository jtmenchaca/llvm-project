#include "Remainder.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
#include "KernelSeam.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when Cond is `divisor == 0` or `0 == divisor` — GuardedDivide.cpp's
/// own isEqualsZeroGuard, restated here (that function stays file-local
/// to GuardedDivide.cpp, so this unit reads the same shape directly
/// rather than exposing a shared symbol for four lines of logic).
bool isEqualsZeroGuard(const clang::Expr *Cond,
                       const clang::ParmVarDecl *Divisor) {
  const auto *Bin =
      clang::dyn_cast<clang::BinaryOperator>(Cond->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_EQ)
    return false;
  const clang::Expr *LHS = Bin->getLHS()->IgnoreParenImpCasts();
  const clang::Expr *RHS = Bin->getRHS()->IgnoreParenImpCasts();
  auto isZeroLiteral = [](const clang::Expr *E) {
    if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(E))
      return IL->getValue() == 0;
    return false;
  };
  if (signedParam(LHS) == Divisor && isZeroLiteral(RHS))
    return true;
  if (signedParam(RHS) == Divisor && isZeroLiteral(LHS))
    return true;
  return false;
}

bool thenAlwaysReturns(const clang::Stmt *Then) {
  if (clang::isa<clang::ReturnStmt>(Then))
    return true;
  if (const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Then))
    return Compound->size() == 1 &&
           clang::isa<clang::ReturnStmt>(*Compound->body_begin());
  return false;
}

/// GuardedDivide.cpp's hasDominatingZeroGuard, restated for this unit's
/// own Body/Site pair — same early-return `if (divisor == 0) { return
/// ...; }` shape, same "statements preceding Site inside Body's own
/// top-level compound" search.
bool hasDominatingZeroGuard(const clang::CompoundStmt *Body,
                            const clang::Expr *Site,
                            const clang::ParmVarDecl *Divisor) {
  for (const clang::Stmt *S : Body->body()) {
    if (S == Site ||
        S->getSourceRange().fullyContains(Site->getSourceRange()))
      return false;
    const auto *If = clang::dyn_cast<clang::IfStmt>(S);
    if (!If || If->getElse())
      continue;
    if (isEqualsZeroGuard(If->getCond(), Divisor) &&
        thenAlwaysReturns(If->getThen()))
      return true;
  }
  return false;
}

const char *const ZeroSetWire =
    R"({"forms":[{"form":"oneOf","w":[{"num":0,"exp":0}]}]})";

/// One collected remainder site: the BinaryOperator itself, its
/// divisor and dividend ParmVarDecls (both required — an unrecognized
/// dividend still collects the site so the report loop can name the
/// dividend-window gap specifically, rather than silently skipping
/// it), the divisor's own type window, and every `if` condition whose
/// THEN-branch encloses the site (read the same way GuardedDivide.cpp's
/// DivisionCollector::Found::EnclosingConditions is).
struct RemainderSite {
  const clang::BinaryOperator *Site;
  const clang::ParmVarDecl *Divisor;
  SignedWindow DivisorWindow;
  std::optional<SignedWindow> DividendWindow;
  std::vector<const clang::Expr *> EnclosingConditions;
};

class RemainderCollector
    : public clang::RecursiveASTVisitor<RemainderCollector> {
public:
  RemainderCollector(clang::ASTContext &Context,
                     const clang::CompoundStmt &Body)
      : Context(Context), Body(Body) {}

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

  bool VisitBinaryOperator(clang::BinaryOperator *BO) {
    if (BO->getOpcode() != clang::BO_Rem)
      return true;
    const clang::ParmVarDecl *Divisor = signedParam(BO->getRHS());
    if (!Divisor)
      return true;
    std::optional<SignedWindow> DivisorWindow =
        signedIntegerWindow(Context, Divisor->getType());
    if (!DivisorWindow)
      return true;

    // The dividend's own window, read the same guard-aware way the
    // divisor's DECLARED-type window is read above (the divisor's
    // GUARD-narrowed window is applied separately below, at report
    // time, once the zero-exclusion premise is confirmed) —
    // guardedParamWindowAtUse consults any dominating guard on the
    // dividend itself, narrower than its full declared-type window
    // whenever such a guard exists.
    std::optional<SignedWindow> DividendWindow;
    if (const clang::ParmVarDecl *Dividend = signedParam(BO->getLHS()))
      DividendWindow =
          guardedParamWindowAtUse(*Dividend, Body, BO->getLHS()->getExprLoc());

    Sites.push_back({BO, Divisor, *DivisorWindow, DividendWindow,
                     ActiveConditions});
    return true;
  }

  std::vector<RemainderSite> Sites;

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt &Body;
  std::vector<const clang::Expr *> ActiveConditions;
};

/// The remainder's own result window given the dividend's window N and
/// the (already zero-excluded) divisor's window D — [expr.mul]'s two
/// facts folded together: |a%b| is always strictly less than |b|
/// (truncation toward zero leaves a fractional part smaller than one
/// whole divisor), and a%b shares the SIGN OF THE DIVIDEND a whenever
/// the remainder is nonzero. The divisor's own magnitude varies across
/// D, so the bound this takes is the loosest one sound for every
/// divisor value in D: MaxAbsDivisor = max(|D.Lo|, |D.Hi|) (D excludes
/// 0, so both endpoints are meaningful magnitudes), giving the
/// magnitude enclosure (-MaxAbsDivisor, MaxAbsDivisor) — read as the
/// closed integer window [-(MaxAbsDivisor-1), MaxAbsDivisor-1] (the
/// modulus MaxAbsDivisor itself is never reached by a strict
/// inequality over integers). That magnitude enclosure is then
/// intersected with the sign-of-dividend constraint: when N is
/// entirely nonnegative (N.Lo >= 0), the remainder is entirely
/// nonnegative too, so the lower bound rises to 0; when N is entirely
/// nonpositive (N.Hi <= 0), the upper bound falls to 0; a dividend
/// window straddling zero admits both signs, so no further narrowing
/// is sound beyond the magnitude bound itself.
SignedWindow derivedRemainderWindow(const SignedWindow &N,
                                    const SignedWindow &D) {
  int64_t MaxAbsDivisor =
      std::max(std::abs(D.Lo), std::abs(D.Hi));
  int64_t Lo = -(MaxAbsDivisor - 1);
  int64_t Hi = MaxAbsDivisor - 1;
  if (N.Lo >= 0)
    Lo = 0;
  if (N.Hi <= 0)
    Hi = 0;
  return SignedWindow{Lo, Hi};
}

} // namespace

void checkRemainders(
    const clang::FunctionDecl *Function, KernelSeam *Seam,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  if (!Body)
    return;

  RemainderCollector Collector(Function->getASTContext(), *Body);
  Collector.TraverseStmt(Function->getBody());

  for (const RemainderSite &Found : Collector.Sites) {
    // The DISPATCH seam for this reader's own answer about Found,
    // mirroring GuardedDivide.cpp's checkGuardedDivides: opened per
    // remainder site rather than per function, since without a span
    // open declineSpan writes onto no span at all — the two
    // division-by-a-window-admitting-zero Reports below then reported
    // an undetermined whose trace carried no declined span, a reported
    // undetermined always naming a blocking construct that this span
    // is where it gets written down.
    SpanScope Span("remainder", Found.Site);
    clang::SourceLocation Loc = Found.Site->getBeginLoc();

    // The same two-path zero-exclusion GuardedDivide.cpp reads: an
    // enclosing comparison guard narrows the divisor's window
    // directly, or a dominating `if (divisor == 0) { return ...; }`
    // early-return excludes exactly {0} from the divisor's full type
    // window. [expr.mul] states the identical zero-divisor premise for
    // `%` as for `/`, so a remainder site with neither path found is
    // undetermined for the SAME reason GuardedDivide.cpp already names.
    SignedWindow Narrowed = Found.DivisorWindow;
    bool NarrowedByEnclosure = false;
    for (const clang::Expr *Cond : Found.EnclosingConditions) {
      if (narrowWindowByCondition(Cond, Found.Divisor, Narrowed))
        NarrowedByEnclosure = true;
    }
    bool Guarded =
        hasDominatingZeroGuard(Body, Found.Site, Found.Divisor);
    if (!Guarded && !NarrowedByEnclosure) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(),
                     "division-by-a-window-admitting-zero", Found.Site,
                     Found.Site->getRHS(),
                     "no dominating guard excludes 0 from the divisor's "
                     "window")));
      continue;
    }

    SignedWindow ZeroExcludedDivisorWindow;
    if (NarrowedByEnclosure) {
      // A comparison guard's own bounds may or may not already exclude
      // 0 outright (`divisor >= 1` does; `divisor >= -5 && divisor <=
      // 5` does not) — the disjointness question below is what
      // actually confirms it either way, mirroring GuardedDivide.cpp's
      // own posture of asking rather than assuming.
      ZeroExcludedDivisorWindow = Narrowed;
    } else {
      ZeroExcludedDivisorWindow =
          SignedWindow{Found.DivisorWindow.Lo, Found.DivisorWindow.Hi};
    }

    if (!Seam || !Seam->IsLive()) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "division axis's definedness premise could not be asked)");
      continue;
    }

    std::string DivisorWire =
        NarrowedByEnclosure
            ? (Guarded ? windowMinusOneOfWire(Narrowed.Lo, Narrowed.Hi, {0})
                       : windowWire(Narrowed.Lo, Narrowed.Hi))
            : windowMinusOneOfWire(Found.DivisorWindow.Lo,
                                   Found.DivisorWindow.Hi, {0});
    std::optional<std::string> Answer =
        Seam->Ask2("kernel_scalar_disjoint", DivisorWire, ZeroSetWire);
    if (!Answer) {
      Report(Loc, "undetermined: the kernel seam did not answer (the "
                  "disjointness question returned nothing)");
      continue;
    }
    if (Answer->find(R"("disjoint":true)") == std::string::npos) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Function->getASTContext(),
                     "division-by-a-window-admitting-zero", Found.Site,
                     Found.Site->getRHS(),
                     "the kernel did not confirm the guarded window "
                     "excludes 0")));
      continue;
    }

    // Zero-exclusion confirmed. The dividend's own window is the
    // remaining premise: only a bare fixed-width signed integer
    // ParmVarDecl dividend is read today (signedParam, the same
    // operand shape GuardedDivide.cpp/SignedOverflow.cpp already
    // recognize) — anything else (a local variable, a call result, a
    // compound expression) is not yet a shape this unit's dividend
    // reader attempts.
    if (!Found.DividendWindow) {
      Report(Loc, "undetermined: remainder-dividend-window-not-derived "
                  "(the dividend is not a recognized fixed-width signed "
                  "integer parameter)");
      continue;
    }

    SignedWindow Derived =
        derivedRemainderWindow(*Found.DividendWindow, ZeroExcludedDivisorWindow);
    Span.answered(declared_judgment::windowSpelling(Derived));
    recordRefinedWindow(Found.Site->getSourceRange(), Derived,
                        Found.Site->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
