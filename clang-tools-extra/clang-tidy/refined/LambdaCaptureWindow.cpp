#include "LambdaCaptureWindow.h"
#include "DerivationTrace.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/TemplateBase.h"
#include "clang/AST/Type.h"
#include "clang/Basic/Lambda.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <optional>

namespace clang::tidy::refined {

namespace {

/// True when Body (the lambda's own closure body) contains a plain `=`
/// or compound assignment whose LHS names Var — the SAME
/// mentionsCompoundAssignmentOn shape CompoundAssignmentWindow.cpp
/// already reads for a straight-line local, generalized here to plain
/// assignment too (a by-reference capture can be reassigned outright,
/// not only compound-assigned).
bool isMutatedInBody(const clang::VarDecl &Var, const clang::Stmt *Body) {
  class MutationFinder : public clang::RecursiveASTVisitor<MutationFinder> {
  public:
    explicit MutationFinder(const clang::VarDecl &Var) : Var(Var) {}

    bool VisitBinaryOperator(clang::BinaryOperator *BO) {
      if (BO->getOpcode() != clang::BO_Assign)
        return true;
      checkLHS(BO->getLHS());
      return true;
    }

    bool VisitCompoundAssignOperator(clang::CompoundAssignOperator *CAO) {
      checkLHS(CAO->getLHS());
      return true;
    }

    bool VisitUnaryOperator(clang::UnaryOperator *UO) {
      if (UO->getOpcode() == clang::UO_PreInc ||
          UO->getOpcode() == clang::UO_PreDec ||
          UO->getOpcode() == clang::UO_PostInc ||
          UO->getOpcode() == clang::UO_PostDec)
        checkLHS(UO->getSubExpr());
      return true;
    }

    const clang::VarDecl &Var;
    bool Found = false;

  private:
    void checkLHS(const clang::Expr *LHS) {
      const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(
          LHS->IgnoreParenImpCasts());
      if (Ref && Ref->getDecl() == &Var)
        Found = true;
    }
  };
  MutationFinder Finder(Var);
  Finder.TraverseStmt(const_cast<clang::Stmt *>(Body));
  return Finder.Found;
}

/// True when Type names std::thread ([thread.thread.class]) — the
/// canonical form clang's own QualType::getAsString spells for the
/// class template specialization, read directly rather than through a
/// record-decl qualified-name walk since std::thread is not a
/// template itself (a concrete class, [thread.threads]).
bool isStdThreadType(clang::QualType Type) {
  return Type.getCanonicalType().getAsString() == "class std::thread" ||
         Type.getCanonicalType().getAsString() == "std::thread";
}

/// True when Statement is (or, for a CompoundStmt, CONTAINS at its own
/// top level) a `std::lock_guard<...>`/`std::unique_lock<...>` local
/// declaration — [thread.lock.guard]'s own RAII shape: the guard's
/// constructor blocks until the mutex is acquired and its destructor
/// releases it at the enclosing scope's own close, so every statement
/// TEXTUALLY AFTER such a declaration in the SAME compound statement
/// runs under the lock. Reads the guard's own class template name off
/// its declared type's own template specialization, not a hardcoded
/// mutex-argument match (any mutex, matching [thread.lock.guard]'s own
/// genericity).
bool isLockGuardDecl(const clang::Decl *D) {
  const auto *Var = clang::dyn_cast<clang::VarDecl>(D);
  if (!Var)
    return false;
  const auto *Record = Var->getType()->getAsCXXRecordDecl();
  if (!Record)
    return false;
  llvm::StringRef Name = Record->getName();
  return Name == "lock_guard" || Name == "unique_lock";
}

/// True when EVERY mutating statement inside Body that touches Var is
/// TEXTUALLY PRECEDED, in the SAME top-level compound-statement scope,
/// by a lock_guard/unique_lock declaration (isLockGuardDecl) — the
/// lambda body's own straight-line shape every fixture here uses (a
/// `{ std::lock_guard<std::mutex> guard(m); counter += 1; }` closure
/// body, [thread.lock.guard]'s own scope-bound acquisition). Declines
/// (false) the moment a mutating statement is found with NO preceding
/// lock_guard in its own enclosing compound statement — a narrower
/// test than "every mutation is inside SOME lock somewhere" would be,
/// but exactly the shape this unit's own fixtures spell, mirroring
/// this file's other members' own "the nearest existing shape, not a
/// general dominance computation" cut.
bool isMutationLockGuarded(const clang::VarDecl &Var, const clang::Stmt *Body) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body);
  if (!Compound)
    return false;
  bool SawLockGuard = false;
  for (const clang::Stmt *S : Compound->body()) {
    if (const auto *DS = clang::dyn_cast<clang::DeclStmt>(S)) {
      for (const clang::Decl *D : DS->decls()) {
        if (isLockGuardDecl(D))
          SawLockGuard = true;
      }
      continue;
    }
    if (isMutatedInBody(Var, S) && !SawLockGuard)
      return false;
  }
  return SawLockGuard;
}

/// One RecursiveASTVisitor over the enclosing function's own body,
/// reading every LambdaExpr's own capture list. Carries the enclosing
/// function's ASTContext/CompoundStmt body so a by-value/read-only-
/// by-reference capture's own window can be read through
/// localVarWindowAtUse at the CAPTURE'S OWN LOCATION — the same
/// Context/Body pair AggregateMemberShape.cpp's own AggregateCollector
/// already carries for the identical reason. Also tracks whether the
/// CURRENT LambdaExpr sits inside a std::thread construction
/// (InsideStdThreadConstruction, toggled by the two Traverse overrides
/// below) — a by-reference capture mutated OUTSIDE any std::thread
/// runs in the SAME thread as its own enclosing scope, so no
/// concurrent write can interleave with it ([intro.multithread]'s own
/// happens-before is trivial for single-threaded code); one mutated
/// INSIDE a std::thread's own closure needs the lock_guard check
/// below instead, since a genuinely unsynchronized mutation there is a
/// data race this unit must NOT paper over with a derived window
/// ([intro.races]: UB gives no window at all, not even the declared
/// type's own range).
class LambdaCaptureCollector
    : public clang::RecursiveASTVisitor<LambdaCaptureCollector> {
public:
  LambdaCaptureCollector(
      clang::ASTContext &Context, const clang::CompoundStmt *EnclosingBody,
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Context(Context), EnclosingBody(EnclosingBody), Report(Report) {}

  /// std::thread's own direct construction (`std::thread t1([&x]() {
  /// ... });`) — a CXXConstructExpr whose constructed type is
  /// std::thread, with the lambda among its arguments.
  bool TraverseCXXConstructExpr(clang::CXXConstructExpr *Construct) {
    bool IsThread = isStdThreadType(Construct->getType());
    if (IsThread)
      ThreadDepth++;
    bool Continue =
        clang::RecursiveASTVisitor<LambdaCaptureCollector>::
            TraverseCXXConstructExpr(Construct);
    if (IsThread)
      ThreadDepth--;
    return Continue;
  }

  /// `threads.emplace_back([&counter]() { ... });` on a
  /// std::vector<std::thread> — emplace_back's own template
  /// instantiation constructs a std::thread from its arguments
  /// in-place ([vector.modifiers]), so the CALL's own receiver type
  /// (the vector's element_type) is read directly rather than waiting
  /// for the in-place CXXConstructExpr the template instantiation
  /// buries — a MemberCallExpr on a vector<thread> naming
  /// emplace_back/push_back is std::thread construction from this
  /// unit's own point of view regardless of the template's own
  /// internal AST shape.
  bool TraverseCXXMemberCallExpr(clang::CXXMemberCallExpr *Call) {
    bool IsThreadEmplace = false;
    if (const clang::CXXMethodDecl *Method = Call->getMethodDecl()) {
      // getIdentifier() is null for a special member name (a
      // destructor/operator/conversion function's DeclarationName is
      // not a simple identifier) — NamedDecl::getName() asserts on
      // those, so the identifier is checked first and a special-named
      // method simply never matches emplace_back/push_back, the same
      // way it is never one of those names in source.
      if (Method->getIdentifier() &&
          (Method->getName() == "emplace_back" ||
           Method->getName() == "push_back")) {
        if (const clang::Expr *Receiver = Call->getImplicitObjectArgument()) {
          clang::QualType RecvType = Receiver->getType().getCanonicalType();
          if (RecvType->getAsCXXRecordDecl() &&
              RecvType->getAsCXXRecordDecl()->getName() == "vector") {
            if (const auto *Spec =
                    clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(
                        RecvType->getAsCXXRecordDecl())) {
              if (Spec->getTemplateArgs().size() > 0 &&
                  Spec->getTemplateArgs()[0].getKind() ==
                      clang::TemplateArgument::Type &&
                  isStdThreadType(Spec->getTemplateArgs()[0].getAsType()))
                IsThreadEmplace = true;
            }
          }
        }
      }
    }
    if (IsThreadEmplace)
      ThreadDepth++;
    bool Continue =
        clang::RecursiveASTVisitor<LambdaCaptureCollector>::
            TraverseCXXMemberCallExpr(Call);
    if (IsThreadEmplace)
      ThreadDepth--;
    return Continue;
  }

  bool VisitLambdaExpr(clang::LambdaExpr *Lambda) {
    bool InsideStdThreadConstruction = ThreadDepth > 0;
    for (const clang::LambdaCapture &Capture : Lambda->captures()) {
      if (!Capture.capturesVariable())
        continue; // `this`/`*this`/a VLA type — not this unit's scope

      const auto *Var =
          clang::dyn_cast<clang::VarDecl>(Capture.getCapturedVar());
      if (!Var || !Var->isLocalVarDecl())
        continue;

      // The DISPATCH seam for this reader's own answer about this
      // capture, mirroring ChronoInstant.cpp's checkChronoInstants:
      // opened per capture rather than per function, since without a
      // span open declineSpan writes onto no span at all — the Report
      // below then reported an undetermined whose trace carried no
      // declined span, a reported undetermined always naming a
      // blocking construct that this span is where it gets written
      // down.
      SpanScope Span("lambda-capture-window", Lambda);

      if (Capture.getCaptureKind() == clang::LCK_ByRef &&
          isMutatedInBody(*Var, Lambda->getBody())) {
        // The mutated-by-reference construct this file's own header
        // names — normally an unconditional refusal, DERIVED instead
        // when the mutation is provably free of a concurrent write
        // interleaving it: either the lambda never runs on a SEPARATE
        // thread at all (InsideStdThreadConstruction is false — the
        // SAME thread that captured the reference is the only thread
        // that ever touches it, so no [intro.races] question arises),
        // or every mutating statement inside its body is
        // lock_guard/unique_lock-scoped (isMutationLockGuarded —
        // [thread.lock.guard]'s own mutual exclusion serializes every
        // thread's own mutation, giving the SAME single-writer-at-a-
        // time guarantee). The derived window is the captured local's
        // own DECLARED-TYPE range — sound regardless of exactly which
        // value the (now provably race-free) accumulation lands on,
        // the same declared-type fallback bodilessDeclaredReturnWindow
        // already uses for an under-derivable-but-in-range result.
        // Anything else (a by-ref capture mutated inside a
        // std::thread's own closure with NO lock_guard covering it —
        // E5.literal/E5.operator's own unsynchronized race) keeps the
        // unconditional refusal below: [intro.races]'s own data-race
        // clause states such a program has UNDEFINED behavior, which
        // gives no window AT ALL, not even the declared type's own
        // range — recording one there would be unsound, not merely
        // imprecise.
        bool RaceFree = !InsideStdThreadConstruction ||
                        isMutationLockGuarded(*Var, Lambda->getBody());
        if (RaceFree) {
          std::optional<SignedWindow> Declared =
              signedIntegerWindow(Context, Var->getType());
          if (Declared) {
            Span.answered(Var->getType().getAsString());
            recordRefinedWindow(
                clang::SourceRange(Capture.getLocation(), Capture.getLocation()),
                *Declared, Var->getType().getAsString());
            continue;
          }
        }
        Report(Capture.getLocation(),
               "undetermined: " +
                   projectedSentence(declineSpan(
                       Context, "lambda-byref-capture-mutated-not-derived",
                       Lambda, Lambda,
                       Var->getName().str() +
                           " is captured by reference and reassigned "
                           "inside the closure's own body")));
        continue;
      }

      // By-value, or an unmutated by-reference capture — both read
      // through the SAME straight-line window at the capture's own
      // location, since neither one's value can differ from that
      // window by the time the closure's body runs (a copy is frozen
      // at capture time; an unmutated reference never changes).
      if (!EnclosingBody)
        continue;
      std::optional<SignedWindow> Window = localVarWindowAtUse(
          Context, *EnclosingBody, *Var, Capture.getLocation());
      if (!Window)
        continue; // localVarWindowAtUse's own decline — not a site this unit reports

      Span.answered(Var->getType().getAsString());
      recordRefinedWindow(
          clang::SourceRange(Capture.getLocation(), Capture.getLocation()),
          *Window, Var->getType().getAsString());
    }
    return true;
  }

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt *EnclosingBody;
  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
  int ThreadDepth = 0;
};

} // namespace

void checkLambdaCaptureWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  const auto *Body =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  LambdaCaptureCollector Collector(Function->getASTContext(), Body, Report);
  Collector.TraverseStmt(Function->getBody());
}

} // namespace clang::tidy::refined
