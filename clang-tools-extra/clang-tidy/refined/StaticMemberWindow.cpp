#include "StaticMemberWindow.h"
#include "DeclaredJudgment/Diagnose.h"
#include "DerivationTrace.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// Collects a static data member REFERENCE only when its own declared
/// type is a fixed-width signed integer — decided at COLLECTION time,
/// not as a later refusal. Corpus-measured fix: a non-integer static
/// member (a std::string, a float, a class type, ...) is OUTSIDE this
/// unit's own recognized shapes entirely, the same "not this unit's
/// construct at all, so no site is recorded" posture NullDereference
/// .cpp's own this-rooted exclusion and CallResultWindow.cpp's own
/// consumption/system-header gates both take — it is never a refusal
/// this unit owes a name for, since no judgment about a non-integer
/// static member's own VALUE was ever this unit's to make.
class StaticMemberCollector
    : public clang::RecursiveASTVisitor<StaticMemberCollector> {
public:
  explicit StaticMemberCollector(clang::ASTContext &Context)
      : Context(Context) {}

  bool VisitDeclRefExpr(clang::DeclRefExpr *Ref) {
    const auto *Var = clang::dyn_cast<clang::VarDecl>(Ref->getDecl());
    if (!Var || !Var->isStaticDataMember())
      return true;
    if (!signedIntegerWindow(Context, Var->getType()))
      return true;
    Refs.push_back(Ref);
    return true;
  }

  std::vector<clang::DeclRefExpr *> Refs;

private:
  clang::ASTContext &Context;
};

} // namespace

void checkStaticMemberWindows(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;
  clang::ASTContext &Context = Function->getASTContext();

  StaticMemberCollector Collector(Context);
  Collector.TraverseStmt(const_cast<clang::Stmt *>(Function->getBody()));

  for (const clang::DeclRefExpr *Ref : Collector.Refs) {
    // The DISPATCH seam for this reader's own answer about Ref,
    // mirroring ChronoInstant.cpp's checkChronoInstants: opened per
    // reference rather than per function, since without a span open
    // declineSpan writes onto no span at all — the Report below then
    // reported an undetermined whose trace carried no declined span, a
    // reported undetermined always naming a blocking construct that
    // this span is where it gets written down.
    SpanScope Span("static-member-window", Ref);

    const auto *Var = clang::cast<clang::VarDecl>(Ref->getDecl());
    clang::SourceLocation Loc = Ref->getLocation();

    const clang::Expr *Init = Var->getAnyInitializer();
    std::optional<int64_t> Literal =
        Init ? integerLiteralValue(Init) : std::nullopt;
    if (!Literal) {
      Report(Loc,
             "undetermined: " +
                 projectedSentence(declineSpan(
                     Context, "static-member-initializer-not-derived", Ref,
                     Ref,
                     "no integer-literal initializer was found for this "
                     "member across its declaration/definition")));
      continue;
    }

    Span.answered(declared_judgment::windowSpelling(
        SignedWindow{*Literal, *Literal}));
    recordRefinedWindow(Ref->getSourceRange(), SignedWindow{*Literal, *Literal},
                        Var->getType().getAsString());
  }
}

} // namespace clang::tidy::refined
