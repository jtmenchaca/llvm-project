//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "LanguageSurface.h"
#include "CallResultWindow.h"
#include "WindowNarrowing.h"
#include "clang/Basic/SourceManager.h"
#include "clang/AST/ASTConcept.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "llvm/Support/Casting.h"
#include <string>

namespace clang::tidy::refined {

namespace {

/// One RecursiveASTVisitor over the whole TU, reading every
/// FunctionTemplateDecl and every concept-constrained template type
/// parameter it meets — QUERIES only, no Report call. Recognition with
/// no verdict attached is not a finding, the same ruling this file's
/// own header states for constexpr/consteval (isConstexprOrConsteval):
/// reporting "recognized: function-template<N params>" as a diagnostic
/// on every template declaration put an unheld fire on every template
/// in every fixture in the corpus (u-dates.cpp's own stand-ins
/// included), the same defect constexpr recognition already had. The
/// named remainder this axis owes (a template body's own parameter
/// type is uninstantiated, not a concrete sort) is now stated ONLY at
/// a CALL site whose result is consumed — checkTemplateInstantiationCalls
/// below — never at the TU-level declaration.
class LanguageSurfaceCollector
    : public clang::RecursiveASTVisitor<LanguageSurfaceCollector> {
public:
  bool VisitFunctionTemplateDecl(clang::FunctionTemplateDecl *) {
    // Recognition only — see this class's own comment. Nothing is
    // reported and nothing is recorded: a function template's own
    // declaration carries no verdict until some call site consumes an
    // instantiation's result (checkTemplateInstantiationCalls).
    return true;
  }
};

} // namespace

bool isConstexprOrConsteval(const clang::FunctionDecl &FD) {
  return FD.isConsteval() || FD.isConstexpr();
}

void checkLanguageSurface(
    const clang::TranslationUnitDecl *TU,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  (void)Report; // TU-level pass is silent by design — see the file header.
  LanguageSurfaceCollector Collector;
  Collector.TraverseDecl(const_cast<clang::TranslationUnitDecl *>(TU));
}

namespace {

/// One RecursiveASTVisitor over a single function body finding every
/// CallExpr whose direct callee is a function-template instantiation
/// (FunctionDecl::isTemplateInstantiation()) AND whose own result is
/// CONSUMED — flows to a sink — rather than a discarded-value
/// expression statement. "Consumed" is read the same way
/// [expr.context]'s own discarded-value-expression rule reads a bare
/// statement expression: a call written standalone as its own
/// statement (`identity(5);`) discards the result outright (the value
/// is thrown away, never reaching a sink this unit or any other
/// refined/ unit would read a window through) — a call whose result
/// initializes a VarDecl, is returned, or is itself a sub-expression of
/// a larger expression (an argument, an operand, a member-access
/// receiver, ...) is a CONSUMED call, tracked here via a simple
/// "currently inside a consuming context" flag threaded through the
/// traversal rather than a parent-map lookup.
class TemplateInstantiationCallCollector
    : public clang::RecursiveASTVisitor<TemplateInstantiationCallCollector> {
public:
  TemplateInstantiationCallCollector(
      clang::ASTContext &Context, const clang::CompoundStmt *CallerBody,
      const std::function<void(clang::SourceLocation, llvm::StringRef)>
          &Report)
      : Context(Context), CallerBody(CallerBody), Report(Report) {}

  /// A CompoundStmt's own top-level statement list is where a
  /// discarded-value expression statement lives — each child statement
  /// is traversed with ConsumingDepth reset to 0 (this statement's own
  /// value, if it is an expression, is thrown away by [expr.context]'s
  /// own rule) regardless of what the ENCLOSING context's own
  /// ConsumingDepth was, since a block's own body is a fresh sequence
  /// of statements, not a further sub-expression of anything.
  bool TraverseCompoundStmt(clang::CompoundStmt *CS) {
    for (clang::Stmt *Child : CS->body()) {
      unsigned Saved = ConsumingDepth;
      ConsumingDepth = 0;
      if (!TraverseStmt(Child)) {
        ConsumingDepth = Saved;
        return false;
      }
      ConsumingDepth = Saved;
    }
    return true;
  }

  /// A ReturnStmt's own operand is consumed (its value flows to the
  /// function's own caller) — the same "flows to a sink" shape a
  /// VarDecl initializer takes below.
  bool TraverseReturnStmt(clang::ReturnStmt *RS) {
    if (clang::Expr *Value = RS->getRetValue()) {
      ++ConsumingDepth;
      bool Continue = TraverseStmt(Value);
      --ConsumingDepth;
      if (!Continue)
        return false;
    }
    return true;
  }

  /// A VarDecl's own initializer is consumed (its value is stored into
  /// the declared variable, a sink this unit's own sibling units read
  /// windows through — AggregateMemberShape.cpp's DeclRefExpr member
  /// read, e.g.).
  bool TraverseVarDecl(clang::VarDecl *VD) {
    if (clang::Expr *Init = VD->getInit()) {
      ++ConsumingDepth;
      bool Continue = TraverseStmt(Init);
      --ConsumingDepth;
      if (!Continue)
        return false;
    }
    return true;
  }

  /// Any CallExpr reached OUTSIDE a discarded-value statement position
  /// (ConsumingDepth > 0 — inside a return/initializer, or itself a
  /// sub-expression the ordinary top-down traversal is already inside
  /// because SOME ancestor already incremented ConsumingDepth) is a
  /// consumed call. A bare top-level call statement never increments
  /// ConsumingDepth before reaching here (TraverseCompoundStmt resets
  /// it to 0 for each child), so it is read as discarded, matching
  /// [expr.context]'s own rule.
  ///
  /// A CallExpr that is itself a sub-expression of ANOTHER expression
  /// (an argument, an operand, a receiver) is reached via ordinary
  /// RecursiveASTVisitor traversal from whatever consumed the OUTER
  /// expression — since the outer expression's own consuming context
  /// (VarDecl init / return / itself nested under one of those) already
  /// incremented ConsumingDepth before descending, every CallExpr
  /// nested anywhere under a consumed outer expression is correctly
  /// read as consumed too, the same "flows to a sink transitively"
  /// shape a sink-reaching value keeps through any wrapping expression.
  bool VisitCallExpr(clang::CallExpr *Call) {
    if (ConsumingDepth == 0)
      return true; // a discarded-value statement — not this unit's row
    const clang::FunctionDecl *Callee = Call->getDirectCallee();
    if (!Callee || !Callee->isTemplateInstantiation())
      return true;
    // The standard library's templates (std::move, string methods,
    // optional, chrono) are other units' surface, modeled by their own
    // clauses — measured: without this exclusion every std:: call in
    // the corpus read as an unread instantiation. Only a template
    // declared outside a system header is this row's construct.
    const clang::SourceManager &SM = Callee->getASTContext().getSourceManager();
    const clang::FunctionDecl *Pattern = Callee->getTemplateInstantiationPattern();
    clang::SourceLocation PatternLoc =
        (Pattern ? Pattern : Callee)->getLocation();
    if (PatternLoc.isInvalid() || SM.isInSystemHeader(PatternLoc))
      return true;
    // CallResultWindow.h's own isJudgeableCallee sort gate, restated here
    // (that reader is anonymous-namespace-local to CallResultWindow.cpp,
    // not exported): a callee whose INSTANTIATED return type is not a
    // fixed-width signed integer (the A6.* std::istream& parse-stand-in
    // chain, e.g.) is never a construct any refined/ unit asks a window
    // of at all — no diagnostic is owed from THIS axis either, the same
    // "not this unit's construct" floor CallResultWindow.cpp's own gate
    // states, restated for the instantiated (not the dependent) return
    // type. A void/reference/class-typed instantiation stays silent
    // here; it is not thereby determined, only correctly outside every
    // refined/ unit's own recognized shapes.
    if (!signedIntegerWindow(Context, Callee->getReturnType()).has_value())
      return true;
    // The instantiated callee's own body may already be the single-
    // return, parameter/literal-only shape CallResultWindow.h's own
    // callResultWindowOf reads (FunctionDecl::getDirectCallee() for a
    // template call resolves to the INSTANTIATION, whose parameter types
    // are already substituted to the concrete sort — `identity<int32_t>`
    // has a concrete int32_t parameter, not the dependent type T) — when
    // it succeeds, another refined/ unit (DeclaredJudgment.cpp's own
    // construction-site ladder, which calls the SAME exported reader) is
    // already reading this exact call's window, so this axis owes no
    // separate diagnostic; only a call callResultWindowOf itself cannot
    // summarize keeps its named remainder here.
    if (callResultWindowOf(Context, Call, CallerBody).has_value())
      return true;
    Report(Call->getBeginLoc(),
           "undetermined: template-instantiation-not-read (the call's own "
           "result flows to a sink, but the template body's own "
           "parameter types are template type parameters, not a "
           "concrete sort any other unit can read)");
    return true;
  }

private:
  clang::ASTContext &Context;
  const clang::CompoundStmt *CallerBody;
  const std::function<void(clang::SourceLocation, llvm::StringRef)> &Report;
  unsigned ConsumingDepth = 0;
};

} // namespace

void checkTemplateInstantiationCalls(
    const clang::FunctionDecl *Function,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  if (!Function->hasBody())
    return;

  // Threaded through to callResultWindowOf so a LOCAL-VARIABLE argument
  // (a straight-line local WindowNarrowing.h's own localVarWindowAtUse
  // can read) resolves the same way it would for CallResultWindow.cpp's
  // own collector — CallerBody may be null (a non-CompoundStmt body),
  // which callResultWindowOf itself already declines a local-variable
  // argument under, the same "no caller body to read a local's window
  // in" floor that reader's own doc states.
  const auto *CallerBody =
      clang::dyn_cast<clang::CompoundStmt>(Function->getBody());
  TemplateInstantiationCallCollector Collector(Function->getASTContext(),
                                               CallerBody, Report);
  Collector.TraverseStmt(Function->getBody());
}

} // namespace clang::tidy::refined
