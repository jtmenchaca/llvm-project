#include "ForeignEdge/Internal.h"
#include "DeclNames.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Stmt.h"

namespace clang::tidy::refined {

/* ── cross.5: the std::optional<T> binding, read libc++-safely ──────── */

/// True when Record is a `std::optional<T>` specialization — read
/// through the SPECIALIZED TEMPLATE's own name (ClassTemplateSpecial-
/// izationDecl::getSpecializedTemplate(), a ClassTemplateDecl, whose
/// simpleName is "optional") plus isInStdNamespace() (DeclBase.h),
/// rather than getQualifiedNameAsString() == "std::optional" — libc++
/// wraps every std name in an inline namespace
/// (std::__1::optional<double>, measured on this checker's own
/// toolchain), and getQualifiedNameAsString() spells that inline
/// namespace segment literally, so the plain string comparison never
/// matches. isInStdNamespace() is the same "walk out through inline
/// namespaces to find the spelled std" reader IsoDatetimeOutput.cpp's
/// namesStdFormat already uses for an analogous libc++ hazard on a
/// free-function name; DeclNames.h's simpleName is the same
/// crash-proof name reader calleeNamed already funnels through,
/// applied here to the CLASS TEMPLATE's own NamedDecl rather than a
/// FunctionDecl.
bool isStdOptionalRecord(const clang::CXXRecordDecl *Record) {
  if (!Record)
    return false;
  const auto *Spec =
      clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
  if (!Spec)
    return false;
  clang::ClassTemplateDecl *Template = Spec->getSpecializedTemplate();
  return Template && Template->isInStdNamespace() &&
         simpleName(Template) == "optional";
}

namespace {

/// Peels E down to the DeclRefExpr it ultimately reads, through every
/// wrapper a COPY-INITIALIZED std::optional<T> local's own initializer
/// carries beyond plain casts/parens. `std::optional<double> result =
/// level;` is NOT a bare DeclRefExpr at the top: it is copy-
/// initialization through optional's own converting constructor
/// (`template<class U> constexpr optional(U&&)`), so the actual AST is
/// an ExprWithCleanups (when the constructor's own exception-safety
/// path needs one; not always present) wrapping a
/// MaterializeTemporaryExpr (binding the constructed optional's own
/// temporary) wrapping a CXXConstructExpr (the converting constructor
/// call itself, ONE argument) wrapping an ImplicitCastExpr (the actual
/// double-to-double no-op, or a derived-to-base-style conversion)
/// wrapping the DeclRefExpr to `level`. IgnoreParenImpCasts alone peels
/// only the LAST layer (a cast is not a constructor call, so
/// IgnoreParenImpCasts does not touch a CXXConstructExpr at all) — this
/// function additionally peels ExprWithCleanups/MaterializeTemporaryExpr
/// unconditionally and a CXXConstructExpr ONLY when it takes exactly
/// ONE argument (a converting constructor, never a multi-argument
/// constructor this reader has no business reading through — a
/// multi-arg construction is not "reads Var directly" by any reading),
/// recursing until no such wrapper remains.
const clang::Expr *peelToUnderlyingRead(const clang::Expr *E) {
  E = E->IgnoreParenImpCasts();
  if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(E))
    return peelToUnderlyingRead(Cleanups->getSubExpr());
  if (const auto *Materialize =
          clang::dyn_cast<clang::MaterializeTemporaryExpr>(E))
    return peelToUnderlyingRead(Materialize->getSubExpr());
  if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(E)) {
    if (Construct->getNumArgs() == 1)
      return peelToUnderlyingRead(Construct->getArg(0));
    return E;
  }
  return E;
}

/// True when E, peeled through every cast/parens/converting-constructor
/// wrapper (peelToUnderlyingRead), is a DeclRefExpr naming Var — the
/// direct-read shape a `std::optional<double> result = level;`
/// initializer, or a bare `return level;`, takes over the scanned
/// scalar.
bool readsVar(const clang::Expr *E, const clang::VarDecl *Var) {
  const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(peelToUnderlyingRead(E));
  return Ref && Ref->getDecl() == Var;
}

} // namespace

/// Finds a `std::optional<T>` LOCAL whose own initializer reads
/// ScannedVar directly, declared ANYWHERE in Body's top-level statement
/// list at or after the statement containing ScanCall — the fixture's
/// own shape (`std::optional<double> result = level;`, three
/// statements after the fscanf): fscanf's own third argument is always
/// the AddrOf a PLAIN scalar (its own [cstdio.syn]'s own contract takes
/// a `double*`, never a `std::optional<double>*`), so the optional
/// binding that actually represents the target's None/Some duality is
/// never the variable fscanf itself writes — it is assigned FROM that
/// scalar afterward, in the same straight-line body. Declines
/// (nullptr) when no such local exists anywhere after the scan: the
/// scanned scalar itself is then the only binding cross.5 has to judge
/// (ScannedVar's own type, unchanged from before this reader was
/// added).
const clang::VarDecl *optionalBindingAfterScan(const clang::CompoundStmt *Body,
                                                const clang::CallExpr *ScanCall,
                                                const clang::VarDecl *ScannedVar) {
  bool PastScan = false;
  for (const clang::Stmt *S : Body->body()) {
    if (!PastScan) {
      if (S->getSourceRange().fullyContains(ScanCall->getSourceRange()) ||
          S == ScanCall)
        PastScan = true;
      continue;
    }
    const auto *DS = clang::dyn_cast<clang::DeclStmt>(S);
    if (!DS)
      continue;
    for (const clang::Decl *D : DS->decls()) {
      const auto *VD = clang::dyn_cast<clang::VarDecl>(D);
      if (!VD || !VD->hasInit())
        continue;
      if (!isStdOptionalRecord(
              VD->getType().getCanonicalType()->getAsCXXRecordDecl()))
        continue;
      if (readsVar(VD->getInit(), ScannedVar))
        return VD;
    }
  }
  return nullptr;
}

} // namespace clang::tidy::refined
