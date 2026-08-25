//
// The declared-refinement recognition unit: C++'s zod/pydantic analog is
// reflect-cpp (elected 2026-08-22, JT ruling) because its constraints are
// NON-TYPE TEMPLATE PARAMETERS a checker reads without executing code —
// `rfl::Validator<T, rfl::Minimum<0>, rfl::Maximum<130>>` states its bound
// as `0`/`130` right in the type, the same way a zod `.min(0).max(130)`
// chain states its bound in an AST the TypeScript adapter reads without
// running the schema. PLAN.md's "Declared refinements" section had left
// this open pending a library election; this unit is that election's
// first read.
//
// Recognition walks the clang AST TYPE, never text: a field/parameter/
// variable's QualType, stripped to its TemplateSpecializationType, is
// tested for the `rfl::Validator` template name, and each of ITS
// template arguments is itself a TemplateSpecializationType (or, for
// `rfl::Pattern`/`rfl::Literal`, a type ALIAS whose canonical type
// resolves to `rfl::Validator<...>`) walked the same way — never a
// string match against the spelled type name.
//
// THIS UNIT'S OWN SCOPE: recognition only. It reads each constraint's
// template arguments into DeclaredConstraint below and reports a
// diagnostic-level statement of what it read, in the house
// no-diagnostic-on-success / named-decline shape every other refined/
// unit already carries (SwitchEnumWindow.cpp's shape is the closest
// precedent: recognition can succeed even when the unit's own judgment
// is not yet wired to the kernel). Numeric-window constraints
// (Minimum/Maximum/ExclusiveMinimum/ExclusiveMaximum) ALSO seed
// RefinedWindows.h's sink via recordRefinedWindow, the same small,
// clearly-in-seam step SignedOverflow.cpp and GuardedIndex.cpp already
// take on their own determined path — Size/Pattern/Literal windows and
// AnyOf/AllOf/OneOf composition are recognized-and-reported only; no
// kernel round trip is asked by this unit for any shape.
//
// DISPATCH SHAPE: reflect-cpp's own real usage is a struct's member
// field list, which sits at namespace/class scope — NOT inside any
// function body, unlike every other refined/ unit's own construct (a
// division, an addition, a subscript, ... all live inside some
// function). checkDeclaredRefinements therefore takes the whole
// TranslationUnitDecl and runs once per TU, the same per-TU cadence
// checkBandPremises/probeKernelSeam already use — never once per
// FunctionDecl, which would never reach a top-level struct's fields at
// all.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_DECLAREDREFINEMENT_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_DECLAREDREFINEMENT_H

#include "WindowNarrowing.h"
#include "clang/AST/TypeBase.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/StringRef.h"
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace clang {
class ASTContext;
class TranslationUnitDecl;
} // namespace clang

namespace clang::tidy::refined {

/// One `rfl::Minimum<N>`/`rfl::Maximum<N>`/`rfl::ExclusiveMinimum<N>`/
/// `rfl::ExclusiveMaximum<N>` constraint, read from the non-type
/// template argument the vendored source declares
/// (`tmp/reflect-cpp-src/include/rfl/comparisons.hpp:12,50,89,128`:
/// `template <auto _threshold> struct Minimum { ... }` and its three
/// siblings, all sharing this exact `template <auto _threshold>`
/// shape). Open is true for ExclusiveMinimum/ExclusiveMaximum (the
/// bound itself is excluded from the admissible window), false for
/// Minimum/Maximum (the bound is included).
struct NumericBound {
  enum class Side { Lower, Upper } BoundSide;
  int64_t Threshold;
  bool Open;
};

/// One `rfl::EqualTo<N>`/`rfl::NotEqualTo<N>` constraint
/// (`comparisons.hpp:12,205`), read the same `template <auto
/// _threshold>` shape as NumericBound.
struct EqualityConstraint {
  bool Negated; // true for NotEqualTo, false for EqualTo
  int64_t Threshold;
};

/// One `rfl::Size<V>` constraint (`Size.hpp:14-15`: `template <class V>
/// struct Size`), where V is itself a comparison validator applied to
/// the container's `.size()`. This unit reads V when V is one of the
/// four NumericBound shapes above (the fixture's own row,
/// `rfl::Size<rfl::Minimum<1>>`) — a size window rides the same
/// NumericBound representation, tagged separately so a caller can tell
/// "this bounds the VALUE" from "this bounds the container's LENGTH"
/// apart.
struct SizeWindow {
  NumericBound Bound;
};

/// One `rfl::Pattern<_regex, _name>` constraint
/// (`Pattern.hpp:13-14`: `template <internal::StringLiteral _regex,
/// internal::StringLiteral _name> using Pattern = Validator<std::string,
/// PatternValidator<_regex, _name>>;`) — a type ALIAS for a Validator
/// whose sole constraint is `rfl::PatternValidator<_regex, _name>`
/// (`PatternValidator.hpp:24-25`). RegexText and Name are the two
/// `internal::StringLiteral` non-type template arguments' OWN VALUES —
/// read off the constraint's CONVERTED template argument list
/// (ClassTemplateSpecializationDecl::getTemplateArgs(), not the
/// as-written TemplateSpecializationType::template_arguments(), which
/// can still carry the unevaluated parameter reference rather than the
/// substituted value) as a StructuralValue-kind TemplateArgument's own
/// APValue, walking its struct field (arr_, the stand-in's sole data
/// member) as a char array (Literal's Members below reads the same
/// way).
struct PatternConstraint {
  std::string RegexText;
  std::string Name;
};

/// One `rfl::Literal<fields_...>` constraint
/// (`Literal.hpp:33-34`: `template <internal::StringLiteral... fields_>
/// class Literal`) — the closed member set. Members holds the
/// converted value of each `internal::StringLiteral` argument, in
/// declaration order, read the same APValue-struct-field way
/// PatternConstraint's comment states.
struct LiteralConstraint {
  std::vector<std::string> Members;
};

/// A constraint this unit recognizes the SHAPE of (the template name
/// and arity match a known rfl construct) but does not read the
/// argument values of — named so the fixture and a measuring run can
/// tell "recognized, values not read" apart from "not recognized at
/// all." AnyOf/AllOf/OneOf composition
/// (`AnyOf.hpp:15-16`/`AllOf.hpp:12-13`/`OneOf.hpp:15-16`, each
/// `template <class C, class... Cs>`) is the one shape this unit
/// declines by name: its arguments are themselves VALIDATOR TYPES, not
/// non-type template parameters, so reading them recurses through this
/// same recognizer per member — future work, not this unit's floor.
struct DeclaredConstructName {
  std::string Name; // "AnyOf" | "AllOf" | "OneOf"
};

/// The union of every constraint shape this unit's first pass reads or
/// names by decline. A field's `rfl::Validator<T, C0, C1, ...>` carries
/// one DeclaredConstraint per Ci (Validator.hpp:22, `class T, class V,
/// class... Vs>` — V is C0, Vs are C1...). C0 (the named V) and every
/// Ci beyond it (the Vs... pack) are read the same way: readValidator
/// flattens any TemplateArgument::Pack it meets among the tail
/// arguments before reading each element, since a non-dependent
/// specialization's canonical TemplateSpecializationType (the shape
/// ASTContext::getTemplateSpecializationType returns whenever the
/// as-written and canonical argument lists are structurally equal —
/// true for every concrete-typed field this unit reads) groups the
/// Vs... pack's deduced arguments into ONE Pack-kind TemplateArgument
/// rather than keeping them as separate positions.
using DeclaredConstraint =
    std::variant<NumericBound, EqualityConstraint, SizeWindow,
                 PatternConstraint, LiteralConstraint,
                 DeclaredConstructName>;

/// One recognized `rfl::Validator<T, C0, C1, ...>` declaration site: the
/// underlying value type (both its own QualType, so a caller can test
/// its sort — integer vs floating vs neither — without re-parsing the
/// spelling, and its spelling, T as written) and every constraint
/// DeclaredConstraint above could read from C0..Cn. Absent is true when
/// the declared position is itself `std::optional<rfl::Validator<...>>`
/// (or `std::optional<rfl::Literal<...>>`/`std::optional<rfl::Pattern
/// <...>>`) — the ONE peeled layer readValidator strips before reading
/// the inner Validator/Literal/Pattern shape, mirroring the TS/Python
/// adapters' own `.optional()`/`Optional[...]` absence bit
/// (Annotation.Absent / admits_none): absence is worn OUT OF BAND here
/// too, never folded into Constraints as a set member, matching
/// declare.6's own "worn out of band, never a set member" ruling.
struct DeclaredRefinement {
  clang::SourceRange Range;
  clang::QualType UnderlyingType;
  std::string UnderlyingTypeSpelling;
  std::vector<DeclaredConstraint> Constraints;
  bool Absent = false;
  /// The declared position's own TYPE NAME as written at the recognized
  /// site — the `using Age = rfl::Validator<...>` alias identifier
  /// ("Age"), not the underlying value type (UnderlyingTypeSpelling,
  /// "int32_t") and not the field/variable/parameter this Validator
  /// happens to sit on. Read directly off the QualType readValidator
  /// was first handed, before any Validator/Pattern/optional peeling —
  /// clang's own printer keeps a typedef's spelled name by default, so
  /// `Unit u = x;`'s QualType prints "Unit" even though its canonical
  /// form is `rfl::Validator<double, ...>`. Empty when the declared
  /// position has no such spelled alias (a bare, un-aliased
  /// `rfl::Validator<...>` written out in full at the declaration —
  /// not a shape any fixture in this corpus uses, but not assumed
  /// impossible). The diagnostic slot that names "type '...'" reads
  /// this field (lowercased, matching every fixture marker's own
  /// lowercase spelling — "age", "unit", "wide"), never TargetName
  /// (the field/variable identifier, a different fact entirely: TWO
  /// fields of the same declared type have the same AliasName but
  /// different TargetNames).
  std::string AliasName;
};

/// Report(Loc, Message) is called once per recognized `rfl::Validator<T,
/// C...>` field/parameter/variable declaration, stating what was
/// recognized (the underlying type and each constraint, in the house
/// diagnostic style every other refined/ unit already reports its
/// determined facts in — SwitchEnumWindow.cpp's classify_by_underlying_
/// window row is the closest precedent for "recognition succeeded,
/// state the fact"). Loc is the declaration's own getBeginLoc().
///
/// Unlike every other refined/ unit (all keyed to a single
/// FunctionDecl's own body — a division, an addition, a subscript, a
/// switch, all live inside SOME function), a declared refinement is a
/// FIELD/PARAMETER/VARIABLE DECLARATION, and reflect-cpp's own real
/// usage is a struct's member field list — a shape that sits at
/// namespace/class scope, never inside any function body at all (see
/// the fixture's own Person/Fraction/... structs, k-declared-
/// refinements.cpp). This function therefore takes the WHOLE
/// TranslationUnitDecl and is called once per TU (RefinedCheck.cpp's
/// dispatch, alongside checkBandPremises/probeKernelSeam), not once
/// per FunctionDecl the way the other six units are — a function-body-
/// only walk would never reach a top-level struct's own fields.
///
/// Recognition walks the declared QualType's TemplateSpecializationType
/// structure (never the spelled text): a type is read as
/// `rfl::Validator` when its TemplateSpecializationType names a
/// TemplateDecl whose qualified name is exactly `rfl::Validator`
/// (matching the vendored `namespace rfl { template <class T, class V,
/// class... Vs> ... struct Validator` at Validator.hpp:14,22-24), OR
/// when the type is a sugar alias (`rfl::Pattern`) whose
/// getAs<TemplateSpecializationType>() resolves through the alias to
/// that same Validator specialization — `using Pattern = Validator<...>`
/// is exactly this shape (Pattern.hpp:14).
///
/// A recognized Validator whose OWN constraints are only ones this
/// unit's DeclaredConstraint can read (NumericBound, EqualityConstraint,
/// SizeWindow-over-a-NumericBound, PatternConstraint, LiteralConstraint)
/// is reported as a plain "recognized" fact per constraint. A
/// constraint shaped as AnyOf/AllOf/OneOf is reported as a DECLINE
/// naming "composition-not-read" — this unit's own stated remainder,
/// not folded into the recognized set.
///
/// Numeric-window constraints (NumericBound alone, not SizeWindow) are
/// ALSO recorded into RefinedWindows.h's sink via recordRefinedWindow,
/// seeding the field's own [Lo, Hi] the same way SignedOverflow.cpp and
/// GuardedIndex.cpp seed a determined window on their success path — an
/// open bound (ExclusiveMinimum/ExclusiveMaximum) seeds the tightest
/// INCLUSIVE int64 window that excludes the threshold (threshold+1 /
/// threshold-1), since SignedWindow (WindowNarrowing.h) is an int64
/// pair with no open/closed flag of its own.
///
/// This seeding is done ONLY when the Validator's own underlying type
/// (T in `Validator<T, ...>`) is itself an integer type
/// (QualType::isIntegerType()). SignedWindow is an INTEGER window —
/// seeding one for a `double`/`float`-typed field would state a claim
/// about a continuous domain using a discrete representation, and the
/// ±1 open-bound tightening is integer arithmetic that is simply wrong
/// once applied to a real-valued threshold (e.g. `ExclusiveMinimum<0>`
/// paired with `ExclusiveMaximum<1>` on a `double` field would tighten
/// to an INVERTED int64 window [1, 0] rather than the true open
/// interval (0, 1) — no such window may ever reach
/// RefinedWindows.h's sink). A NumericBound recognized on a
/// non-integer underlying type is still reported as "recognized" (the
/// constraint's own threshold and open/closed-ness were read
/// correctly), but is NOT seeded, and the diagnostic separately names
/// "float-open-bound-window-not-seeded" for that field — a decline,
/// not a silent omission.
void checkDeclaredRefinements(
    const clang::TranslationUnitDecl *TU,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report);

/// Reads QT the same way checkDeclaredRefinements' own collector does
/// (readValidator, DeclaredRefinement.cpp's file-local reader) and
/// returns the recognized DeclaredRefinement, or std::nullopt when QT
/// is not an `rfl::Validator<...>` declaration (directly, through the
/// `rfl::Pattern` alias, or as a bare `rfl::Literal<...>`). Exposed for
/// DeclaredJudgment.cpp, which asks the kernel whether a value flowing
/// into a Validator-typed construction site sits inside the declared
/// set this function reads — the one seam a consuming unit needs
/// beyond DeclaredRefinement's own recognition-only floor.
std::optional<DeclaredRefinement> readDeclaredValidator(clang::ASTContext &Context,
                                                          clang::QualType QT,
                                                          clang::SourceRange Range);

/// The [Lo, Hi] window a Validator's own NumericBound constraints
/// (never SizeWindow — a length bound, not the value's own window)
/// declare, folding every Minimum/Maximum/ExclusiveMinimum/
/// ExclusiveMaximum into one hull. A ONE-SIDED declared set
/// (`rfl::Minimum<0>`-only, no Maximum) is a genuine, valid declared
/// window, not a decline — the missing side widens to UnderlyingType's
/// own representable extreme (signedIntegerWindow), the same "the type
/// IS the seed" widening every other unit in this codebase already
/// applies to a bare, unconstrained parameter. Returns std::nullopt
/// only when Constraints carries no NumericBound at all, or
/// UnderlyingType is not itself a fixed-width signed integer type
/// signedIntegerWindow accepts. Shared by DeclaredJudgment.cpp's own
/// construction-site ladder (a Validator-typed flowing parameter/local,
/// or a construction site's own declared target) and
/// CallResultWindow.cpp's declaredValidatorReturnWindow (a call whose
/// own type reads as a Validator return) — the identical "constraints
/// to window" fold, exposed here once rather than duplicated per
/// caller.
std::optional<SignedWindow>
declaredNumericWindow(clang::ASTContext &Context, clang::QualType UnderlyingType,
                       const std::vector<DeclaredConstraint> &Constraints);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_DECLAREDREFINEMENT_H
