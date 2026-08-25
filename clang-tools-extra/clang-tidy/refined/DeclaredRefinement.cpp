#include "DeclaredRefinement.h"
#include "FloatPremise.h"
#include "RefinedWindows.h"
#include "WindowNarrowing.h"
#include "clang/AST/APValue.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/TemplateBase.h"
#include "clang/AST/TemplateName.h"
#include "clang/AST/Type.h"
#include "clang/AST/TypeBase.h"
#include "llvm/ADT/APSInt.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {

namespace {

/// True when Type's TemplateSpecializationType names a template whose
/// qualified name is exactly QualifiedName (e.g. "rfl::Validator",
/// "rfl::Minimum") — read off the specialization's own TemplateName,
/// never the spelled source text.
bool namesTemplate(const clang::TemplateSpecializationType &Type,
                    llvm::StringRef QualifiedName) {
  const clang::TemplateDecl *Decl = Type.getTemplateName().getAsTemplateDecl();
  if (!Decl)
    return false;
  return Decl->getQualifiedNameAsString() == QualifiedName.str();
}

/// Peels QT down to a TemplateSpecializationType, resolving through a
/// type-ALIAS specialization first (rfl::Pattern's `using Pattern =
/// Validator<...>` shape, Pattern.hpp:14) so a Pattern-typed field is
/// read the same way a spelled-out Validator<T, C...> field is.
/// Returns nullptr for any type that is not, directly or through one
/// alias layer, a TemplateSpecializationType — the recognition floor
/// this unit declines past.
const clang::TemplateSpecializationType *
asTemplateSpecialization(clang::QualType QT) {
  const auto *Spec = QT->getAs<clang::TemplateSpecializationType>();
  if (!Spec)
    return nullptr;
  if (Spec->isTypeAlias()) {
    // rfl::Pattern<_regex, _name> desugars to
    // rfl::Validator<std::string, rfl::PatternValidator<_regex, _name>>
    // through exactly this alias step (Pattern.hpp:13-14); one layer
    // is the shape the vendored source uses for every alias-shaped
    // constraint surface today (Pattern is the only one), so this
    // unit peels exactly one layer rather than looping to a fixpoint.
    if (const auto *Aliased =
            Spec->getAliasedType()->getAs<clang::TemplateSpecializationType>())
      return Aliased;
  }
  return Spec;
}

/// Resolves SpecType to the ClassTemplateSpecializationDecl it names —
/// the ONE source this unit reads BOTH the specialized template's own
/// name (getSpecializedTemplate(), a ClassTemplateDecl this function's
/// callers query directly rather than through a TemplateSpecializationType's
/// own sugared TemplateName) and its CONVERTED, instantiation-time
/// argument list (getTemplateArgs()) from. Two representations of "the
/// same type" disagree here: TemplateSpecializationType::
/// template_arguments() is the AS-WRITTEN (sugared) list built from the
/// declaration's own TemplateArgumentLoc info, and for a non-type
/// template parameter typed `auto` or a class type (comparisons.hpp's
/// `template <auto _threshold>`, internal::StringLiteral.hpp's
/// `template <size_t N>`) that as-written list can still carry the
/// PARAMETER's own dependent form (an Expression-kind argument
/// referencing `_threshold`/`_regex` by name, not the concrete value
/// substituted at instantiation) even for a fully concrete
/// specialization. Separately, the sugared TemplateSpecializationType
/// node itself is NOT guaranteed to survive once a specialization is
/// read back out of an ENCLOSING specialization's own converted
/// argument list (Size<Minimum<1>>'s own V argument, read from
/// Size<Minimum<1>>'s getTemplateArgs(), may carry a canonical
/// RecordType rather than a TemplateSpecializationType) — so both the
/// name and the arguments are read from the SAME ClassTemplateSpecializationDecl,
/// which getAsCXXRecordDecl() resolves regardless of whether the
/// QualType itself kept its sugar. Returns nullptr when SpecType does
/// not name a class (or class template) at all, or the class is not a
/// ClassTemplateSpecializationDecl (an ordinary, non-template class —
/// never reached here, since every rfl:: constraint type is a
/// template, but declined explicitly rather than assumed).
clang::ClassTemplateSpecializationDecl *
asClassTemplateSpecialization(clang::QualType SpecType) {
  clang::CXXRecordDecl *Record = SpecType->getAsCXXRecordDecl();
  if (!Record)
    return nullptr;
  return clang::dyn_cast<clang::ClassTemplateSpecializationDecl>(Record);
}

/// True when Instantiation specializes a template whose qualified name
/// is exactly QualifiedName — read off getSpecializedTemplate(), the
/// SAME ClassTemplateSpecializationDecl asClassTemplateSpecialization
/// resolved, never a TemplateSpecializationType's own (possibly absent,
/// once nested inside another specialization's converted arguments)
/// sugar.
bool namesTemplate(const clang::ClassTemplateSpecializationDecl &Instantiation,
                   llvm::StringRef QualifiedName) {
  clang::ClassTemplateDecl *Template = Instantiation.getSpecializedTemplate();
  if (!Template)
    return false;
  return Template->getQualifiedNameAsString() == QualifiedName.str();
}

/// The int64 value an Integral-kind TemplateArgument carries (the
/// `template <auto _threshold>` shape every comparisons.hpp validator
/// shares — comparisons.hpp:12,50,89,128,205), or nullopt for a
/// magnitude an int64 cannot hold exactly (128-bit extensions), the
/// same width floor SignedOverflow.cpp/GuardedIndex.cpp already draw
/// via WindowNarrowing.h.
std::optional<int64_t>
integralArgumentValue(const clang::TemplateArgument &Arg) {
  if (Arg.getKind() != clang::TemplateArgument::Integral)
    return std::nullopt;
  llvm::APSInt Value = Arg.getAsIntegral();
  if (Value.getSignificantBits() > 64)
    return std::nullopt;
  // `rfl::EqualTo<true>` deduces `_value` as bool, so the argument is a
  // ONE-BIT APSInt whose sign bit is the value bit — sign-extending it
  // reads true as -1. [conv.prom]/6: a bool prvalue converts to int as
  // false → 0, true → 1, which is the value every reader below expects,
  // so a boolean-typed argument is read zero-extended.
  if (!Arg.getIntegralType().isNull() &&
      Arg.getIntegralType()->isBooleanType())
    return Value.getBoolValue() ? 1 : 0;
  return Value.getSExtValue();
}

/// The characters an APValue of Array kind holds, read as a std::string
/// — one APValue::Int element per array position, up to N (the array's
/// own declared size), stopping at the first '\0'. Positions at or
/// beyond getArrayInitializedElts() read from the array's filler value
/// instead (APValue's own convention for elements that were not
/// individually initialized).
std::string charArrayApValueText(const clang::APValue &ArrayValue) {
  std::string Text;
  unsigned Size = ArrayValue.getArraySize();
  unsigned Initialized = ArrayValue.getArrayInitializedElts();
  for (unsigned I = 0; I < Size; ++I) {
    const clang::APValue &Element = I < Initialized
                                        ? ArrayValue.getArrayInitializedElt(I)
                                        : ArrayValue.getArrayFiller();
    if (!Element.isInt())
      break;
    char Ch = static_cast<char>(Element.getInt().getExtValue());
    if (Ch == '\0')
      break;
    Text.push_back(Ch);
  }
  return Text;
}

/// The string an LValue-kind APValue names, when its base is a
/// clang::StringLiteral Expr (a literal appearing directly in source,
/// e.g. a string-literal argument bound to a `const char (&)[N]`
/// reference parameter) — LValueBase's own Ptr is an
/// llvm::PointerUnion<const ValueDecl*, const Expr*, ...>, so the base
/// is read through its Expr alternative first (LValueBase::dyn_cast
/// is templated on the PointerUnion's own member types, never
/// StringLiteral directly), then clang::dyn_cast'd down to
/// clang::StringLiteral. Nullopt for any other base kind (a ValueDecl,
/// a non-StringLiteral Expr, ...).
std::optional<std::string> stringLiteralExprText(const clang::APValue &LV) {
  clang::APValue::LValueBase Base = LV.getLValueBase();
  const clang::Expr *BaseExpr = Base.dyn_cast<const clang::Expr *>();
  if (!BaseExpr)
    return std::nullopt;
  const auto *Literal = clang::dyn_cast<clang::StringLiteral>(BaseExpr);
  if (!Literal)
    return std::nullopt;
  return Literal->getString().str();
}

/// The plain name of an APValue::ValueKind — APValue.h names the enum
/// but exposes no getKindName()/operator<< of its own, so this is a
/// direct, one-to-one spelling of the enum at APValue.h:127-145.
llvm::StringRef apValueKindName(clang::APValue::ValueKind Kind) {
  switch (Kind) {
  case clang::APValue::None:
    return "None";
  case clang::APValue::Indeterminate:
    return "Indeterminate";
  case clang::APValue::Int:
    return "Int";
  case clang::APValue::Float:
    return "Float";
  case clang::APValue::FixedPoint:
    return "FixedPoint";
  case clang::APValue::ComplexInt:
    return "ComplexInt";
  case clang::APValue::ComplexFloat:
    return "ComplexFloat";
  case clang::APValue::LValue:
    return "LValue";
  case clang::APValue::Vector:
    return "Vector";
  case clang::APValue::Matrix:
    return "Matrix";
  case clang::APValue::Array:
    return "Array";
  case clang::APValue::Struct:
    return "Struct";
  case clang::APValue::Union:
    return "Union";
  case clang::APValue::MemberPointer:
    return "MemberPointer";
  case clang::APValue::AddrLabelDiff:
    return "AddrLabelDiff";
  }
  return "Unknown";
}

/// A one-level description of Value's own shape — its ValueKind, and
/// for the two shapes this reader cares about, one layer of what is
/// underneath: Struct names its field count and each field's own kind;
/// LValue names whether its base resolves to an Expr at all and, if
/// so, that Expr's own AST node class name (Stmt::getStmtClassName()).
/// Not recursive past one level — this is a diagnostic snapshot for a
/// measuring run to carry forward, not a general APValue dumper.
std::string describeApValueShape(const clang::APValue &Value) {
  std::string Description = "kind=";
  Description += apValueKindName(Value.getKind());

  if (Value.isStruct()) {
    Description += ",fields=" + std::to_string(Value.getStructNumFields());
    for (unsigned I = 0; I < Value.getStructNumFields(); ++I) {
      Description += ",field" + std::to_string(I) + "kind=";
      Description += apValueKindName(Value.getStructField(I).getKind());
    }
  } else if (Value.isLValue()) {
    clang::APValue::LValueBase Base = Value.getLValueBase();
    const clang::Expr *BaseExpr = Base.dyn_cast<const clang::Expr *>();
    if (BaseExpr) {
      Description += ",baseIsExpr=true,baseStmtClass=";
      Description += BaseExpr->getStmtClassName();
    } else {
      Description += ",baseIsExpr=false";
    }
  } else if (Value.isArray()) {
    Description += ",size=" + std::to_string(Value.getArraySize());
    Description +=
        ",initialized=" + std::to_string(Value.getArrayInitializedElts());
  }

  return Description;
}

/// The text an APValue carries as a char sequence, trying every kind
/// clang's constant evaluator plausibly produces for this fixture's
/// StringLiteral<N> stand-in's own `char arr_[N]` member — the exact
/// kind is not fully pinned down by reading APValue.h's contract alone
/// (the enum documents each ValueKind's SHAPE, not which one a given
/// constexpr constructor's element-by-element assignment loop
/// produces), so every plausible shape is tried in turn rather than
/// assuming one:
///   - Array directly: charArrayApValueText reads it as-is (the shape
///     a member array holding N individually-assigned chars is
///     documented to produce — APValue.h's own Array kind).
///   - Struct: ONE level of unwrapping through the struct's own first
///     field (StringLiteral<N>'s sole data member, arr_, at struct
///     index 0) before trying Array again on THAT field — covers a
///     nested-one-level representation if the top-level Value is
///     itself wrapped rather than being the array directly.
///   - LValue pointing at a clang::StringLiteral Expr: the base
///     accessed through getLValueBase().get<const Expr *>(), read via
///     StringLiteral::getString() — covers the case where the
///     constant evaluator represents the converted argument as a
///     reference to the ORIGINAL source string literal rather than
///     materializing arr_'s own element-by-element array.
/// None of these three guesses matched on the corpus (every row prints
/// "<unread>"), so the fallback is no longer a bare "<unread>" — it
/// embeds describeApValueShape's own one-level snapshot of what Value
/// (and, for a Struct, its first field) actually IS, so the next
/// measuring run's miss line carries the real shape directly rather
/// than a fourth guess.
std::string apValueAsCharSequence(const clang::APValue &Value) {
  if (Value.isArray())
    return charArrayApValueText(Value);

  if (Value.isStruct() && Value.getStructNumFields() >= 1) {
    const clang::APValue &Field = Value.getStructField(0);
    if (Field.isArray())
      return charArrayApValueText(Field);
    if (Field.isStruct() && Field.getStructNumFields() >= 1) {
      const clang::APValue &NestedField = Field.getStructField(0);
      if (NestedField.isArray())
        return charArrayApValueText(NestedField);
    }
    if (Field.isLValue()) {
      if (std::optional<std::string> Text = stringLiteralExprText(Field))
        return *Text;
    }
  }

  if (Value.isLValue()) {
    if (std::optional<std::string> Text = stringLiteralExprText(Value))
      return *Text;
  }

  return "<unread:" + describeApValueShape(Value) + ">";
}

/// The spelled text a StringLiteral-typed non-type template argument's
/// OWN VALUE carries — read from a StructuralValue-kind TemplateArgument
/// (the converted form ClassTemplateSpecializationDecl::getTemplateArgs()
/// yields for a class-type NTTP) via apValueAsCharSequence, which tries
/// every APValue shape this fixture's StringLiteral<N> stand-in's arr_
/// member could plausibly take. Any other argument kind embeds that
/// kind's own name in the unread text — the corpus row still printing a
/// bare "<unread>" proved the argument never reaches the StructuralValue
/// branch, so the kind itself is the diagnosis the next measuring run
/// must carry.
std::string templateArgumentKindName(clang::TemplateArgument::ArgKind K) {
  switch (K) {
  case clang::TemplateArgument::Null: return "Null";
  case clang::TemplateArgument::Type: return "Type";
  case clang::TemplateArgument::Declaration: return "Declaration";
  case clang::TemplateArgument::NullPtr: return "NullPtr";
  case clang::TemplateArgument::Integral: return "Integral";
  case clang::TemplateArgument::StructuralValue: return "StructuralValue";
  case clang::TemplateArgument::Template: return "Template";
  case clang::TemplateArgument::TemplateExpansion: return "TemplateExpansion";
  case clang::TemplateArgument::Expression: return "Expression";
  case clang::TemplateArgument::Pack: return "Pack";
  }
  return "unnamed-kind";
}

std::string stringLiteralArgumentText(const clang::TemplateArgument &Arg) {
  if (Arg.getKind() == clang::TemplateArgument::Declaration) {
    // A class-type NTTP argument canonicalizes to a TemplateParamObjectDecl
    // (measured on the corpus: argkind=Declaration, decl=TemplateParamObject)
    // whose getValue() carries the same APValue a StructuralValue argument
    // would — read it through the same char-sequence reader.
    if (const auto *ParamObject =
            llvm::dyn_cast<clang::TemplateParamObjectDecl>(Arg.getAsDecl()))
      return apValueAsCharSequence(ParamObject->getValue());
    return std::string("<unread:argkind=Declaration,decl=") +
           Arg.getAsDecl()->getDeclKindName() + ">";
  }
  if (Arg.getKind() != clang::TemplateArgument::StructuralValue)
    return "<unread:argkind=" + templateArgumentKindName(Arg.getKind()) + ">";
  return apValueAsCharSequence(Arg.getAsStructuralValue());
}

/// Appends every StringLiteral-typed member of Args (the CONVERTED
/// argument list — see asClassTemplateSpecialization) to Members, one
/// entry per pack element — flattening a Pack-kind entry via
/// pack_elements() first (Literal.hpp:33-34's own fields_... pack).
void appendStringLiteralMembers(clang::ArrayRef<clang::TemplateArgument> Args,
                                std::vector<std::string> &Members) {
  for (const clang::TemplateArgument &A : Args) {
    if (A.getKind() == clang::TemplateArgument::Pack) {
      for (const clang::TemplateArgument &Member : A.pack_elements())
        Members.push_back(stringLiteralArgumentText(Member));
      continue;
    }
    Members.push_back(stringLiteralArgumentText(A));
  }
}

/// Reads one constraint template argument (a TemplateArgument whose
/// Type kind names a class template specialization, per Validator.hpp's
/// `class V, class... Vs` shape — each Ci is itself a class template
/// specialization, never a bare non-type value) into DeclaredConstraint.
/// Recognizes Minimum/Maximum/ExclusiveMinimum/ExclusiveMaximum/
/// EqualTo/NotEqualTo (comparisons.hpp) and Size (Size.hpp) directly;
/// resolves Pattern's own PatternValidator shape (PatternValidator.hpp)
/// via its own template argument list; declines AnyOf/AllOf/OneOf by
/// name (AnyOf.hpp/AllOf.hpp/OneOf.hpp), since their arguments are
/// validator TYPES rather than non-type values — reading them recurses
/// through this same function per member, which this unit's first pass
/// does not yet do.
///
/// BOTH the template NAME and the template ARGUMENTS are read off the
/// SAME ClassTemplateSpecializationDecl (asClassTemplateSpecialization),
/// never off Arg.getAsType()'s own TemplateSpecializationType sugar —
/// that sugar node is not guaranteed to survive once this constraint's
/// own type is read back out of an ENCLOSING specialization's converted
/// argument list rather than directly off a declaration's spelled type
/// (Size<Minimum<1>>'s own V argument, e.g., read from
/// Size<Minimum<1>>'s getTemplateArgs()), so a name check keyed to
/// TemplateSpecializationType can go silently unmatched at that nesting
/// depth even though the CLASS being specialized (and its converted
/// arguments) are still fully resolvable through the RecordDecl.
/// Likewise the ARGUMENTS themselves: the as-written
/// TemplateSpecializationType::template_arguments() can still carry the
/// PARAMETER's own dependent form (an Expression-kind argument naming
/// `_threshold` itself, never a concrete Integral value) even for a
/// fully concrete specialization, while getTemplateArgs() on the
/// ClassTemplateSpecializationDecl is built only once the template is
/// actually instantiated, so its arguments are always the converted,
/// concrete ones.
std::optional<DeclaredConstraint>
readConstraint(clang::ASTContext &Context, const clang::TemplateArgument &Arg) {
  if (Arg.getKind() != clang::TemplateArgument::Type)
    return std::nullopt;

  clang::ClassTemplateSpecializationDecl *Instantiation =
      asClassTemplateSpecialization(Arg.getAsType());
  if (!Instantiation)
    return std::nullopt;

  clang::ArrayRef<clang::TemplateArgument> Args =
      Instantiation->getTemplateArgs().asArray();

  if (namesTemplate(*Instantiation, "rfl::Minimum") && Args.size() == 1) {
    if (auto V = integralArgumentValue(Args[0]))
      return NumericBound{NumericBound::Side::Lower, *V, /*Open=*/false};
    return std::nullopt;
  }
  if (namesTemplate(*Instantiation, "rfl::Maximum") && Args.size() == 1) {
    if (auto V = integralArgumentValue(Args[0]))
      return NumericBound{NumericBound::Side::Upper, *V, /*Open=*/false};
    return std::nullopt;
  }
  if (namesTemplate(*Instantiation, "rfl::ExclusiveMinimum") &&
      Args.size() == 1) {
    if (auto V = integralArgumentValue(Args[0]))
      return NumericBound{NumericBound::Side::Lower, *V, /*Open=*/true};
    return std::nullopt;
  }
  if (namesTemplate(*Instantiation, "rfl::ExclusiveMaximum") &&
      Args.size() == 1) {
    if (auto V = integralArgumentValue(Args[0]))
      return NumericBound{NumericBound::Side::Upper, *V, /*Open=*/true};
    return std::nullopt;
  }
  if (namesTemplate(*Instantiation, "rfl::EqualTo") && Args.size() == 1) {
    if (auto V = integralArgumentValue(Args[0]))
      return EqualityConstraint{/*Negated=*/false, *V};
    return std::nullopt;
  }
  if (namesTemplate(*Instantiation, "rfl::NotEqualTo") && Args.size() == 1) {
    if (auto V = integralArgumentValue(Args[0]))
      return EqualityConstraint{/*Negated=*/true, *V};
    return std::nullopt;
  }

  if (namesTemplate(*Instantiation, "rfl::Size") && Args.size() == 1) {
    // Size.hpp:14-15: `template <class V> struct Size` — V is itself a
    // comparison validator applied to the container's .size(). This
    // unit reads V only when it is one of the four NumericBound shapes
    // above; a Size<AnyOf<...>> or similarly composed V is out of this
    // recognizer's floor, so it reads as an unrecognized argument type
    // and the whole Size falls through to std::nullopt below.
    std::optional<DeclaredConstraint> Inner = readConstraint(Context, Args[0]);
    if (Inner) {
      if (const NumericBound *Bound = std::get_if<NumericBound>(&Inner.value()))
        return SizeWindow{*Bound};
    }
    return std::nullopt;
  }

  if (namesTemplate(*Instantiation, "rfl::PatternValidator") &&
      Args.size() == 2) {
    // PatternValidator.hpp:24-25: `template <internal::StringLiteral
    // _regex, internal::StringLiteral _name> struct PatternValidator` —
    // both arguments are class-type (StringLiteral) non-type template
    // parameters, read here as their own converted StructuralValue.
    PatternConstraint Result;
    Result.RegexText = stringLiteralArgumentText(Args[0]);
    Result.Name = stringLiteralArgumentText(Args[1]);
    return Result;
  }

  if (namesTemplate(*Instantiation, "rfl::Literal")) {
    LiteralConstraint Result;
    appendStringLiteralMembers(Args, Result.Members);
    return Result;
  }

  if (namesTemplate(*Instantiation, "rfl::AnyOf"))
    return DeclaredConstructName{"AnyOf"};
  if (namesTemplate(*Instantiation, "rfl::AllOf"))
    return DeclaredConstructName{"AllOf"};
  if (namesTemplate(*Instantiation, "rfl::OneOf"))
    return DeclaredConstructName{"OneOf"};

  return std::nullopt;
}

/// True when Spec names `std::optional` — read off the SAME
/// TemplateSpecializationType shape asTemplateSpecialization already
/// resolves for `rfl::Validator`/`rfl::Pattern`, never a separate
/// string-match against the spelled type.
bool namesStdOptional(const clang::TemplateSpecializationType &Spec) {
  const clang::TemplateDecl *Decl = Spec.getTemplateName().getAsTemplateDecl();
  if (!Decl)
    return false;
  return Decl->getQualifiedNameAsString() == "std::optional";
}

/// Peels ONE `std::optional<Inner>` layer off QT, returning Inner's own
/// QualType — the SAME one-layer-only discipline
/// asTemplateSpecialization already takes for the `rfl::Pattern` alias
/// (a declared position is never doubly wrapped, e.g.
/// `std::optional<std::optional<...>>`, in reflect-cpp's own real
/// usage). Returns nullopt when QT is not `std::optional<...>` at all,
/// or its own template argument is not a Type-kind argument.
std::optional<clang::QualType> peelStdOptional(clang::QualType QT) {
  const auto *Spec = QT->getAs<clang::TemplateSpecializationType>();
  if (!Spec || !namesStdOptional(*Spec))
    return std::nullopt;
  clang::ArrayRef<clang::TemplateArgument> Args = Spec->template_arguments();
  if (Args.empty() || Args[0].getKind() != clang::TemplateArgument::Type)
    return std::nullopt;
  return Args[0].getAsType();
}

/// QT's own spelled TYPE NAME, as clang's printer states it — a
/// `using Age = rfl::Validator<...>` typedef prints "Age" (the
/// printer keeps a typedef's sugar by default; it does not desugar to
/// the canonical `rfl::Validator<int32_t, ...>` form), the same
/// spelling a declaration `Age age;`'s own source reads. Returns the
/// FIRST WORD of that printed spelling (QualType::getAsString can
/// trail a qualifier — "const Age", "Age &" for a reference parameter
/// — never part of the alias identifier itself) so a qualified or
/// reference-typed declared position still names its bare alias.
std::string declaredAliasSpelling(clang::QualType QT) {
  std::string Spelled = QT.getAsString();
  size_t Space = Spelled.find(' ');
  return Space == std::string::npos ? Spelled : Spelled.substr(0, Space);
}

/// Reads QT as an `rfl::Validator<T, C0, C1, ...>` declaration (a
/// resolved Pattern alias to one, per asTemplateSpecialization's own
/// one-layer peel — Pattern.hpp:13-14 IS an alias to Validator<...>),
/// OR as a BARE `rfl::Literal<fields_...>` field — Literal.hpp:33-34 is
/// its own standalone `class`, never a Validator alias the way Pattern
/// is, so it needs its own direct recognition path rather than riding
/// asTemplateSpecialization's alias peel. QT is first tested for a
/// `std::optional<Inner>` wrapper (peelStdOptional, ONE layer, mirroring
/// asTemplateSpecialization's own alias-peel discipline): when present,
/// Inner is read through this SAME function recursively (the recursion
/// terminates because peelStdOptional never matches Inner's own type a
/// second time — reflect-cpp's own real usage never doubly wraps a
/// declared position) and the result's Absent bit is set — declare.6's
/// absence arm, worn out of band exactly as the TS/Python adapters' own
/// `.optional()`/`Optional[...]` cells describe, never folded into
/// Constraints as a set member. Returns nullopt when QT is neither shape
/// (with or without an optional wrapper). The recognized result's
/// AliasName is QT's OWN spelling (declaredAliasSpelling) — read at
/// THIS call's own QT, before peelStdOptional's recursion descends to
/// Inner's type, so a `std::optional<Age>` position still names "Age"
/// (Inner's own recursive call would otherwise read "optional" off
/// std::optional's own desugared spelling instead).
std::optional<DeclaredRefinement> readValidator(clang::ASTContext &Context,
                                                 clang::QualType QT,
                                                 clang::SourceRange Range) {
  if (std::optional<clang::QualType> Inner = peelStdOptional(QT)) {
    std::optional<DeclaredRefinement> Found = readValidator(Context, *Inner, Range);
    if (Found) {
      Found->Absent = true;
      Found->AliasName = declaredAliasSpelling(QT);
    }
    return Found;
  }

  const clang::TemplateSpecializationType *Spec = asTemplateSpecialization(QT);
  if (!Spec)
    return std::nullopt;

  if (namesTemplate(*Spec, "rfl::Literal")) {
    // Literal.hpp:45: `using ReflectionType = std::string;` — the
    // closed member set's own value type is always std::string, a
    // fact this unit states directly (UnderlyingTypeSpelling) rather
    // than reading it off any template argument, since Literal's
    // template head carries no type parameter for it at all
    // (`template <internal::StringLiteral... fields_> class Literal`).
    // UnderlyingType itself is left null: it exists only so
    // declinesFloatWindowSeed can test integer-ness for a NumericBound
    // constraint, and a bare Literal field's own Constraints can never
    // contain one (its sole constraint is the LiteralConstraint below).
    LiteralConstraint Literal;
    if (clang::ClassTemplateSpecializationDecl *Instantiation =
            asClassTemplateSpecialization(QT))
      appendStringLiteralMembers(Instantiation->getTemplateArgs().asArray(),
                                 Literal.Members);
    DeclaredRefinement Found;
    Found.Range = Range;
    Found.UnderlyingTypeSpelling = "std::string";
    Found.AliasName = declaredAliasSpelling(QT);
    Found.Constraints.push_back(Literal);
    return Found;
  }

  if (!namesTemplate(*Spec, "rfl::Validator"))
    return std::nullopt;

  clang::ArrayRef<clang::TemplateArgument> Args = Spec->template_arguments();
  if (Args.empty() || Args[0].getKind() != clang::TemplateArgument::Type)
    return std::nullopt;

  DeclaredRefinement Found;
  Found.Range = Range;
  Found.UnderlyingType = Args[0].getAsType();
  Found.UnderlyingTypeSpelling = Found.UnderlyingType.getAsString();
  Found.AliasName = declaredAliasSpelling(QT);

  // Validator.hpp:22, `template <class T, class V, class... Vs>`: T is
  // Args[0] (read above), V is the one named parameter, Vs... is every
  // constraint after it. For a non-dependent specialization (every
  // field this fixture states — concrete types throughout), clang may
  // return the CANONICAL TemplateSpecializationType rather than one
  // built from the as-written argument list, and the canonical form
  // groups a trailing variadic pack's deduced arguments into ONE
  // Pack-kind TemplateArgument. Each entry from Args[1] on is read
  // directly UNLESS it is itself a Pack, in which case every one of
  // ITS elements is read in turn — a single pass, no intermediate
  // collection, so Person::age's Minimum<0>, Maximum<130> pair both
  // reach readConstraint, not just the one landing in the named V slot.
  for (size_t I = 1; I < Args.size(); ++I) {
    if (Args[I].getKind() == clang::TemplateArgument::Pack) {
      for (const clang::TemplateArgument &PackedArg : Args[I].pack_elements()) {
        std::optional<DeclaredConstraint> Constraint =
            readConstraint(Context, PackedArg);
        if (Constraint)
          Found.Constraints.push_back(Constraint.value());
      }
      continue;
    }
    std::optional<DeclaredConstraint> Constraint =
        readConstraint(Context, Args[I]);
    if (Constraint)
      Found.Constraints.push_back(Constraint.value());
  }
  return Found;
}

/// The single "recognized: ..." / "undetermined: ..." sentence for one
/// constraint, appended directly to the house diagnostic phrasing every
/// other refined/ unit's Message argument already uses for its own
/// determined/undetermined statements.
std::string constraintSentence(const DeclaredConstraint &Constraint) {
  if (const NumericBound *Bound = std::get_if<NumericBound>(&Constraint)) {
    std::string Side =
        Bound->BoundSide == NumericBound::Side::Lower ? "lower" : "upper";
    std::string Openness = Bound->Open ? "exclusive" : "inclusive";
    return "recognized: " + Side + " bound " + std::to_string(Bound->Threshold) +
           " (" + Openness + ")";
  }
  if (const EqualityConstraint *Eq = std::get_if<EqualityConstraint>(&Constraint)) {
    std::string Verb = Eq->Negated ? "not-equal-to " : "equal-to ";
    return "recognized: " + Verb + std::to_string(Eq->Threshold);
  }
  if (const SizeWindow *Size = std::get_if<SizeWindow>(&Constraint)) {
    std::string Side =
        Size->Bound.BoundSide == NumericBound::Side::Lower ? "lower" : "upper";
    std::string Openness = Size->Bound.Open ? "exclusive" : "inclusive";
    return "recognized: size " + Side + " bound " +
           std::to_string(Size->Bound.Threshold) + " (" + Openness + ")";
  }
  if (const PatternConstraint *Pattern = std::get_if<PatternConstraint>(&Constraint)) {
    return "recognized: pattern \"" + Pattern->RegexText + "\" named \"" +
           Pattern->Name + "\"";
  }
  if (const LiteralConstraint *Literal = std::get_if<LiteralConstraint>(&Constraint)) {
    return "recognized: literal set of " +
           std::to_string(Literal->Members.size()) + " member(s)";
  }
  if (const DeclaredConstructName *Name =
          std::get_if<DeclaredConstructName>(&Constraint)) {
    return "undetermined: composition-not-read (" + Name->Name +
           " reads validator-typed arguments, not yet recursed into by"
           " this unit)";
  }
  return "";
}

/// The int64 window a NumericBound constraint alone (never a
/// SizeWindow, which bounds the container's length rather than the
/// field's own value) seeds — an open bound seeds the tightest
/// INCLUSIVE window excluding the threshold, since SignedWindow
/// (WindowNarrowing.h) carries no open/closed flag of its own. This ±1
/// tightening is INTEGER arithmetic: seeding only proceeds when
/// UnderlyingType is itself an integer type (QualType::
/// isIntegerType()) — a `double`/`float`-typed Validator's own
/// NumericBound constraints are read and reported by
/// constraintSentence exactly the same as an integer one's, but this
/// function returns false for them rather than seeding a window,
/// because SignedWindow is an integer pair and the ±1 tightening
/// applied to a real-valued threshold would misstate the field's true
/// (continuous) open interval — worst case, invert Lo/Hi entirely
/// (ExclusiveMinimum<0> paired with ExclusiveMaximum<1> on a `double`
/// tightens to the int64 pair [1, 0], Lo > Hi, which is not a valid
/// window at all). Returns true when at least one NumericBound was
/// present but the underlying type was non-integer (the decline the
/// caller reports as "float-open-bound-window-not-seeded"); false
/// otherwise (either no NumericBound was present, or a window WAS
/// seeded).
bool declinesFloatWindowSeed(clang::QualType UnderlyingType,
                             clang::SourceRange Range, llvm::StringRef Sort,
                             const std::vector<DeclaredConstraint> &Constraints) {
  bool HasNumericBound = false;
  std::optional<int64_t> Lo;
  std::optional<int64_t> Hi;
  for (const DeclaredConstraint &Constraint : Constraints) {
    const NumericBound *Bound = std::get_if<NumericBound>(&Constraint);
    if (!Bound)
      continue;
    HasNumericBound = true;
    int64_t Threshold = Bound->Open
                            ? (Bound->BoundSide == NumericBound::Side::Lower
                                   ? Bound->Threshold + 1
                                   : Bound->Threshold - 1)
                            : Bound->Threshold;
    if (Bound->BoundSide == NumericBound::Side::Lower)
      Lo = Lo ? std::max(*Lo, Threshold) : Threshold;
    else
      Hi = Hi ? std::min(*Hi, Threshold) : Threshold;
  }
  if (!HasNumericBound)
    return false;
  // UnderlyingType is null for a bare rfl::Literal<...> field
  // (readValidator has no real Validator<T, ...> to read T from
  // there), but such a field's own Constraints can only ever be a
  // single LiteralConstraint — never a NumericBound — so this branch
  // is unreachable for that case; the null check stands as the
  // explicit guard against ever dereferencing an empty QualType.
  if (UnderlyingType.isNull() || !UnderlyingType->isIntegerType()) {
    // A CLOSED (or one-sided) real-valued bound is read at every
    // judgment site by declaredFloatWindow (DeclaredJudgment.cpp), so
    // nothing is left undetermined at the declaration itself and no
    // report is due; a closed two-sided window also records into the
    // float hover sink, the float twin of the integer record below.
    // Only an OPEN (Exclusive) real bound remains the judge's own
    // stated decline (no invented epsilon), so only that shape still
    // returns true for the caller's not-seeded sentence.
    bool AnyOpen = false;
    for (const DeclaredConstraint &Constraint : Constraints) {
      const NumericBound *Bound = std::get_if<NumericBound>(&Constraint);
      if (Bound && Bound->Open)
        AnyOpen = true;
    }
    if (AnyOpen)
      return true;
    if (Lo && Hi)
      recordRefinedFloatWindow(Range,
                               FloatWindow{static_cast<double>(*Lo),
                                           static_cast<double>(*Hi)},
                               Sort.str());
    return false;
  }
  if (Lo && Hi)
    recordRefinedWindow(Range, SignedWindow{*Lo, *Hi}, Sort.str());
  return false;
}

/// One RecursiveASTVisitor collecting every FieldDecl/ParmVarDecl/
/// VarDecl whose declared type reads as an rfl::Validator (directly,
/// through the Pattern alias, or as a bare Literal), walked over the
/// WHOLE TranslationUnitDecl — reflect-cpp's own real usage is a
/// struct's member field list at namespace/class scope, so this
/// collector is driven from TraverseDecl(TU) (checkDeclaredRefinements
/// below), never from a single function's body the way the other
/// refined/ units' collectors are.
class ValidatorCollector
    : public clang::RecursiveASTVisitor<ValidatorCollector> {
public:
  explicit ValidatorCollector(clang::ASTContext &Context) : Context(Context) {}

  bool VisitFieldDecl(clang::FieldDecl *Field) {
    visitOne(Field->getType(), Field->getSourceRange());
    return true;
  }
  bool VisitParmVarDecl(clang::ParmVarDecl *Param) {
    visitOne(Param->getType(), Param->getSourceRange());
    return true;
  }
  bool VisitVarDecl(clang::VarDecl *Var) {
    // RecursiveASTVisitor's WalkUpFromParmVarDecl calls WalkUpFromVarDecl
    // (hence VisitVarDecl) BEFORE calling VisitParmVarDecl — the
    // walk-up chain fires every ancestor's Visit* method, not just the
    // most-derived one. Every ParmVarDecl therefore reaches BOTH
    // VisitVarDecl and VisitParmVarDecl; this guard skips it here so
    // visitOne runs exactly once per parameter (in VisitParmVarDecl
    // above), leaving this branch for a plain local, static, or
    // member-initializer-list variable only.
    if (clang::isa<clang::ParmVarDecl>(Var))
      return true;
    visitOne(Var->getType(), Var->getSourceRange());
    return true;
  }

  void visitOne(clang::QualType QT, clang::SourceRange Range) {
    std::optional<DeclaredRefinement> Refinement = readValidator(Context, QT, Range);
    if (Refinement)
      Found.push_back(Refinement.value());
  }

  std::vector<DeclaredRefinement> Found;

private:
  clang::ASTContext &Context;
};

} // namespace

std::optional<DeclaredRefinement> readDeclaredValidator(clang::ASTContext &Context,
                                                          clang::QualType QT,
                                                          clang::SourceRange Range) {
  return readValidator(Context, QT, Range);
}

std::optional<SignedWindow>
declaredNumericWindow(clang::ASTContext &Context, clang::QualType UnderlyingType,
                       const std::vector<DeclaredConstraint> &Constraints) {
  std::optional<int64_t> Lo;
  std::optional<int64_t> Hi;
  bool Found = false;
  // The values an rfl::NotEqualTo<N> excludes. A hole in the middle of a
  // window is not a window, so an exclusion is applied only where it
  // moves an EDGE (`NotEqualTo<false>` on bool's own [0, 1] leaves
  // exactly [1, 1]) — the same edge-only reading applyComparisonBound's
  // BO_NE arm already takes over a flowing window.
  std::vector<int64_t> Excluded;
  for (const DeclaredConstraint &Constraint : Constraints) {
    if (const EqualityConstraint *Eq =
            std::get_if<EqualityConstraint>(&Constraint)) {
      Found = true;
      if (Eq->Negated) {
        Excluded.push_back(Eq->Threshold);
        continue;
      }
      // `rfl::EqualTo<N>` admits the single value N — it pins BOTH
      // sides, exactly what `Minimum<N>` and `Maximum<N>` together say.
      Lo = Lo ? std::max(*Lo, Eq->Threshold) : Eq->Threshold;
      Hi = Hi ? std::min(*Hi, Eq->Threshold) : Eq->Threshold;
      continue;
    }
    const NumericBound *Bound = std::get_if<NumericBound>(&Constraint);
    if (!Bound)
      continue;
    Found = true;
    int64_t Threshold = Bound->Open
                             ? (Bound->BoundSide == NumericBound::Side::Lower
                                    ? Bound->Threshold + 1
                                    : Bound->Threshold - 1)
                             : Bound->Threshold;
    if (Bound->BoundSide == NumericBound::Side::Lower)
      Lo = Lo ? std::max(*Lo, Threshold) : Threshold;
    else
      Hi = Hi ? std::min(*Hi, Threshold) : Threshold;
  }
  if (!Found)
    return std::nullopt;
  std::optional<SignedWindow> Window;
  if (Lo && Hi) {
    Window = SignedWindow{*Lo, *Hi};
  } else {
    std::optional<SignedWindow> TypeWindow =
        signedIntegerWindow(Context, UnderlyingType);
    if (!TypeWindow)
      return std::nullopt;
    Window = SignedWindow{Lo.value_or(TypeWindow->Lo),
                          Hi.value_or(TypeWindow->Hi)};
  }
  bool Changed = true;
  while (Changed && Window->Lo <= Window->Hi) {
    Changed = false;
    for (int64_t Value : Excluded) {
      if (Value == Window->Lo) {
        Window->Lo++;
        Changed = true;
      } else if (Value == Window->Hi) {
        Window->Hi--;
        Changed = true;
      }
    }
  }
  return Window;
}

void checkDeclaredRefinements(
    const clang::TranslationUnitDecl *TU,
    const std::function<void(clang::SourceLocation, llvm::StringRef)>
        &Report) {
  clang::ASTContext &Context = TU->getASTContext();
  ValidatorCollector Collector(Context);
  Collector.TraverseDecl(const_cast<clang::TranslationUnitDecl *>(TU));

  for (const DeclaredRefinement &Refinement : Collector.Found) {
    std::string Message =
        "recognized: rfl::Validator<" + Refinement.UnderlyingTypeSpelling +
        ", ...>";
    if (Refinement.Absent)
      Message += "; recognized: std::optional-wrapped (absent admitted, "
                 "worn out of band, never a set member)";

    for (const DeclaredConstraint &Constraint : Refinement.Constraints) {
      std::string Sentence = constraintSentence(Constraint);
      if (!Sentence.empty())
        Message += "; " + Sentence;
    }

    if (declinesFloatWindowSeed(Refinement.UnderlyingType, Refinement.Range,
                               Refinement.UnderlyingTypeSpelling,
                               Refinement.Constraints)) {
      Message +=
          "; undetermined: float-open-bound-window-not-seeded (an open "
          "(Exclusive) bound on a non-integer underlying type has no "
          "integer ±1 tightening and no invented epsilon, so no window is "
          "seeded for this field; closed and one-sided real-valued bounds "
          "are read at each judgment site by declaredFloatWindow)";
    }

    Report(Refinement.Range.getBegin(), Message);
  }
}

} // namespace clang::tidy::refined
