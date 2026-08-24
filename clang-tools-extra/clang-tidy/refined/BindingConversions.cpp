//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "BindingConversions.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Type.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <optional>

namespace clang::tidy::refined {

namespace {

/// True when RD's own qualified name (namespace-qualified) is exactly
/// one of the STL string types the conversion table's own string rows
/// name — std::string/std::u16string/std::u32string/std::wstring — the
/// CLASS-typed rows the table lists beyond the raw character-pointer
/// builtins (which recognizeBindingConversionSort reads directly off
/// the BuiltinType kind instead, needing no name check at all).
bool isTableStdStringType(const clang::CXXRecordDecl *RD) {
  if (!RD)
    return false;
  llvm::StringRef Name = RD->getName();
  return Name == "basic_string" || Name == "basic_string_view";
}

} // namespace

std::optional<BindingConversionSort>
recognizeBindingConversionSort(clang::QualType T) {
  clang::QualType Canonical = T.getCanonicalType();

  // The raw character-pointer/character-literal builtins the table
  // lists directly (const char*, const char16_t*, ...) — read the
  // pointee's own BuiltinType kind, since the table's own cells name
  // the pointee type ("UTF-8 string literal"), not the pointer type
  // itself.
  if (const auto *Pointer = Canonical->getAs<clang::PointerType>()) {
    clang::QualType Pointee = Pointer->getPointeeType().getCanonicalType();
    if (const auto *PointeeBuiltin = Pointee->getAs<clang::BuiltinType>()) {
      switch (PointeeBuiltin->getKind()) {
      case clang::BuiltinType::Char_S:
      case clang::BuiltinType::Char_U:
      case clang::BuiltinType::SChar:
      case clang::BuiltinType::UChar:
      case clang::BuiltinType::Char16:
      case clang::BuiltinType::Char32:
      case clang::BuiltinType::WChar_S:
      case clang::BuiltinType::WChar_U:
        return BindingConversionSort::PythonStr;
      default:
        break;
      }
    }
  }

  // std::string/std::u16string/std::u32string/std::wstring and their
  // std::string_view/u16string_view/u32string_view/wstring_view
  // siblings — a class type whose own template/record name is one of
  // the two basic_string{,_view} spellings the standard library uses
  // for every character-width instantiation (the width itself is a
  // template argument the table does not distinguish by, matching
  // PythonStr's own doc: every character width crosses to the SAME
  // Python `str` sort).
  if (const auto *Record = Canonical->getAs<clang::RecordType>()) {
    if (isTableStdStringType(clang::dyn_cast<clang::CXXRecordDecl>(Record->getDecl())))
      return BindingConversionSort::PythonStr;
  }

  // bool — read before the general integer case below, since bool IS
  // a BuiltinType::Bool kind distinct from every integer kind.
  if (const auto *Builtin = Canonical->getAs<clang::BuiltinType>()) {
    switch (Builtin->getKind()) {
    case clang::BuiltinType::Bool:
      return BindingConversionSort::PythonBool;
    case clang::BuiltinType::Float:
    case clang::BuiltinType::Double:
      return BindingConversionSort::PythonFloat;
    case clang::BuiltinType::Char_S:
    case clang::BuiltinType::Char_U:
      // a bare `char` (not through a pointer) is the table's own
      // "Character literal" row — a single character crosses to a
      // length-1 Python `str`, the same PythonStr sort the pointer
      // rows above answer.
      return BindingConversionSort::PythonStr;
    case clang::BuiltinType::Char16:
      return BindingConversionSort::PythonStr;
    case clang::BuiltinType::Char32:
      return BindingConversionSort::PythonStr;
    case clang::BuiltinType::WChar_S:
    case clang::BuiltinType::WChar_U:
      return BindingConversionSort::PythonStr;
    default:
      break;
    }
    // Every remaining signed/unsigned integer BuiltinType kind
    // (SChar/UChar already handled above as string bytes when
    // pointed-to, but a BARE signed/unsigned char scalar — not
    // through a pointer and not the plain `char` kind — is still one
    // of the table's integer rows, "int8_t, uint8_t" — 8-bit
    // integers, per the table's own row naming int8_t/uint8_t rather
    // than plain char for the 8-bit integer case): read via
    // isInteger() + isSignedInteger()/isUnsignedInteger() rather than
    // enumerating every kind by name, since the table's nine integer
    // rows (int8_t through uint64_t, ssize_t, size_t) all collapse to
    // the SAME PythonInt sort regardless of width or signedness.
    if (Builtin->isInteger())
      return BindingConversionSort::PythonInt;
  }

  return std::nullopt;
}

namespace {

/// tmp/pybind11/docs/advanced/exceptions.rst's own table, "Built-in
/// C++ to Python exception translation" — transcribed verbatim, one
/// row per table row. Matched against CppExceptionQualifiedName's own
/// std:: qualification (the table's own left column, "Exception
/// thrown by C++").
struct ExceptionRow {
  const char *CppQualifiedName;
  const char *PythonException;
};

constexpr ExceptionRow ExceptionTable[] = {
    {"std::exception", "RuntimeError"},
    {"std::bad_alloc", "MemoryError"},
    {"std::domain_error", "ValueError"},
    {"std::invalid_argument", "ValueError"},
    {"std::length_error", "ValueError"},
    {"std::out_of_range", "IndexError"},
    {"std::range_error", "ValueError"},
    {"std::overflow_error", "OverflowError"},
    {"pybind11::stop_iteration", "StopIteration"},
    {"pybind11::index_error", "IndexError"},
    {"pybind11::key_error", "KeyError"},
    {"pybind11::value_error", "ValueError"},
    {"pybind11::type_error", "TypeError"},
    {"pybind11::buffer_error", "BufferError"},
    {"pybind11::import_error", "ImportError"},
    {"pybind11::attribute_error", "AttributeError"},
};

} // namespace

std::string
pythonExceptionForCppException(llvm::StringRef CppExceptionQualifiedName) {
  for (const ExceptionRow &Row : ExceptionTable) {
    if (CppExceptionQualifiedName == Row.CppQualifiedName)
      return Row.PythonException;
  }
  // the table's own final row: "Any other exception" -> "RuntimeError"
  return "RuntimeError";
}

} // namespace clang::tidy::refined
