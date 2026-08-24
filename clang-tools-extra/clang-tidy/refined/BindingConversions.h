//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// docs/product/src/data/ext.ts's ext.4 row: "The binding framework's
// CONVERSION rules, transcribed once, inherited by every module built
// on it." pybind11 is the reference binding framework
// (python-c-extension-boundary.md names it, alongside PyO3/napi-rs, as
// "every pybind11/PyO3/napi-rs module has the same links"; pybind11 is
// the one vendored under tmp/pybind11 at time of writing — no
// nanobind checkout is vendored, so nanobind's own table is not
// transcribed here; nanobind's conversion rules are a documented
// future sibling table, not invented from memory).
//
// The table below is transcribed, once, from pybind11's own committed
// documentation: tmp/pybind11/docs/advanced/cast/overview.rst's
// "List of all builtin conversions" table (the file's own
// `.. _conversion_table:` anchor) — every scalar row (the container/
// STL/Eigen rows are declared but not yet consumed by any reader; see
// BindingConversionSort's own doc). This is PYBIND11's documentation
// of ITS OWN behavior, the same standing python-c-extension-
// boundary.md gives PyTorch's own source for the PythonArgParser
// grammar — a citation to the framework's own stated semantics, not a
// derivation this checker invents.
//
// A module built with PYBIND11_MODULE inherits this table exactly:
// every bound function's argument-parser/return-boxing behavior for
// the C++ types below is pybind11's OWN conversion, never a
// per-module election, so this table is transcribed ONCE and read by
// every recognized pybind11-family binding site — the "binding
// frameworks become reference shapes in the map" property
// python-c-extension-boundary.md's own §"genuinely new" section names.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_REFINED_BINDINGCONVERSIONS_H
#define LLVM_CLANG_TOOLS_EXTRA_REFINED_BINDINGCONVERSIONS_H

#include "clang/Basic/LLVM.h"
#include "llvm/ADT/StringRef.h"
#include <optional>
#include <string>

namespace clang {
class QualType;
} // namespace clang

namespace clang::tidy::refined {

/// The Python-side sort a bound C++ scalar type crosses to, per
/// pybind11's own conversion table
/// (tmp/pybind11/docs/advanced/cast/overview.rst, "List of all
/// builtin conversions"). Only the SCALAR rows this checker's own
/// abstract domain already has a sort for are named — the table's
/// container/STL rows (std::vector, std::map, std::optional, ...) and
/// Eigen rows are declared in the source table but have no
/// BindingConversionSort member yet, since this checker's own C++
/// window-narrowing has no element-window story for a container
/// argument today (the same ceiling FactExport.cpp's own doc names
/// for a container parameter: "OMITS THE WHOLE FUNCTION").
enum class BindingConversionSort {
  /// int8_t/uint8_t/int16_t/uint16_t/int32_t/uint32_t/int64_t/
  /// uint64_t/ssize_t/size_t — every fixed-width or platform-sized
  /// integer row in the table crosses to Python's single unbounded
  /// `int`; pybind11 does not preserve the C++ side's own width or
  /// signedness as a distinct Python type (there is only one Python
  /// integer type), so this sort answers "int" for all nine table
  /// rows uniformly, table's own "8-bit/16-bit/32-bit/64-bit integers"
  /// / "Platform-dependent size" descriptions.
  PythonInt,
  /// float, double — the table's "Floating point types" row; both
  /// C++ types cross to Python's single `float` (binary64), the same
  /// no-width-distinction collapse PythonInt makes for integers.
  PythonFloat,
  /// bool — the table's "Two-state Boolean type" row; crosses to
  /// Python's `bool`.
  PythonBool,
  /// char, char16_t, char32_t, wchar_t, const char*, const char16_t*,
  /// const char32_t*, const wchar_t*, std::string, std::u16string,
  /// std::u32string, std::wstring, std::string_view (and the
  /// char16_t/char32_t/wchar_t string_view specializations) — every
  /// character/string row in the table crosses to Python's single
  /// `str` type (a Unicode string; pybind11 does the UTF-8/UTF-16/
  /// UTF-32/wide encoding conversion internally, per the table's own
  /// "STL dynamic UTF-8 string" / "Wide string literal" descriptions
  /// — the WIRE sort on the Python side is uniformly "str" regardless
  /// of which C++ character width crossed).
  PythonStr,
};

/// The table's own row, verbatim: CppType is the exact spelling the
/// overview.rst table cell states (used only for the doc comment's own
/// cross-reference; recognizeBindingConversionSort below reads the
/// clang::QualType directly rather than string-matching this spelling).
struct BindingConversionRow {
  const char *CppType;
  BindingConversionSort Sort;
};

/// Recognizes T as one of the table's own scalar rows and answers its
/// crossing sort — std::nullopt for a container/STL/class type (the
/// table's own un-modeled rows) or any type the table does not name at
/// all. Reads T's canonical BuiltinType kind (mirrors FactExport.cpp's
/// own floatReturnSort, restated over the full scalar table rather
/// than double/float alone) plus a std::string/std::string_view
/// RecordType/TemplateSpecializationType name check for the string
/// rows the table lists beyond the raw character-pointer builtins.
std::optional<BindingConversionSort>
recognizeBindingConversionSort(clang::QualType T);

/// docs/product/src/data/ext.ts's ext.5 row, the EXCEPTION half:
/// "ALIASING and the EXCEPTION channel across the in-process
/// boundary." pybind11's own built-in C++ -> Python exception
/// translation table (tmp/pybind11/docs/advanced/exceptions.rst,
/// "Built-in C++ to Python exception translation") — every
/// std::exception subclass pybind11 recognizes by name translates to
/// a NAMED Python exception type at the boundary; any OTHER C++
/// exception (a type the table does not name) still crosses, but
/// translates to the catch-all `RuntimeError` per the table's own
/// final row ("Any other exception" -> "RuntimeError"). Returns the
/// table's OWN Python exception type name for CppExceptionQualifiedName
/// (e.g. "std::out_of_range" -> "IndexError"), or "RuntimeError" for
/// any name the table does not list — this function never answers "no
/// translation happens," since pybind11's own HANDLE_TH_ERRORS-shaped
/// wrapper (the mechanism python-c-extension-boundary.md's own
/// "genuinely new" section names) translates EVERY C++ exception that
/// reaches a bound function's boundary, unconditionally.
std::string
pythonExceptionForCppException(llvm::StringRef CppExceptionQualifiedName);

} // namespace clang::tidy::refined

#endif // LLVM_CLANG_TOOLS_EXTRA_REFINED_BINDINGCONVERSIONS_H
