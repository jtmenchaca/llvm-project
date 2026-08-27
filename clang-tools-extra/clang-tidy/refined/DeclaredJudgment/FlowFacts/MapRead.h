//
// An ASSOCIATIVE container's set has the same two halves a sequence's
// has, named differently: a MAPPED-VALUE read (`m.at(k)`, `m[k]`,
// `it->second`, a structured binding's second name) and a SIZE read
// (`m.size()`, `m.count(k)`). Neither was a shape any transfer arm
// read, so a construction whose whole flowing value was one of them
// answered no window and went undetermined — every A8 row's own
// `return Age{m.at("a")}`.
//
// Both readers take the same two steps every other pure-read reader
// takes: seed from the read's OWN declared type (the mapped type, or
// size_type's non-negative range), then narrow by every enclosing guard
// conjunct that names the SAME read.
//
// The mapped-value seed is the honest one. [map.access]
// (specifications/cpp/source/containers.tex lines 11973-11987) gives
// `at(x)` "A reference to the mapped_type corresponding to x in *this",
// throwing out_of_range when no such element is present; unordered_map
// (lines 13966-13995) and flat_map (lines 17816-17843) state the same.
// So the value read is one of the container's stored mapped values, and
// what every such value satisfies is the mapped TYPE's own set — a
// declared refinement's window where the mapped type is one
// (`std::map<std::string, Age>`), the plain integer range otherwise.
//
// A key-presence guard (`m.contains(k)`, `m.count(k) > 0`,
// `m.find(k) != m.end()`) settles that the lookup finds an element. It
// states nothing about that element's MAGNITUDE, so it leaves this
// window whole — it is what makes the read well-defined, not what
// bounds it.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_MAPREAD_H
#define LLVM_CLANG_TOOLS_EXTRA_CLANG_TIDY_REFINED_DECLAREDJUDGMENT_FLOWFACTS_MAPREAD_H

#include "DeclaredJudgment/ConstructionSite.h"
#include "WindowNarrowing.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/Type.h"
#include "clang/Basic/SourceLocation.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringRef.h"
#include <optional>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

/// One read of a mapped value over a NAMED associative receiver.
///
/// Four spellings name the same thing and are all read here:
///
///   - `m.at(k)` — [map.access]'s own reference to the mapped value.
///   - `m[k]` — "Equivalent to: return try_emplace(x).first->second;"
///     (containers.tex line 11943), the same mapped value, inserting a
///     value-initialized one when the key is absent.
///   - `it->second` where `it` is a local bound from `m.find(k)` or
///     from `m.try_emplace(...).first` — the pair's second member is
///     the mapped value ([associative.reqmts]: value_type is
///     `pair<const key_type, mapped_type>`).
///   - `entries[i].second` over a vector of the map's own value_type.
///
/// Container is nullptr when E is not one of them.
///
/// The KEY is deliberately not carried. Two reads at different keys
/// name different values, so no guard on one is folded into another:
/// only reads whose key expression is syntactically the same literal
/// are treated as the same read, which is what KeyLiteral records. A
/// variable key (`m.at(k)`) leaves it empty and no per-read guard
/// folds — the mapped type's own set is then the whole answer, which is
/// exactly what the clause states about a lookup at an unknown key.
struct MapValueRead {
  const clang::ValueDecl *Container = nullptr;
  /// The mapped value's own type, taken from the read's result — what
  /// the read can hold before any guard narrows it.
  clang::QualType MappedType;
  /// The key when it is a string or integer literal, for deciding
  /// whether two reads name the same value. Empty when the key is not a
  /// literal.
  std::string KeyLiteral;
  /// True when the key was a literal at all.
  bool KeyIsLiteral = false;
  /// The key EXPRESSION as written, kept even when it is not a literal.
  ///
  /// [associative.reqmts] (specifications/cpp/source/containers.tex lines
  /// 2686-2695) defines equivalence of keys by the comparison object:
  /// "two keys k1 and k2 are considered to be equivalent if for the
  /// comparison object comp, comp(k1, k2) == false && comp(k2, k1) ==
  /// false", and line 2703 adds that comp on two keys in the same
  /// container "shall always return the same value". So two lookups whose
  /// key expressions evaluate to the SAME key value name one element,
  /// literal or not — and a VARIABLE key whose spelling is identical,
  /// whose operands are pure reads, and which nothing writes between the
  /// two lookups does evaluate to the same value. Carrying the expression
  /// is what lets isSameMapKeyExpr decide that; the KeyLiteral fields
  /// above stay the fast path for the spellings that pin a key outright.
  const clang::Expr *KeyExpr = nullptr;
  /// The field read off the mapped value, when the flowing value is
  /// `m.at(k).value_` rather than `m.at(k)` — a refined mapped type's
  /// own stored value. nullptr for a bare mapped read.
  const clang::ValueDecl *Field = nullptr;
};

/// The mapped-value read E designates, or a Container-null result when
/// E is not that shape. Body is consulted to resolve an `it->second`
/// read back to the map its iterator was bound from.
MapValueRead mapValueTarget(const clang::Expr *E,
                            const clang::CompoundStmt *Body);

/// Read's flowing window: the MAPPED type's own set ([map.access] — the
/// value is one of the container's stored mapped values, so the mapped
/// type bounds it), narrowed by every `Read <op> literal` conjunct among
/// the TRUE enclosing facts that names this same read.
///
/// A LOCAL map a statement before the read has written holds whatever
/// that statement put there, so the same rule the sequence reader
/// follows applies: the plain mapped-type range is not a set the program
/// proved, and only the mapped type's own DECLARED refinement — which
/// holds whatever is written, because the type says so — or a guard
/// naming this read still speaks. With neither, this declines. A
/// PARAMETER map is left alone: no statement in this body established
/// its contents, so its declared mapped type is the honest bound.
///
/// Whether the key is PRESENT is a separate question ([map.access]
/// throws out_of_range when it is not); this reader answers only what
/// values the mapped position can hold.
std::optional<SignedWindow>
mapValueWindow(clang::ASTContext &Context, const MapValueRead &Read,
               const std::vector<GuardFact> &EnclosingConditions,
               const clang::CompoundStmt *Body, clang::SourceLocation UseLoc);

/// The VALUE expression the last `Container[Key] = expr` before UseLoc
/// stored, or nullptr when no such write is readable.
///
/// [map.access] makes `m[k]` a reference to the mapped value at k, so an
/// assignment through it stores exactly that expression's value at that
/// key — and [expr.ass] makes the stored value the right operand's. A
/// later read at the SAME key therefore answers what the write put
/// there, which is a tighter and truer statement than the mapped type's
/// own range: `std::map<std::string, int> m; m["a"] = 200;` then
/// `m.at("a")` is exactly 200, not all of int.
///
/// Only a LITERAL key is read: two writes name the same element only
/// when both name the same key, and a variable key cannot be compared
/// for that. A write at a variable key, or any other statement that can
/// reach the container's contents (an erase, a clear, the map handed to
/// a function by non-const reference), makes the read unreadable and
/// this answers nullptr rather than a stale value.
const clang::Expr *lastWriteToKey(const clang::Stmt &Body,
                                  const clang::ValueDecl &Container,
                                  llvm::StringRef Key,
                                  clang::SourceLocation UseLoc,
                                  const clang::SourceManager &SM);

/// The map a local map was COPY-CONSTRUCTED from, or nullptr.
///
/// `std::map<K, V> cloned{m}` invokes the copy constructor, which
/// [container.requirements.general]'s own table leaves satisfying
/// `u == v` — and that equality means the two hold the same elements. So
/// every question about the copy's contents has the source's answer, and
/// a caller reading a key's stored value redirects the read to the
/// source rather than finding no write on the copy and declining.
///
/// Callers ask this alongside lastWriteToKey, since it is the WRITE that
/// states a value and the copy has none of its own — A8.xfer.clone's
/// `std::map<std::string, int> cloned{m}; cloned.at("a")` derived
/// nothing for exactly that reason.
///
/// nullptr unless the initializer is one argument naming one container
/// of the same type. A range construction, an entry list, or a
/// conversion is a different shape with a different reader.
const clang::ValueDecl *mapCopySource(const clang::ValueDecl *Container);

/// Every KEY a local map's `m[k] = v` writes named, in the order a
/// std::map iterates them.
///
/// [associative.reqmts] makes an ordered associative container's
/// iteration follow its comparison object, and [map.overview] fixes that
/// comparison as `less<Key>` by default — so the keys come back SORTED,
/// which is the order a range-for over the map visits them and therefore
/// the order a loop pushing keys into a sequence leaves them in.
///
/// Answers std::nullopt unless every write names a STRING LITERAL key
/// and nothing else in the body can reach the container's contents. A
/// variable key, an erase, a merge, or the map handed out by non-const
/// reference all mean the key set this body wrote is not the key set the
/// read sees, and stating one anyway would claim a set the program does
/// not prove.
std::optional<std::vector<std::string>>
literalKeysOfLocalMap(const clang::Stmt &Body, const clang::ValueDecl &Container,
                      clang::SourceLocation UseLoc,
                      const clang::SourceManager &SM);

/// How many elements a LOCAL associative container this body built from
/// nothing holds — exactly, or std::nullopt.
///
/// [map.access] gives `operator[]` the effect of inserting a value_type
/// at a key that is absent, and [associative.reqmts] admits at most one
/// element with a given key, so a container default-constructed empty
/// and then written only at literal keys ends up with one element per
/// DISTINCT key written and no others. Its count is that many.
///
/// std::nullopt for a container that did not start empty (a parameter, a
/// range construction), for one whose writes literalKeysOfLocalMap
/// declines to read, and for one anything else in the body can reach.
///
/// Exported because a container's LENGTH is asked in two places: the
/// count read itself (`m.size()`), and a loop over the container that
/// appends one element per entry, whose own count is the map's.
std::optional<int64_t> localMapElementCount(const clang::Stmt &Body,
                                            const clang::ValueDecl &Container,
                                            clang::SourceLocation UseLoc,
                                            const clang::SourceManager &SM);

/// One `*s.begin()` element read over a NAMED associative SET receiver
/// — `std::set`, `std::unordered_set`, `std::flat_set`, and their multi
/// twins. [associative.reqmts] makes a set's `value_type` its own key
/// type, and [container.reqmts] gives `begin()` an iterator to the first
/// element, so the dereference reads one STORED element and the set's
/// element type is what bounds it.
///
/// A `!s.empty()` guard settles that the dereference is well-defined
/// (there IS a first element); it states nothing about that element's
/// magnitude, so it leaves the window whole — the same division
/// [map.access]'s presence guard takes.
///
/// Container is nullptr when E is not that shape.
struct SetElementRead {
  const clang::ValueDecl *Container = nullptr;
  /// The field read off the element, for a refined element type's own
  /// stored value. nullptr for a bare element read.
  const clang::ValueDecl *Field = nullptr;
};

/// The `*s.begin()` read E designates, or a Container-null result when E
/// is not that shape. `*s.rbegin()` and the `cbegin`/`crbegin`
/// spellings read alike: each names one stored element, and this reader
/// answers what any element can hold rather than which one it is.
SetElementRead setElementTarget(const clang::Expr *E);

/// Read's flowing window: the SET's own element type range (a declared
/// refinement's window when the element type is one), narrowed by every
/// conjunct among the TRUE enclosing facts that names this same read.
///
/// The same written-local rule the mapped reader follows applies: a
/// LOCAL set a statement before the read has written holds what that
/// statement put there, so only the element type's own DECLARED
/// refinement or a guard naming this read still speaks.
std::optional<SignedWindow>
setElementWindow(clang::ASTContext &Context, const SetElementRead &Read,
                 const std::vector<GuardFact> &EnclosingConditions,
                 const clang::CompoundStmt *Body, clang::SourceLocation UseLoc);

/// The associative container a `m.size()` or `m.count(k)` read names, or
/// nullptr when E is not that shape. Read through WRITTEN casts as well
/// as implicit ones, since a size_type result reaches an int32_t
/// declared position through a `static_cast`.
///
/// Both are counts. [container.reqmts] gives `c.size()` "the number of
/// elements in the container"; `m.count(k)` counts the elements with
/// that key, which for a UNIQUE-key container (map, unordered_map,
/// flat_map) is 0 or 1 — a set this reader states exactly.
const clang::ValueDecl *mapCountTarget(const clang::Expr *E);

/// True when the LAST statement in Body before UseLoc that can affect
/// Container's element count is `Container.clear()`, with nothing
/// disturbing the container in between that call and UseLoc.
///
/// [container.reqmts] (containers.tex line 597) gives `clear()` the
/// effect "erases all elements in the container", and its own
/// postcondition leaves `size() == 0`. So a `size()` read that follows
/// a clear with no intervening write reads exactly the count that
/// clause states, whatever the container held on entry — a parameter's
/// unstated starting size does not matter, because clear replaces it
/// outright.
///
/// The disturbance rule is the one lastWriteToKey and
/// literalKeysOfLocalMap already hold: any member call that is not a
/// pure reader (size, empty, count, contains, find, the iterator
/// accessors, at), the container passed to another call by non-const
/// access, or its address taken, invalidates the fact. Two clears in a
/// row are still exactly the last one's postcondition — both being
/// clear, the walk simply keeps the later.
bool lastMutationIsClear(const clang::Stmt &Body,
                         const clang::ValueDecl &Container,
                         clang::SourceLocation UseLoc,
                         const clang::SourceManager &SM);

/// True when the LAST statement in Body before UseLoc that can affect
/// Container's elements is `Container.insert(Key)` naming the SAME
/// value KeyRead does, with nothing disturbing the container or the
/// key's own operands in between that insert and UseLoc.
///
/// [set.modifiers] (containers.tex, the associative unique-insert
/// clause shared with map/set) gives `insert(x)` the effect "Inserts x
/// if and only if there is no element in the container with key
/// equivalent to the key of x" and the postcondition either way leaves
/// an element equivalent to x present. [associative.reqmts] then admits
/// at most one such element for a UNIQUE-key container, so
/// `count(key-of-x)` immediately afterward, at the SAME unmodified x,
/// is exactly one.
///
/// Key identity uses the same two-tier comparison mapValueTarget's
/// sibling isSameMapValueRead relies on: an identical literal spelling,
/// or — for a variable — identical source text, a PURE read, and
/// nothing written to its operands between the insert and UseLoc. Both
/// are what [associative.reqmts]'s equivalence clause needs to hold of
/// two evaluations of the same expression.
bool lastMutationIsInsertOfKey(const clang::CompoundStmt &Body,
                               const clang::ValueDecl &Container,
                               const clang::Expr &KeyRead,
                               clang::SourceLocation UseLoc,
                               const clang::ASTContext &Context);

/// `m.size()`'s or `m.count(k)`'s flowing window.
///
/// A `count` on a unique-key container is {0, 1}: [associative.reqmts]
/// makes the key unique, so no more than one element compares equal to
/// k. On a multimap it is size_type's own non-negative range.
///
/// A `size()` is size_type's non-negative range, narrowed by every
/// enclosing conjunct naming the same read — and by `!m.empty()`, which
/// [container.reqmts] makes exactly "length >= 1". When NO guard touches
/// it, that seed is the type range and states nothing about the count
/// this program built, so the read declines rather than serving it.
///
/// IsCount says which of the two E was, as mapCountTarget classified it.
///
/// Body and UseLoc are what the count is DERIVED from before any guard is
/// consulted: a local map default-constructed empty and then written only
/// at literal keys holds exactly those distinct keys
/// ([map.access] inserts a key that is absent, and [associative.reqmts]
/// admits at most one element per key), so its size is how many distinct
/// keys the writes named. That is a derived set rather than a type range,
/// so it flows where the untouched seed correctly declines. A null Body
/// reads exactly as it did before.
std::optional<SignedWindow>
mapCountWindow(clang::ASTContext &Context, const clang::Expr *E,
               const clang::ValueDecl *Container,
               const std::vector<GuardFact> &EnclosingConditions,
               const clang::CompoundStmt *Body = nullptr,
               clang::SourceLocation UseLoc = {});

} // namespace declared_judgment
} // namespace clang::tidy::refined

#endif
