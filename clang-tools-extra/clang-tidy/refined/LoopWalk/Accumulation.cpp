#include "LoopWalk/Accumulation.h"
#include "WindowNarrowing.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Casting.h"
#include <cstdint>
#include <optional>
#include <string>

namespace clang::tidy::refined {
namespace loop_walk {

const std::string TopStateWire = R"({"top":true})";

namespace {

/// True when E is exactly `<Total> / <anything>` — a division whose
/// LHS names Total, the same shape isRelationalDivision
/// (relational_accumulation.go) reads before its own length-node
/// check; this unit's caller separately confirms the RHS names the
/// loop's own bound, so this reader only has to recognize "a division
/// of Total" to drive the exactly-once count below.
bool isDivisionOfTotal(const clang::Expr *E, const clang::VarDecl *Total) {
  const auto *Bin = clang::dyn_cast<clang::BinaryOperator>(
      E->IgnoreParenImpCasts());
  if (!Bin || Bin->getOpcode() != clang::BO_Div)
    return false;
  const auto *Numerator = clang::dyn_cast<clang::DeclRefExpr>(
      Bin->getLHS()->IgnoreParenImpCasts());
  return Numerator && Numerator->getDecl() == Total;
}

} // namespace

const clang::CompoundAssignOperator *
singleAccumulationStatement(const clang::Stmt *Body,
                             const clang::VarDecl *Total) {
  const auto *Compound = clang::dyn_cast<clang::CompoundStmt>(Body);
  if (!Compound || Compound->size() != 1)
    return nullptr;
  const auto *OnlyExpr =
      clang::dyn_cast<clang::Expr>(*Compound->body_begin());
  if (!OnlyExpr)
    return nullptr;
  const auto *CAO = clang::dyn_cast<clang::CompoundAssignOperator>(
      OnlyExpr->IgnoreParenImpCasts());
  if (!CAO || CAO->getOpcode() != clang::BO_AddAssign)
    return nullptr;
  const auto *Target = clang::dyn_cast<clang::DeclRefExpr>(
      CAO->getLHS()->IgnoreParenImpCasts());
  if (!Target || Target->getDecl() != Total)
    return nullptr;
  return CAO;
}

const clang::BinaryOperator *divisionsOfTotalIn(const clang::Expr *Expression,
                                                 const clang::VarDecl *Total,
                                                 int *CountOut) {
  struct Visitor : clang::RecursiveASTVisitor<Visitor> {
    const clang::VarDecl *Total;
    const clang::BinaryOperator *Found = nullptr;
    int Count = 0;

    // A lambda, or a class/struct declared inline (a local aggregate
    // literal's own type, e.g.), is a SEPARATE scope: a division
    // inside either runs an unstated number of times from this walk's
    // own point of view. Overriding Traverse* and returning true
    // WITHOUT calling the base traversal on the node's own body is
    // what skips descending into it while still continuing the walk
    // over the rest of the tree.
    bool TraverseLambdaExpr(clang::LambdaExpr *) { return true; }
    bool TraverseCXXRecordDecl(clang::CXXRecordDecl *) { return true; }

    bool VisitBinaryOperator(clang::BinaryOperator *BO) {
      if (isDivisionOfTotal(BO, Total)) {
        if (!Found)
          Found = BO;
        Count++;
      }
      return true;
    }
  };
  Visitor V;
  V.Total = Total;
  V.TraverseStmt(const_cast<clang::Expr *>(Expression));
  *CountOut = V.Count;
  return V.Found;
}

bool termReadsCounterOnly(const clang::Expr *Term,
                          const clang::VarDecl *Counter) {
  Term = Term->IgnoreParenImpCasts();
  if (clang::isa<clang::IntegerLiteral>(Term))
    return true;
  if (const auto *Ref = clang::dyn_cast<clang::DeclRefExpr>(Term))
    return Ref->getDecl() == Counter;
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Term)) {
    return termReadsCounterOnly(BO->getLHS(), Counter) &&
           termReadsCounterOnly(BO->getRHS(), Counter);
  }
  if (const auto *UO = clang::dyn_cast<clang::UnaryOperator>(Term))
    return termReadsCounterOnly(UO->getSubExpr(), Counter);
  return false;
}

std::string lowerTermEffect(const clang::Expr *Term) {
  Term = Term->IgnoreParenImpCasts();
  if (const auto *IL = clang::dyn_cast<clang::IntegerLiteral>(Term)) {
    int64_t V = IL->getValue().getSExtValue();
    return R"({"set":{"forms":[{"form":"oneOf","w":[{"num":)" +
           std::to_string(V) + R"(,"exp":0}]}]},"undef":false,"null":false,)"
           R"("nan":false})";
  }
  if (clang::isa<clang::DeclRefExpr>(Term))
    return R"({"var":1})"; // the counter rides the fixed element slot
  if (const auto *BO = clang::dyn_cast<clang::BinaryOperator>(Term)) {
    // `i * i` (the SAME source read on both sides) is the one
    // structural square this unit recognizes, mirrored from
    // LoopEffectSquare's own "one variable read twice" reading — every
    // other binary shape lowers as an ordinary binary effect over its
    // own two operands.
    if (BO->getOpcode() == clang::BO_Mul) {
      const auto *L = clang::dyn_cast<clang::DeclRefExpr>(
          BO->getLHS()->IgnoreParenImpCasts());
      const auto *R = clang::dyn_cast<clang::DeclRefExpr>(
          BO->getRHS()->IgnoreParenImpCasts());
      if (L && R && L->getDecl() == R->getDecl())
        return R"({"sq":1})";
    }
    const char *Op = nullptr;
    switch (BO->getOpcode()) {
    case clang::BO_Add:
      Op = "binary64.add";
      break;
    case clang::BO_Sub:
      Op = "binary64.sub";
      break;
    case clang::BO_Mul:
      Op = "binary64.mul";
      break;
    default:
      return "";
    }
    return std::string(R"({"op":")") + Op +
           R"(","A":)" + lowerTermEffect(BO->getLHS()) +
           R"(,"B":)" + lowerTermEffect(BO->getRHS()) + "}";
  }
  return "";
}

std::string stateWireOfWindow(const SignedWindow &Window) {
  return R"({"set":)" + windowWire(Window.Lo, Window.Hi) +
         R"(,"undef":false,"null":false,"nan":false})";
}

std::optional<SignedWindow> walkAnswerWindow(const std::string &Raw,
                                             int SlotIndex) {
  // find the SlotIndex-th element of the top-level "states" array by
  // counting brace depth — the wire is built by this same Module, so
  // its shape (one flat array of state objects, none nested inside
  // another's own top-level object beyond its own "set" field) is
  // known, not guessed.
  size_t StatesAt = Raw.find("\"states\":[");
  if (StatesAt == std::string::npos)
    return std::nullopt;
  size_t Pos = StatesAt + std::string("\"states\":[").size();
  int Depth = 0;
  int Seen = 0;
  size_t ElementStart = Pos;
  for (size_t I = Pos; I < Raw.size(); ++I) {
    char C = Raw[I];
    if (C == '{') {
      if (Depth == 0)
        ElementStart = I;
      Depth++;
    } else if (C == '}') {
      Depth--;
      if (Depth == 0) {
        if (Seen == SlotIndex) {
          std::string Element = Raw.substr(ElementStart, I - ElementStart + 1);
          if (Element.find("\"top\":true") != std::string::npos)
            return std::nullopt;
          auto readNum = [&](size_t At,
                              size_t PrefixLen) -> std::optional<int64_t> {
            size_t Start = At + PrefixLen;
            size_t End = Element.find(',', Start);
            size_t CloseBrace = Element.find('}', Start);
            if (End == std::string::npos ||
                (CloseBrace != std::string::npos && CloseBrace < End))
              End = CloseBrace;
            if (End == std::string::npos)
              return std::nullopt;
            // getAsInteger returns true ON FAILURE and never throws —
            // this codebase builds with exceptions disabled, so every
            // numeric parse here goes through it rather than std::stoll.
            int64_t Value = 0;
            if (llvm::StringRef(Element)
                    .substr(Start, End - Start)
                    .getAsInteger(10, Value))
              return std::nullopt;
            return Value;
          };
          const std::string AtLeastPrefix = R"("form":"atLeast","a":{"num":)";
          const std::string AtMostPrefix = R"("form":"atMost","a":{"num":)";
          size_t AtLeastAt = Element.find(AtLeastPrefix);
          size_t AtMostAt = Element.find(AtMostPrefix);
          if (AtLeastAt != std::string::npos && AtMostAt != std::string::npos) {
            std::optional<int64_t> Lo =
                readNum(AtLeastAt, AtLeastPrefix.size());
            std::optional<int64_t> Hi = readNum(AtMostAt, AtMostPrefix.size());
            if (Lo && Hi)
              return SignedWindow{*Lo, *Hi};
            return std::nullopt;
          }
          // the exactly-certified-point answer: a single-element oneOf
          const std::string OneOfPrefix = R"("form":"oneOf","w":[{"num":)";
          size_t OneOfAt = Element.find(OneOfPrefix);
          if (OneOfAt != std::string::npos) {
            std::optional<int64_t> V = readNum(OneOfAt, OneOfPrefix.size());
            if (V)
              return SignedWindow{*V, *V};
          }
          return std::nullopt;
        }
        Seen++;
      }
    } else if (C == ']' && Depth == 0) {
      break;
    }
  }
  return std::nullopt;
}

} // namespace loop_walk
} // namespace clang::tidy::refined
