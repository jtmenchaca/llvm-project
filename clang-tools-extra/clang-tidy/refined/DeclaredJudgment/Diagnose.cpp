#include "DeclaredJudgment/Diagnose.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/Support/Casting.h"
#include <algorithm>
#include <cctype>
#include <string>
#include <vector>

namespace clang::tidy::refined {
namespace declared_judgment {

std::optional<LengthWindow>
declaredLengthWindow(const std::vector<DeclaredConstraint> &Constraints) {
  for (const DeclaredConstraint &Constraint : Constraints) {
    const SizeWindow *Size = std::get_if<SizeWindow>(&Constraint);
    if (!Size)
      continue;
    LengthWindow Result;
    int64_t Threshold = Size->Bound.Open
                             ? (Size->Bound.BoundSide == NumericBound::Side::Lower
                                    ? Size->Bound.Threshold + 1
                                    : Size->Bound.Threshold - 1)
                             : Size->Bound.Threshold;
    if (Size->Bound.BoundSide == NumericBound::Side::Lower)
      Result.Lo = Threshold;
    else
      Result.Hi = Threshold;
    return Result;
  }
  return std::nullopt;
}

std::string windowSpelling(const SignedWindow &Window) {
  if (Window.Lo == Window.Hi)
    return "{" + std::to_string(Window.Lo) + "}";
  return "[" + std::to_string(Window.Lo) + ", " + std::to_string(Window.Hi) +
         "]";
}

std::string declaredTypeName(const DeclaredRefinement &Declared) {
  std::string Name = Declared.AliasName;
  std::transform(Name.begin(), Name.end(), Name.begin(),
                 [](unsigned char C) { return std::tolower(C); });
  return Name;
}

std::string exactSetSpelling(const std::vector<int64_t> &Values) {
  std::string Spelling = "{";
  for (std::size_t I = 0; I < Values.size(); ++I) {
    if (I != 0)
      Spelling += ", ";
    Spelling += std::to_string(Values[I]);
  }
  Spelling += "}";
  return Spelling;
}

bool isLiteralExpr(const clang::Expr *Init) {
  return integerLiteralValue(Init).has_value();
}

const clang::Expr *peelConvertingConstruction(const clang::Expr *Init) {
  while (true) {
    if (const auto *Paren = clang::dyn_cast<clang::ParenExpr>(Init)) {
      Init = Paren->getSubExpr();
      continue;
    }
    if (const auto *Designated =
            clang::dyn_cast<clang::DesignatedInitExpr>(Init)) {
      Init = Designated->getInit();
      continue;
    }
    if (const auto *Cast = clang::dyn_cast<clang::ImplicitCastExpr>(Init)) {
      Init = Cast->getSubExpr();
      continue;
    }
    if (const auto *FnCast = clang::dyn_cast<clang::CXXFunctionalCastExpr>(Init)) {
      Init = FnCast->getSubExpr();
      continue;
    }
    if (const auto *Materialized =
            clang::dyn_cast<clang::MaterializeTemporaryExpr>(Init)) {
      Init = Materialized->getSubExpr();
      continue;
    }
    if (const auto *Bound = clang::dyn_cast<clang::CXXBindTemporaryExpr>(Init)) {
      Init = Bound->getSubExpr();
      continue;
    }
    if (const auto *Cleanups = clang::dyn_cast<clang::ExprWithCleanups>(Init)) {
      Init = Cleanups->getSubExpr();
      continue;
    }
    if (const auto *List = clang::dyn_cast<clang::InitListExpr>(Init)) {
      if (List->getNumInits() != 1)
        return Init;
      Init = List->getInit(0);
      continue;
    }
    if (const auto *Construct = clang::dyn_cast<clang::CXXConstructExpr>(Init)) {
      if (Construct->getNumArgs() != 1)
        return Init;
      Init = Construct->getArg(0);
      continue;
    }
    return Init;
  }
}

const clang::StringLiteral *literalStringArgument(const clang::Expr *Init) {
  return clang::dyn_cast<clang::StringLiteral>(peelConvertingConstruction(Init));
}

std::string wordUnionSetWire(const std::vector<std::string> &Members) {
  std::vector<std::string> WordForms;
  for (const std::string &Member : Members) {
    std::string W = R"({"form":"word","w":[)";
    for (size_t I = 0; I < Member.size(); ++I) {
      if (I != 0)
        W += ",";
      W += "{\"num\":" +
           std::to_string(static_cast<unsigned char>(Member[I])) +
           ",\"exp\":0}";
    }
    W += "]}";
    WordForms.push_back(W);
  }
  std::string Set = R"({"forms":[)" + WordForms[0] + "]}";
  for (size_t I = 1; I < WordForms.size(); ++I)
    Set = R"({"forms":[{"form":"union","A":)" + Set + R"(,"B":{"forms":[)" +
          WordForms[I] + "]}}]}";
  return Set;
}

std::string floatEndpointSpelling(double Value) {
  llvm::SmallString<32> Text;
  llvm::APFloat(Value).toString(Text);
  return std::string(Text);
}

std::string floatWindowSpelling(const FloatWindow &Window) {
  if (Window.Lo == Window.Hi)
    return "{" + floatEndpointSpelling(Window.Lo) + "}";
  return "[" + floatEndpointSpelling(Window.Lo) + ", " +
         floatEndpointSpelling(Window.Hi) + "]";
}

} // namespace declared_judgment
} // namespace clang::tidy::refined
