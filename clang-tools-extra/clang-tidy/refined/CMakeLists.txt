# RefinedCpp's own module target, placed as a sibling of every other
# check module (clang-tidy/misc, clang-tidy/bugprone, ...) and linked
# the same way clang-tidy/misc/CMakeLists.txt links, plus libdl and
# Threads for the KernelSeam's dlopen/dlsym/owner-thread calls, and
# clangAnalysis for LockDiscipline.cpp's direct call into clang's own
# Thread Safety Analysis (AnalysisDeclContext, runThreadSafetyAnalysis).

# PARTIAL_SOURCES_INTENDED: units are wired into this list as each lands;
# a unit file present in the directory but not yet listed here is not
# yet dispatched by RefinedCheck.cpp and is deliberately left out of
# the build until its entry point is wired.
add_clang_library(clangTidyRefinedModule STATIC
  PARTIAL_SOURCES_INTENDED
  RefinedCheck.cpp
  RefinedTidyModule.cpp
  RefinedWindows.cpp
  KernelSeam.cpp
  WindowNarrowing.cpp
  GuardedDivide.cpp
  SignedOverflow.cpp
  GuardedIndex.cpp
  StringIndexBounds.cpp
  IntegralConversion.cpp
  BoolSortCrossing.cpp
  EnumWindow.cpp
  EnumeratorSet.cpp
  SwitchEnumWindow.cpp
  UseAfterMove.cpp
  LockDiscipline.cpp
  DeclaredRefinement.cpp
  FloatPremise.cpp
  FactExport.cpp
  LocalEscape.cpp
  UninitializedRead.cpp
  NullDereference.cpp
  HeapDiscipline.cpp
  IteratorInvalidation.cpp
  AggregateMemberShape.cpp
  CompoundAssignmentWindow.cpp
  ChronoDurationWindow.cpp
  WeakPointerLock.cpp
  BinaryDataWindow.cpp
  LanguageSurface.cpp
  ExternalModule.cpp
  BindingConversions.cpp
  ForeignEdge.cpp
  MathSuite.cpp
  LoopWalk.cpp
  StringSets.cpp
  StringMethodWindows.cpp
  IsoDatetimeOutput.cpp
  Arithmetic.cpp
  Remainder.cpp
  ExactValueArithmetic.cpp
  Bitwise.cpp
  Shifts.cpp
  Powers.cpp
  IntegralCongruence.cpp
  DeclaredJudgment.cpp
  RelationalFacts.cpp
  StatementWalk.cpp
  CallResultWindow.cpp
  FunctionValueRecognition.cpp
  OptionalNarrowing.cpp
  ModuleSurface.cpp
  StaticMemberWindow.cpp
  PairConstructionWindow.cpp
  ChronoInstant.cpp
  ChronoCalendar.cpp
  LambdaCaptureWindow.cpp

  LINK_LIBS
  clangTidy
  clangTidyUtils

  DEPENDS
  omp_gen
  ClangDriverOptions
  )

clang_target_link_libraries(clangTidyRefinedModule
  PRIVATE
  clangAnalysis
  clangAST
  clangASTMatchers
  clangBasic
  clangFrontend
  clangLex
  clangTooling
  )

find_package(Threads REQUIRED)
target_link_libraries(clangTidyRefinedModule
  PRIVATE
  ${CMAKE_DL_LIBS}
  Threads::Threads
  )
