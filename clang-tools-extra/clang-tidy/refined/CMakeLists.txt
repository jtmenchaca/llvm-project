# RefinedCpp's own module target, placed as a sibling of every other
# check module (clang-tidy/misc, clang-tidy/bugprone, ...) and linked
# the same way clang-tidy/misc/CMakeLists.txt links, plus libdl and
# Threads for the KernelSeam's dlopen/dlsym/owner-thread calls, and
# clangAnalysis for LockDiscipline.cpp's direct call into clang's own
# Thread Safety Analysis (AnalysisDeclContext, runThreadSafetyAnalysis).

add_clang_library(clangTidyRefinedModule STATIC
  RefinedCheck.cpp
  RefinedTidyModule.cpp
  KernelSeam.cpp
  WindowNarrowing.cpp
  GuardedDivide.cpp
  SignedOverflow.cpp
  GuardedIndex.cpp
  EnumWindow.cpp
  SwitchEnumWindow.cpp
  UseAfterMove.cpp
  LockDiscipline.cpp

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
