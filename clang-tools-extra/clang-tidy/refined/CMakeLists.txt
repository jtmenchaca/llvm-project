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
  # The one diagnostics carrier (packages/tests/DERIVATION-TRACE.md).
  DerivationTrace.cpp
  WindowNarrowing/Bounds.cpp
  WindowNarrowing/Membership.cpp
  WindowNarrowing/Condition.cpp
  WindowNarrowing/LocalWindow.cpp
  WindowNarrowing/GuardedParam.cpp
  WindowNarrowing/Wire.cpp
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
  # NullDereference/Check.cpp owns checkNullDereferences.
  NullDereference/Check.cpp
  NullDereference/State.cpp
  NullDereference/Guards.cpp
  NullDereference/SmartPointer.cpp
  NullDereference/Collect.cpp
  NullDereference/Diagnose.cpp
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
  ForeignEdge/Fact.cpp
  ForeignEdge/Recognize.cpp
  ForeignEdge/Absence.cpp
  ForeignEdge/Ceiling.cpp
  MathSuite.cpp
  # LoopWalk/Check.cpp owns checkLoopWalk.
  LoopWalk/Check.cpp
  LoopWalk/Head.cpp
  LoopWalk/Bound.cpp
  LoopWalk/Accumulation.cpp
  LoopWalk/Consumption.cpp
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
  # DeclaredJudgment/Check.cpp owns checkDeclaredJudgments.
  DeclaredJudgment/Check.cpp
  DeclaredJudgment/ArrayLength.cpp
  DeclaredJudgment/Diagnose.cpp
  DeclaredJudgment/Collect/Absence.cpp
  DeclaredJudgment/Collect/DeadGuard.cpp
  DeclaredJudgment/Collect/Golden.cpp
  DeclaredJudgment/Collect/Sites.cpp
  DeclaredJudgment/FlowFacts/SingleAssignment.cpp
  DeclaredJudgment/FlowFacts/GuardNaming.cpp
  DeclaredJudgment/FlowFacts/SwitchArms.cpp
  DeclaredJudgment/FlowFacts/OptionalDeref.cpp
  DeclaredJudgment/FlowFacts/RawPointerDeref.cpp
  DeclaredJudgment/FlowFacts/FunctionIdentity.cpp
  DeclaredJudgment/FlowFacts/ParamCompoundAssign.cpp
  DeclaredJudgment/FlowFacts/ReadGuards.cpp
  DeclaredJudgment/FlowFacts/SequenceRead.cpp
  DeclaredJudgment/FlowFacts/MapRead.cpp
  DeclaredJudgment/FlowFacts/DurationCount.cpp
  DeclaredJudgment/FlowFacts/FlowingWindow.cpp
  DeclaredJudgment/FlowFacts/LoopWindows.cpp
  DeclaredJudgment/SelfType.cpp
  DeclaredJudgment/Literal.cpp
  DeclaredJudgment/Size.cpp
  DeclaredJudgment/Numeric/Float.cpp
  DeclaredJudgment/Numeric/FloatGuards.cpp
  DeclaredJudgment/Numeric/FloatTransfer.cpp
  DeclaredJudgment/Numeric/FloatToInt.cpp
  DeclaredJudgment/Numeric/Boolean.cpp
  DeclaredJudgment/Numeric/TruncGuard.cpp
  DeclaredJudgment/Numeric/TransferCalls.cpp
  DeclaredJudgment/Numeric/TransferOps.cpp
  DeclaredJudgment/Numeric/SequenceWrites.cpp
  DeclaredJudgment/Numeric/Transfer.cpp
  DeclaredJudgment/Numeric/Integer.cpp
  DeclaredJudgment/Pattern/StringImage.cpp
  DeclaredJudgment/Pattern/LengthGuards.cpp
  DeclaredJudgment/Pattern/Fill.cpp
  DeclaredJudgment/Pattern/Derive.cpp
  DeclaredJudgment/Pattern/ToStringGrammar.cpp
  DeclaredJudgment/Pattern/JudgeImage.cpp
  DeclaredJudgment/Pattern/Judge.cpp
  RelationalFacts.cpp
  StatementWalk.cpp
  CallResultWindow.cpp
  FunctionValueRecognition.cpp
  OptionalNarrowing.cpp
  ModuleSurface.cpp
  StaticMemberWindow.cpp
  PairConstructionWindow.cpp
  ChronoInstant.cpp
  # ChronoCalendar.cpp left on disk as the pre-split snapshot; the
  # live Implementation is ChronoCalendar/*.cpp (Check.cpp owns
  # checkChronoCalendars).
  ChronoCalendar/Check.cpp
  ChronoCalendar/Peel.cpp
  ChronoCalendar/LiteralYmd.cpp
  ChronoCalendar/Ok.cpp
  ChronoCalendar/KernelAsk.cpp
  ChronoCalendar/Parse.cpp
  ChronoCalendar/Collect.cpp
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
