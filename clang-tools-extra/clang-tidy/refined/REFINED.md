# RefinedCpp mount

This directory holds the entire RefinedCpp fork: `RefinedCheck.{h,cpp}` (the clang-tidy check module: band-premise diagnostics off `LangOptions`, a stub counting `RecursiveASTVisitor` over every `FunctionDecl` body — no refinement logic yet), `RefinedTidyModule.cpp` (the `ClangTidyModule`/registry registration `ParsedAST.cpp:571-576`'s `AllCTFactories` walks, mirroring `clang-tidy/misc/MiscTidyModule.cpp` — added during stage 2 to close a stage-1 gap: the check class existed but nothing registered it), and `KernelSeam.{h,cpp}` (the dlopen client for `librefined_kernel.dylib`, one owner thread, a request queue, no calls wired into the check yet beyond a liveness stub). The directory itself moved from `clang-tools-extra/refined/` to `clang-tools-extra/clang-tidy/refined/` at the start of stage 2, to sit beside every other check module (`clang-tidy/misc`, `clang-tidy/bugprone`, ...) instead of as a `clang-tools-extra`-level sibling — the placement the stage-2 seam edits below assume.

Stage 2 makes exactly four seam edits, each a single named call, no inline logic, no host signature rewrites (all four verified against `clang-tools-extra/clang-tidy/CMakeLists.txt`, `ClangTidyForceLinker.h`, and `clangd/TidyFastChecks.inc` in this release/23.x checkout):

1. `clang-tools-extra/clang-tidy/CMakeLists.txt` — add `add_subdirectory(refined)` next to the existing `add_subdirectory(misc)` line (~line 68).
2. `clang-tools-extra/clang-tidy/CMakeLists.txt` — add `clangTidyRefinedModule` inside the `set(ALL_CLANG_TIDY_CHECKS ...)` list (~lines 79-96), so `clangDaemon` links it under `CLANGD_TIDY_CHECKS`.
3. `clang-tools-extra/clang-tidy/ClangTidyForceLinker.h` — add the `RefinedModuleAnchorSource`/`RefinedModuleAnchorDestination` anchor pair (mirrors every other module's two lines).
4. `clang-tools-extra/clangd/TidyFastChecks.inc` — add one `FAST(refined-check, 0.0)` line so `filterFastTidyChecks` does not drop the check under clangd's strict default policy (this file's own header says "generated, do not edit directly" — stage 2 needs to confirm whether a generator input exists upstream of it or whether a hand-edit is the accepted fork practice).

The fork's entire fingerprint stays this directory plus those four edits.
