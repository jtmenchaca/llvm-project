#include "RefinedWindows.h"

namespace clang::tidy::refined {

namespace {
thread_local RefinedWindowSink *ActiveSink = nullptr;
} // namespace

void setActiveRefinedWindowSink(RefinedWindowSink *Sink) { ActiveSink = Sink; }

void recordRefinedWindow(clang::SourceRange Range, const SignedWindow &Window,
                          const std::string &Sort) {
  if (ActiveSink)
    ActiveSink->Add(Range, Window, Sort);
}

} // namespace clang::tidy::refined
