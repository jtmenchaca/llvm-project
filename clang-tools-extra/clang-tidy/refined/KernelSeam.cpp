#include "KernelSeam.h"
#include "DerivationTrace.h"

#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdlib>
#include <deque>
#include <dlfcn.h>
#include <future>
#include <mutex>
#include <thread>
#include <unordered_map>

namespace clang::tidy::refined {

// Mirrored verbatim from kernel_wrapper.c's own function definitions
// (lines 92-182 for the one-argument wrappers, 89-179 for the
// two-argument ones), not from the boundary/exports.lean names —
// these are the kernel_* names the dylib actually exports.
const char *const OneArgSymbols[] = {
    "kernel_scalar_empty",       "kernel_seq_empty",
    "kernel_seq_no_scalar_reread", "kernel_structural",
    "kernel_judge",              "kernel_validate_chain",
    "kernel_calendar",            "kernel_transfer",
    "kernel_envelope",            "kernel_linear",
    "kernel_invariant",           "kernel_solve_loop",
    "kernel_narrow",              "kernel_join_state",
    "kernel_narrow_state",        "kernel_walk",
    "kernel_summarize",           "kernel_apply_summary",
    "kernel_invariant_widen",     "kernel_bounds",
    "kernel_decimal",
};
const unsigned NumOneArgSymbols =
    sizeof(OneArgSymbols) / sizeof(OneArgSymbols[0]);

const char *const TwoArgSymbols[] = {
    "kernel_member",         "kernel_scalar_subset",
    "kernel_scalar_disjoint", "kernel_seq_subset",
    "kernel_seq_prefix",      "kernel_seq_lex_lt",
    "kernel_seq_eq_words",    "kernel_seq_starts_with",
    "kernel_seq_ends_with",   "kernel_seq_includes",
    "kernel_members",
};
// kernel_seq_subset was already present in this list before
// DeclaredJudgment.cpp's declare.5/declare.7 Size-window judgment was
// built (it names a real kernel_wrapper.c export, refined_seq_subset) —
// that judgment ended up deciding a flowing string LITERAL's length
// (StringLiteral::getLength(), a compile-time constant) directly against
// the declared window, with no kernel ask needed, so this symbol is not
// actually consumed by that unit; it stays here for kernel_member's own
// two-argument shape and any future sequence-containment ask.
const unsigned NumTwoArgSymbols =
    sizeof(TwoArgSymbols) / sizeof(TwoArgSymbols[0]);

namespace {

using Ask1Fn = char *(*)(const char *);
using Ask2Fn = char *(*)(const char *, const char *);
using InitFn = void (*)(void);
using FreeFn = void (*)(char *);

/// One request handed to the owner thread: a symbol name, one or two
/// string arguments, and a promise the owner thread fulfills once the
/// dylib call returns. Mirrors the Go bridge's `request`/`answer`
/// pair (instantiate_kernel.go) — a queue takes the place of a Go
/// channel, since C++ has no built-in equivalent.
struct Request {
  std::string Symbol;
  std::string First;
  std::string Second;
  bool TwoArgs = false;
  std::promise<std::optional<std::string>> Out;
};

/// Process-wide instrumentation totals across every seam: time inside
/// Ask1/Ask2 round trips, the ask count, and time constructing seams
/// (dlopen + symbol resolution + init_lean_wasm). Read by the
/// refined-check.Timing option at end of translation unit.
std::atomic<uint64_t> AskNanosTotal{0};
std::atomic<uint64_t> AskCountTotal{0};
std::atomic<uint64_t> InitNanosTotal{0};

uint64_t nanosSince(std::chrono::steady_clock::time_point Started) {
  return static_cast<uint64_t>(std::chrono::duration_cast<std::chrono::nanoseconds>(
                                   std::chrono::steady_clock::now() - Started)
                                   .count());
}

} // namespace

class KernelSeam::Impl {
public:
  explicit Impl(std::string DylibPath) : DylibPath(std::move(DylibPath)) {
    const auto Started = std::chrono::steady_clock::now();
    std::promise<bool> ReadyPromise;
    std::future<bool> ReadyFuture = ReadyPromise.get_future();
    Owner = std::thread(&Impl::serve, this, std::move(ReadyPromise));
    Live = ReadyFuture.get();
    InitNanosTotal.fetch_add(nanosSince(Started), std::memory_order_relaxed);
  }

  ~Impl() {
    {
      std::lock_guard<std::mutex> Lock(QueueMutex);
      Stopping = true;
    }
    QueueCV.notify_all();
    if (Owner.joinable())
      Owner.join();
  }

  bool IsLive() const { return Live; }

  std::optional<std::string> Ask1(const std::string &Symbol,
                                   const std::string &Input) {
    return enqueue(Symbol, Input, "", /*TwoArgs=*/false);
  }

  std::optional<std::string> Ask2(const std::string &Symbol,
                                   const std::string &First,
                                   const std::string &Second) {
    return enqueue(Symbol, First, Second, /*TwoArgs=*/true);
  }

private:
  std::optional<std::string> enqueue(const std::string &Symbol,
                                      const std::string &First,
                                      const std::string &Second,
                                      bool TwoArgs) {
    if (!Live)
      return std::nullopt;
    const auto Started = std::chrono::steady_clock::now();

    auto Req = std::make_shared<Request>();
    Req->Symbol = Symbol;
    Req->First = First;
    Req->Second = Second;
    Req->TwoArgs = TwoArgs;
    std::future<std::optional<std::string>> Answer = Req->Out.get_future();

    {
      std::lock_guard<std::mutex> Lock(QueueMutex);
      Queue.push_back(Req);
    }
    QueueCV.notify_all();
    std::optional<std::string> Result = Answer.get();
    AskNanosTotal.fetch_add(nanosSince(Started), std::memory_order_relaxed);
    AskCountTotal.fetch_add(1, std::memory_order_relaxed);
    return Result;
  }

  /// Runs entirely on the owner thread: dlopen, resolve every
  /// kernel_* symbol plus init_lean_wasm/free_wasm_string, run
  /// init_lean_wasm once, report readiness, then serve requests
  /// until told to stop. No other thread ever touches Handle,
  /// Symbols, InitLeanWasm, or FreeWasmString.
  void serve(std::promise<bool> ReadyPromise) {
    Handle = dlopen(DylibPath.c_str(), RTLD_NOW);
    if (!Handle) {
      ReadyPromise.set_value(false);
      return;
    }

    bool ResolvedAll = true;
    for (unsigned I = 0; I < NumOneArgSymbols && ResolvedAll; ++I)
      ResolvedAll = resolveOneArg(OneArgSymbols[I]);
    for (unsigned I = 0; I < NumTwoArgSymbols && ResolvedAll; ++I)
      ResolvedAll = resolveTwoArg(TwoArgSymbols[I]);

    void *InitSym = ResolvedAll ? dlsym(Handle, "init_lean_wasm") : nullptr;
    void *FreeSym = ResolvedAll ? dlsym(Handle, "free_wasm_string") : nullptr;
    if (!ResolvedAll || !InitSym || !FreeSym) {
      dlclose(Handle);
      Handle = nullptr;
      ReadyPromise.set_value(false);
      return;
    }
    InitLeanWasm = reinterpret_cast<InitFn>(InitSym);
    FreeWasmString = reinterpret_cast<FreeFn>(FreeSym);

    InitLeanWasm();
    ReadyPromise.set_value(true);

    while (true) {
      std::shared_ptr<Request> Req;
      {
        std::unique_lock<std::mutex> Lock(QueueMutex);
        QueueCV.wait(Lock, [this] { return Stopping || !Queue.empty(); });
        if (Stopping && Queue.empty())
          break;
        Req = Queue.front();
        Queue.pop_front();
      }
      Req->Out.set_value(answer(*Req));
    }
    // NEVER dlclose a dylib whose Lean runtime initialized: the
    // runtime registers thread- and process-lifetime state (TSD
    // destructors among it), and unloading the code they live in is
    // outside its contract — the handle stays mapped for the process's
    // lifetime, the same never-unload contract the Go bridge keeps.
    // (The failure path above, before init_lean_wasm ever ran, still
    // dlcloses — nothing was initialized there.)
    Handle = nullptr;
  }

  bool resolveOneArg(const char *Symbol) {
    void *Sym = dlsym(Handle, Symbol);
    if (!Sym)
      return false;
    OneArgFns[Symbol] = reinterpret_cast<Ask1Fn>(Sym);
    return true;
  }

  bool resolveTwoArg(const char *Symbol) {
    void *Sym = dlsym(Handle, Symbol);
    if (!Sym)
      return false;
    TwoArgFns[Symbol] = reinterpret_cast<Ask2Fn>(Sym);
    return true;
  }

  /// Runs on the owner thread only: the actual dylib call plus the
  /// strdup'd-answer cleanup kernel_wrapper.c's own contract requires
  /// (free_wasm_string once the answer is copied out).
  std::optional<std::string> answer(const Request &Req) {
    char *Raw = nullptr;
    if (Req.TwoArgs) {
      auto It = TwoArgFns.find(Req.Symbol);
      if (It == TwoArgFns.end())
        return std::nullopt;
      Raw = It->second(Req.First.c_str(), Req.Second.c_str());
    } else {
      auto It = OneArgFns.find(Req.Symbol);
      if (It == OneArgFns.end())
        return std::nullopt;
      Raw = It->second(Req.First.c_str());
    }
    if (!Raw)
      return std::nullopt;
    std::string Result(Raw);
    FreeWasmString(Raw);
    return Result;
  }

  std::string DylibPath;
  std::thread Owner;
  bool Live = false;

  void *Handle = nullptr;
  InitFn InitLeanWasm = nullptr;
  FreeFn FreeWasmString = nullptr;
  std::unordered_map<std::string, Ask1Fn> OneArgFns;
  std::unordered_map<std::string, Ask2Fn> TwoArgFns;

  std::mutex QueueMutex;
  std::condition_variable QueueCV;
  std::deque<std::shared_ptr<Request>> Queue;
  bool Stopping = false;
};

KernelSeam::KernelSeam(const std::string &DylibPath)
    : TheImpl(std::make_unique<Impl>(DylibPath)) {}

KernelSeam::~KernelSeam() = default;

bool KernelSeam::IsLive() const { return TheImpl->IsLive(); }

bool KernelSeam::PingOwnerThread() {
  // A liveness stub: no real question is wired in yet. Confirms only
  // that the owner thread constructed and dlopen/resolve/init
  // succeeded, matching what InstantiateNative reports readiness for.
  return TheImpl->IsLive();
}

// The ONE ask chokepoint. Every kernel question in this adapter passes
// through Ask1/Ask2, so recording the wire text here gives the trace a
// `kernel.<op>` child span under whichever reader asked, and no reader
// carries ask-recording code of its own (DERIVATION-TRACE.md, "Kernel-
// ask spans"). Off, recordKernelAsk is one null test.
std::optional<std::string> KernelSeam::Ask1(const std::string &Symbol,
                                             const std::string &Input) {
  std::optional<std::string> Answer = TheImpl->Ask1(Symbol, Input);
  recordKernelAsk(Symbol, Input, Answer);
  return Answer;
}

std::optional<std::string> KernelSeam::Ask2(const std::string &Symbol,
                                             const std::string &First,
                                             const std::string &Second) {
  std::optional<std::string> Answer = TheImpl->Ask2(Symbol, First, Second);
  // A two-argument question's wire text is both arguments, in the order
  // the kernel receives them, separated so each side reads whole.
  recordKernelAsk(Symbol, First + ", " + Second, Answer);
  return Answer;
}

uint64_t KernelSeam::TotalAskNanos() {
  return AskNanosTotal.load(std::memory_order_relaxed);
}

uint64_t KernelSeam::TotalAskCount() {
  return AskCountTotal.load(std::memory_order_relaxed);
}

uint64_t KernelSeam::TotalInitNanos() {
  return InitNanosTotal.load(std::memory_order_relaxed);
}

} // namespace clang::tidy::refined
