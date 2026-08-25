#include "ChronoCalendar/KernelAsk.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"

namespace clang::tidy::refined {
namespace chrono_calendar {

namespace {

/// Serializes Obj to a JSON string the same way FactExport.cpp writes
/// its own artifact object (`Out << llvm::json::Value(...)`), but into
/// a std::string via raw_string_ostream instead of a file — the wire
/// text KernelSeam::Ask1 takes.
std::string jsonWire(llvm::json::Object Obj) {
  std::string Wire;
  llvm::raw_string_ostream Out(Wire);
  Out << llvm::json::Value(std::move(Obj));
  return Wire;
}

} // namespace

std::string epochDaysWire(int64_t Y, int64_t M, int64_t D) {
  return jsonWire(
      llvm::json::Object{{"op", "epochDays"}, {"year", Y}, {"month", M}, {"day", D}});
}

std::string isoDateWire(int64_t Days) {
  return jsonWire(llvm::json::Object{{"op", "isoDate"}, {"days", Days}});
}

std::string isoCalendarWire(int64_t Y, int64_t M, int64_t D) {
  return jsonWire(llvm::json::Object{
      {"op", "isoCalendar"}, {"year", Y}, {"month", M}, {"day", D}});
}

std::optional<int64_t> intField(const std::string &Answer,
                                llvm::StringRef Field) {
  llvm::Expected<llvm::json::Value> Parsed = llvm::json::parse(Answer);
  if (!Parsed) {
    llvm::consumeError(Parsed.takeError());
    return std::nullopt;
  }
  const llvm::json::Object *Obj = Parsed->getAsObject();
  if (!Obj)
    return std::nullopt;
  return Obj->getInteger(Field);
}

} // namespace chrono_calendar
} // namespace clang::tidy::refined
