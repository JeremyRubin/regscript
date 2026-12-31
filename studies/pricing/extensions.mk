# Run in interpreter/ to reuse its architecture-specific Core SHA objects.
BUILD ?= build/pricing-extensions
include Makefile

STUDY = ../studies/pricing/extensions
$(BUILD)/measure.o: $(STUDY).c host.c $(HEADERS) bench_core.h $(STUDY).mk | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) -Wno-unused-function -I. -c $< -o "$@"

.PHONY: measure-extensions
measure-extensions: $(BUILD)/measure-extensions

$(BUILD)/measure-extensions: $(BUILD)/measure.o $(BUILD)/libregister_script.a $(BUILD)/bench_core.o $(CORE_SHA_OBJECTS)
	$(CXX) $(CXXFLAGS) $(LDFLAGS) $^ -o "$@"
