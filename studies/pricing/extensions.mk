# Run in interpreter/ to reuse its architecture-specific Core SHA objects.
BUILD ?= build/pricing-extensions
include Makefile

STUDY = ../studies/pricing/extensions
STUDY_SOURCES = $(CORE) extensions.c sha256.c
STUDY_OBJECTS = $(STUDY_SOURCES:%.c=$(BUILD)/study-%.o)
STUDY_FLAGS = $(CPPFLAGS) $(CFLAGS) $(WARN) -DRS_EXTENSIONS -Dsha256_segments=portable_sha256_segments

# Keep both one-shot implementations in the executable for the HASH controls.
$(BUILD)/study-%.o: %.c $(HEADERS) sha256.h $(STUDY).mk | $(BUILD)
	$(CC) $(STUDY_FLAGS) -c $< -o "$@"

$(BUILD)/measure.o: $(STUDY).c host.c $(HEADERS) sha256.h bench_core.h $(STUDY).mk | $(BUILD)
	$(CC) $(STUDY_FLAGS) -Wno-unused-function -I. -c $< -o "$@"

.PHONY: measure-extensions
measure-extensions: $(BUILD)/measure-extensions

$(BUILD)/measure-extensions: $(BUILD)/measure.o $(STUDY_OBJECTS) $(BUILD)/bench_core.o $(CORE_SHA_OBJECTS)
	$(CXX) $(CXXFLAGS) $(LDFLAGS) $^ -o "$@"
