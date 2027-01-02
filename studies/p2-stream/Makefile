# Standalone experiment. No release or proof target depends on this file.
BUILD := $(abspath ../../build/p2-stream)
PYTHON ?= python3.14
CFLAGS ?= -O2
INTERPRETER = ../../interpreter
ZSTD = ../../p2mr-program-compression
FLAGS = -std=c11 -Wall -Wextra -Wpedantic -fPIC -pthread -I. -I$(BUILD)/src -I$(ZSTD)
CORE = workspace.c memory.c values.c policy.c hash.c extensions.c sha256.c
INPUTS = $(CORE) verify.c scan.h packed.h internal.h register_script.h policy.h sha256.h generated/alu.inc
CURSOR = cursor.c cursor.h $(ZSTD)/z16.c $(ZSTD)/z16.h

.PHONY: all check bench
all: $(BUILD)/libstream.so

$(BUILD):
	mkdir -p "$@"

$(BUILD)/libstream.so: stream.c stream.h reader.h specialize.py $(CURSOR) \
                       $(addprefix $(INTERPRETER)/,$(INPUTS)) Makefile | $(BUILD)
	$(PYTHON) specialize.py "$(BUILD)/src"
	$(CC) $(CFLAGS) $(FLAGS) -shared stream.c $(addprefix $(BUILD)/src/,$(CORE)) \
		cursor.c $(ZSTD)/z16.c -o "$@"

$(BUILD)/cursor_test: cursor_test.c $(CURSOR) Makefile | $(BUILD)
	$(CC) $(CFLAGS) $(FLAGS) cursor_test.c cursor.c $(ZSTD)/z16.c -o "$@"

check: $(BUILD)/cursor_test $(BUILD)/libstream.so
	$(BUILD)/cursor_test
	$(PYTHON) -B check.py $(BUILD)/libstream.so

bench: $(BUILD)/libstream.so
	$(MAKE) -C $(INTERPRETER) BUILD=$(BUILD)/resident $(BUILD)/resident/libregister.so
	$(PYTHON) -B bench.py $(BUILD)/libstream.so $(BUILD)/resident/libregister.so
