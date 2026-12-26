# Standalone experiment. No release or proof target depends on this file.
BUILD := $(abspath ../../build/p2-stream)
CFLAGS ?= -O2
ZSTD = ../../p2mr-program-compression
FLAGS = -std=c11 -Wall -Wextra -Wpedantic -fPIC -pthread -I. -I$(ZSTD)
CURSOR = cursor.c cursor.h $(ZSTD)/z16.c $(ZSTD)/z16.h

.PHONY: check
check: $(BUILD)/cursor_test
	$(BUILD)/cursor_test

$(BUILD):
	mkdir -p "$@"

$(BUILD)/cursor_test: cursor_test.c $(CURSOR) Makefile | $(BUILD)
	$(CC) $(CFLAGS) $(FLAGS) cursor_test.c cursor.c $(ZSTD)/z16.c -o "$@"
