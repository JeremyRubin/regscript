CC ?= cc
AR ?= ar
PYTHON ?= python3
PKG_CONFIG ?= pkg-config
BUILD ?= build
CFLAGS ?= -O2
CONFORMANCE_FLAGS ?=
WARN = -std=c11 -Wall -Wextra -Wpedantic
CORE = verify.c workspace.c memory.c values.c policy.c hash.c
HEADERS = register_script.h internal.h policy.h
OBJECTS = $(CORE:%.c=$(BUILD)/%.o)
HASH_CELLS = $(BUILD)/hash_cells.o
CURVE_KERNELS = generated/curve_kernels.c
NATIVE = openssl_hash.c native_curve.c $(CURVE_KERNELS)
CRYPTO = libcrypto libsecp256k1

ifneq ($(filter --off-device,$(CONFORMANCE_FLAGS)),)
CHECK_STORAGE_SUFFIX = _hash_cells
endif
CHECK_LIBRARY = $(BUILD)/libregister$(CHECK_STORAGE_SUFFIX).so
CHECK_NATIVE_LIBRARY = $(BUILD)/libregister_native$(CHECK_STORAGE_SUFFIX).so

.PHONY: all hash-cells native bench check check-native check-workspace check-curve-kernels
all: $(BUILD)/libregister_script.a
hash-cells: $(BUILD)/libregister_script.a $(HASH_CELLS)
native: $(BUILD)/libregister_native.so
bench: $(BUILD)/regscript_bench

$(BUILD):
	mkdir -p "$@"

$(BUILD)/%.o: %.c $(HEADERS) | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) -fPIC -c $< -o "$@"

$(HASH_CELLS): hash_cells.h

$(BUILD)/libregister_script.a: $(OBJECTS) Makefile
	$(RM) "$@.tmp"
	$(AR) rcs "$@.tmp" $(OBJECTS)
	mv -f "$@.tmp" "$@"

$(BUILD)/libregister.so: $(OBJECTS) Makefile
	$(CC) $(CFLAGS) $(LDFLAGS) -shared -o "$@" $(OBJECTS)

$(BUILD)/libregister_hash_cells.so: $(OBJECTS) $(HASH_CELLS)
	$(CC) $(CFLAGS) $(LDFLAGS) -shared -o "$@" $(OBJECTS) $(HASH_CELLS)

$(BUILD)/libregister_native_hash_cells.so: $(HASH_CELLS)
$(BUILD)/libregister_native.so $(BUILD)/libregister_native_hash_cells.so: $(OBJECTS) $(NATIVE) openssl_hash.h native_curve.h curve_kernels.h Makefile
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) -fPIC -shared $(LDFLAGS) \
	    $(filter %.o %.c,$^) $$($(PKG_CONFIG) --cflags --libs $(CRYPTO)) -o "$@"

$(BUILD)/regscript_bench: benchmark.c $(NATIVE) $(BUILD)/libregister_script.a openssl_hash.h native_curve.h curve_kernels.h
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) benchmark.c $(NATIVE) \
	    "$(BUILD)/libregister_script.a" $$($(PKG_CONFIG) --cflags --libs $(CRYPTO)) -o "$@"

$(BUILD)/workspace_test: workspace_test.c $(HASH_CELLS) $(BUILD)/libregister_script.a $(HEADERS) hash_cells.h
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $< "$(HASH_CELLS)" "$(BUILD)/libregister_script.a" -o "$@"

check-workspace: $(BUILD)/workspace_test
	"$<"

check: $(CHECK_LIBRARY) check-workspace
	$(PYTHON) -B conformance.py "$<" $(CONFORMANCE_FLAGS)

$(BUILD)/curve_kernel_test: proofs/curve_extraction.c native_curve.c $(CURVE_KERNELS) curve_kernels.h native_curve.h register_script.h | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $(filter %.c,$^) $$($(PKG_CONFIG) --cflags --libs $(CRYPTO)) -o "$@"

check-curve-kernels: $(BUILD)/curve_kernel_test
	"$<"

check-native: $(CHECK_NATIVE_LIBRARY) check-workspace check-curve-kernels
	$(PYTHON) -B conformance.py "$<" --openssl --native-curve $(CONFORMANCE_FLAGS)
