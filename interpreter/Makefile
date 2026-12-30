CC ?= cc
AR ?= ar
PYTHON ?= python3
PKG_CONFIG ?= pkg-config
BUILD ?= build
CFLAGS ?= -O2
CONFORMANCE_FLAGS ?=
WARN = -std=c11 -Wall -Wextra -Wpedantic
CORE = verify.c workspace.c memory.c values.c policy.c hash.c pages.c
HEADERS = register_script.h internal.h policy.h packed.h scan.h
OBJECTS = $(CORE:%.c=$(BUILD)/%.o) $(BUILD)/host.o
HASH_CELLS = $(BUILD)/hash_cells.o
CURVE_KERNELS = generated/curve_kernels.c
CURVE = native_curve.c explicit_curve.c sha256.c $(CURVE_KERNELS)
CURVE_HEADERS = native_curve.h explicit_curve.h sha256.h curve_kernels.h generated/curve_limb.h
NATIVE = openssl_hash.c $(CURVE)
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
$(BUILD)/libregister_native.so $(BUILD)/libregister_native_hash_cells.so: $(OBJECTS) $(NATIVE) openssl_hash.h $(CURVE_HEADERS) Makefile
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) -fPIC -shared $(LDFLAGS) \
	    $(filter %.o %.c,$^) $$($(PKG_CONFIG) --cflags --libs $(CRYPTO)) -o "$@"

$(BUILD)/regscript_bench: benchmark.c ../web/wasm/one_input_host.h $(NATIVE) $(BUILD)/libregister_script.a openssl_hash.h $(CURVE_HEADERS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) -I. benchmark.c $(NATIVE) \
	    "$(BUILD)/libregister_script.a" $$($(PKG_CONFIG) --cflags --libs $(CRYPTO)) -o "$@"

$(BUILD)/workspace_test: workspace_test.c $(HASH_CELLS) $(BUILD)/libregister_script.a $(HEADERS) hash_cells.h
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $< "$(HASH_CELLS)" "$(BUILD)/libregister_script.a" -o "$@"

$(BUILD)/bank_allocation_test: bank_allocation_test.c verify.c \
        $(HEADERS) $(filter-out $(BUILD)/verify.o,$(OBJECTS))
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $< $(filter %.o,$^) -o "$@"

$(BUILD)/packed_test: packed_test.c packed.h $(HEADERS) $(BUILD)/libregister_script.a | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $< "$(BUILD)/libregister_script.a" -o "$@"

.PHONY: check-packed
check-packed: $(BUILD)/packed_test $(CHECK_LIBRARY)
	"$<"
	$(PYTHON) -B packed_conformance.py "$(CHECK_LIBRARY)" $(CONFORMANCE_FLAGS)

$(BUILD)/pages_test $(BUILD)/host_test: $(BUILD)/%: %.c $(BUILD)/libregister_script.a $(HEADERS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $< "$(BUILD)/libregister_script.a" -o "$@"

check-workspace: $(BUILD)/workspace_test $(BUILD)/bank_allocation_test $(BUILD)/pages_test $(BUILD)/host_test
	"$(BUILD)/host_test"
	"$(BUILD)/pages_test"
	"$(BUILD)/workspace_test"
	"$(BUILD)/bank_allocation_test"

check: $(CHECK_LIBRARY) check-workspace check-packed
	$(PYTHON) -B conformance.py "$<" $(CONFORMANCE_FLAGS)

$(BUILD)/curve_kernel_test: proofs/curve_extraction.c $(CURVE) $(CURVE_HEADERS) register_script.h | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $(filter %.c,$^) $$($(PKG_CONFIG) --cflags --libs $(CRYPTO)) -o "$@"

check-curve-kernels: $(BUILD)/curve_kernel_test
	"$<"

$(BUILD)/curve_equation: ../demo/curves/equation.c $(CURVE) $(CURVE_HEADERS) register_script.h | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $(LDFLAGS) $(filter %.c,$^) $$($(PKG_CONFIG) --cflags --libs $(CRYPTO)) -o "$@"

check-native: $(CHECK_NATIVE_LIBRARY) check-workspace $(BUILD)/packed_test check-curve-kernels $(BUILD)/curve_equation
	"$(BUILD)/packed_test"
	$(PYTHON) -B packed_conformance.py "$<" --openssl --native-curve $(CONFORMANCE_FLAGS)
	$(PYTHON) -B conformance.py "$<" --openssl --native-curve $(CONFORMANCE_FLAGS)
	cd ../demo && $(PYTHON) -B -m curves.check_native_cases "$(abspath $(BUILD)/curve_equation)"
