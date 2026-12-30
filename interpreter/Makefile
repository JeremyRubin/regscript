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

# The extension grammar consumes reserved SUCCESS markers. Keep the
# library and its public verifier entry points separate from the base.
EXTENDED = $(CORE) host.c extensions.c sha256.c hash_cells.c

.PHONY: extensions check-extensions
extensions: $(BUILD)/libregister_extensions.so

$(BUILD)/libregister_extensions.so: $(EXTENDED) $(HEADERS) sha256.h hash_cells.h Makefile | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) -DRS_EXTENSIONS -fPIC -shared $(LDFLAGS) $(EXTENDED) -o "$@"

check-extensions: $(BUILD)/libregister_extensions.so
	$(PYTHON) -B extension_conformance.py "$<"
	cd ../demo && $(PYTHON) -B -m unittest test_register_extensions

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

# Optional benchmark with Bitcoin Core's SHA-256 dispatcher. Keep ISA flags
# local to the transforms that SHA256AutoDetect selects at runtime.
CXXFLAGS ?= $(CFLAGS)
CORE_SHA_SRC = vendor/bitcoin-core/src
CORE_SHA_ARCH ?= $(shell uname -m)
CORE_SHA_HEADERS = $(wildcard $(CORE_SHA_SRC)/crypto/*.h $(CORE_SHA_SRC)/compat/*.h) $(CORE_SHA_SRC)/attributes.h
CORE_SHA_OBJECTS = $(BUILD)/core-sha256.o
ifneq (,$(filter arm64 aarch64,$(CORE_SHA_ARCH)))
CORE_SHA_DEFS = -DENABLE_ARM_SHANI
CORE_SHA_OBJECTS += $(BUILD)/core-sha256_arm_shani.o
$(BUILD)/core-sha256_arm_shani.o: ISA = -march=armv8-a+crypto
else ifneq (,$(filter x86_64 amd64,$(CORE_SHA_ARCH)))
CORE_SHA_DEFS = -DENABLE_SSE41 -DENABLE_AVX2 -DENABLE_X86_SHANI
CORE_SHA_OBJECTS += $(addprefix $(BUILD)/core-sha256_,sse4.o sse41.o avx2.o x86_shani.o)
$(BUILD)/core-sha256_sse41.o: ISA = -msse4.1
$(BUILD)/core-sha256_avx2.o: ISA = -mavx -mavx2
$(BUILD)/core-sha256_x86_shani.o: ISA = -msse4.1 -msha
else
CORE_SHA_DEFS = -DDISABLE_OPTIMIZED_SHA256
endif

.PHONY: bench-core check-bench-core
bench-core: $(BUILD)/regscript_bench_core

check-bench-core: $(BUILD)/regscript_bench_core
	"$<" --sha256
	$(PYTHON) -B ../studies/pricing/signed.py "$<" --samples 1

$(BUILD)/core-%.o: $(CORE_SHA_SRC)/crypto/%.cpp $(CORE_SHA_HEADERS) Makefile | $(BUILD)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++20 -I$(CORE_SHA_SRC) $(CORE_SHA_DEFS) $(ISA) -c $< -o "$@"

$(BUILD)/bench_core.o: bench_core.cpp bench_core.h register_script.h sha256.h $(CORE_SHA_HEADERS) Makefile | $(BUILD)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++20 -Wall -Wextra -I$(CORE_SHA_SRC) -c $< -o "$@"

$(BUILD)/core-benchmark.o: benchmark.c bench_core.h ../web/wasm/one_input_host.h $(HEADERS) $(CURVE_HEADERS) Makefile | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) -DRS_BENCH_CORE -I. -c $< -o "$@"

$(BUILD)/core-%.o: %.c $(CURVE_HEADERS) register_script.h Makefile | $(BUILD)
	@mkdir -p "$(@D)"
	$(CC) $(CPPFLAGS) $(CFLAGS) $(WARN) $$($(PKG_CONFIG) --cflags $(CRYPTO)) -c $< -o "$@"

$(BUILD)/regscript_bench_core: $(BUILD)/core-benchmark.o $(BUILD)/bench_core.o \
        $(patsubst %.c,$(BUILD)/core-%.o,$(filter-out sha256.c,$(CURVE))) \
        $(CORE_SHA_OBJECTS) $(BUILD)/libregister_script.a
	$(CXX) $(CXXFLAGS) $(LDFLAGS) $^ $$($(PKG_CONFIG) --libs $(CRYPTO)) -o "$@"
