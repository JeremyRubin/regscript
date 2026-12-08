#include "value_ops_state.h"

#include <assert.h>

extern uint8_t nondet_byte(void);
extern uint16_t nondet_length(void);
extern bool nondet_bool(void);

static RsSpan input;
static uint8_t selector, destination, watch, reference_byte;
static bool source_ok, write_ok, wrote;
static size_t out_width, original_bits, base_offset;

static size_t projected_bit;
static unsigned projected_width;
static size_t byte_start, byte_count;

/* value_ops_field.c verifies the concrete helper for every field. Model
   its result at the projected (offset,width) by an arbitrary byte; all
   other calls may return any value. This overapproximates the helper. */
uint8_t projected_field(RsSpan value, size_t bit, unsigned width)
{
    assert(value.data == input.data && value.len == input.len);
    assert(width >= 1 && width <= 8 && bit + width <= 8 * input.len);
    return bit == projected_bit && width == projected_width ? reference_byte : nondet_byte();
}

static bool resolve(Machine *m, uint8_t sel, RsSpan *out)
{
    (void)m;
    assert(sel == selector);
    if (source_ok) *out = input;
    return source_ok;
}

/* Project the standard-library writes onto the universally selected output
   index. The two functions check the complete access range independently. */
static void *clear(void *dst, int c, size_t n)
{
    assert(__CPROVER_w_ok(dst, n));
    assert(__CPROVER_POINTER_OFFSET(dst) == 0 && c == 0);
    if (watch < n) ((uint8_t *)dst)[watch] = 0;
    return dst;
}

static void *copy(void *dst, const void *src, size_t n)
{
    assert(__CPROVER_w_ok(dst, n) && __CPROVER_r_ok(src, n));
    assert(!__CPROVER_same_object(dst, src));
    size_t pos = __CPROVER_POINTER_OFFSET(dst);
    assert(pos == out_width - byte_count && n == byte_count && src == input.data + byte_start);
    if (watch >= pos && watch - pos < n) ((uint8_t *)dst)[watch - pos] = reference_byte;
    return dst;
}

static bool write_result(Machine *m, unsigned dst, RsSpan out)
{
    (void)m;
    assert(!wrote && dst == destination && out.len == out_width);
    if (watch < out.len) assert(out.data[watch] == reference_byte);
    wrote = true;
    return write_ok;
}

#undef memset
#undef memcpy
#define memset clear
#define memcpy copy
#define rs_source resolve
#define rs_write_value write_result
#include "../values.c"

int main(void)
{
    uint8_t data[RS_VALUE_BYTES], args[4];
    __CPROVER_havoc_object(&args);
    uint16_t len = nondet_length();
    __CPROVER_assume(len <= sizeof(data));
    input = (RsSpan){data, len};
    selector = args[0] & 63;
    destination = nondet_byte();
    __CPROVER_assume(destination < 16);
    source_ok = nondet_bool();
    write_ok = nondet_bool();
    wrote = false;
    watch = nondet_byte();
    out_width = args[3];
    Machine m = nondet_machine();
    ValueState state = observe_state(&m);
    uint32_t work = state.work;
    bool in_loop = m.in_loop;
    uint8_t ordinal = m.ordinal;
    Reader r = {{args, sizeof(args)}, 0};

    bool indexed = (args[0] & 64) != 0;
    unsigned unit = args[0] >= 128 ? 8 : 1;
    byte_start = args[1];
    if (indexed) byte_start += ordinal * (unsigned)args[2];
    byte_count = args[2];
    base_offset = unit == 8 ? 8 * byte_start : byte_start;
    original_bits = unit == 8 ? 8u * args[2] : args[2];
    size_t cost = (out_width + 7) / 8;
    bool ready = source_ok && (!indexed || in_loop) && out_width &&
        base_offset + original_bits <= len * 8 && original_bits <= out_width * 8 && cost <= work;
    reference_byte = 0;
    if (ready && watch < out_width) {
        size_t shift = 8 * (out_width - 1 - watch);
        if (unit == 8) {
            if (watch >= out_width - byte_count) reference_byte = nondet_byte();
        } else if (shift < original_bits) {
            unsigned n = original_bits - shift < 8 ? (unsigned)(original_bits - shift) : 8;
            size_t bit = base_offset + original_bits - shift - n;
            projected_bit = bit;
            projected_width = n;
            reference_byte = nondet_byte();
        }
    }

    bool ok = rs_base_op(&m, &r, OP_SLICE, destination);
    assert(wrote == ready);
    assert(ok == (ready && write_ok));
    if (ok) {
        assert(r.pos == sizeof(args));
        check_state(&m, state, cost);
    }
}
