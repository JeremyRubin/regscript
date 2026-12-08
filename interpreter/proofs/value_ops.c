#include "../internal.h"

#include <assert.h>
#include <stddef.h>

extern uint8_t regscript_digits_shape(uint16_t bytes, uint8_t start, uint8_t width, uint8_t count);
extern uint16_t regscript_window_field(uint8_t a, uint8_t b, uint8_t shift, uint8_t width);
extern size_t nondet_size(void);
extern uint8_t nondet_byte(void);
extern uint32_t nondet_work(void);
extern bool nondet_bool(void);

/* Observe the decoded handler at its source lookup and destination write
   boundaries. The caller supplies a value for a valid selector and may
   reject either operation (for example a push onto a full stack). */
static RsSpan input;
static uint8_t selector, destination;
static bool source_ok, write_ok, wrote;
static uint8_t watch;
static size_t output_len;
static uint8_t output_byte, reference_byte;
static uint32_t sums[65];

static bool resolve(Machine *m, uint8_t sel, RsSpan *out)
{
    (void)m;
    assert(sel == selector);
    if (source_ok) *out = input;
    return source_ok;
}

static bool operand(Machine *m, Reader *r, RsSpan *out)
{
    uint8_t sel;
    return rs_byte(r, &sel) && resolve(m, sel, out);
}

static bool observe_write(Machine *m, unsigned dst, RsSpan value)
{
    (void)m;
    assert(!wrote && dst == destination);
    wrote = true;
    output_len = value.len;
    if (watch < value.len) output_byte = value.data[watch];
    return write_ok;
}

#define rs_source resolve
#define rs_operand operand
#define rs_write_value observe_write
#include "../values.c"

static uint8_t expected_field(size_t bit, uint8_t width)
{
    size_t i = bit / 8;
    uint8_t next = i + 1 < input.len ? input.data[i + 1] : 0;
    return (uint8_t)regscript_window_field(input.data[i], next, (uint8_t)(16 - (bit % 8 + width)), width);
}

int main(void)
{
    uint8_t data[RS_VALUE_BYTES], args[4];
    __CPROVER_havoc_object(&data);
    __CPROVER_havoc_object(&args);
    uint16_t len = (uint16_t)nondet_size();
    __CPROVER_assume(len <= sizeof(data));
    input = (RsSpan){data, len};
    selector = args[0];
    destination = nondet_byte();
    __CPROVER_assume(destination < 16);
    wrote = false;
    source_ok = nondet_bool();
    write_ok = nondet_bool();
    watch = nondet_byte();
    uint32_t work = nondet_work();
    Machine m = {.result.remaining = work};

    size_t consumed, cost, size;
    uint8_t byte = 0;
    bool fits;
    if (VALUE_OP == OP_DIGITS) {
        consumed = 4;
        uint8_t start = args[1], width = args[2], count = args[3];
        cost = count;
        size = count;
        fits = regscript_digits_shape((uint16_t)len, start, width, count);
        if (fits && watch < count)
            byte = expected_field(start + watch * width, width);
    } else {
        assert(VALUE_OP == OP_SUM_ABS);
        consumed = 3;
        uint8_t pivot = args[1], width = args[2];
        cost = len;
        size = width;
        fits = len <= 64 && width > 0 && width <= 8;
        if (len <= 64) {
            /* absTotal_append and absTotal_bound give this unique prefix
               table for every input. A quantified annotation lets the
               inductive proof select its arbitrary iteration directly. */
            __CPROVER_havoc_object(&sums);
            __CPROVER_assume(sums[0] == 0);
            __CPROVER_assume(__CPROVER_forall { size_t i; i > len || sums[i] <= 255 * i });
            __CPROVER_assume(__CPROVER_forall { size_t i; i >= len ||
                sums[i + 1] == sums[i] + (data[i] >= pivot ? data[i] - pivot : pivot - data[i]) });
            uint32_t sum = sums[len];
            /* A sum of at most 64 absolute byte differences fits 16 bits. */
            fits = fits && (width >= 2 || sum < 256);
            if (fits && watch < width) byte = (uint8_t)((uint64_t)sum >> (8 * (width - 1 - watch)));
        }
    }
    reference_byte = byte;
    Reader r = {{args, consumed}, 0};
    bool ok = rs_base_op(&m, &r, VALUE_OP, destination);
    bool ready = source_ok && fits && cost <= work;
    assert(wrote == ready);
    assert(ok == (ready && write_ok));
    if (ok) {
        assert(r.pos == consumed);
        assert(m.result.remaining == work - cost && m.result.spent == cost);
        assert(output_len == size);
        if (watch < size) assert(output_byte == byte);
    }
}
