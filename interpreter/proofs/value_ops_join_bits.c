#include "value_ops_state.h"

#include <assert.h>

extern uint8_t regscript_join_bits_fits(uint64_t high, uint64_t low, uint8_t shift, uint8_t width);
extern uint64_t regscript_join_bits_value(uint64_t high, uint64_t low, uint8_t shift);
extern uint8_t nondet_byte(void);
extern bool nondet_bool(void);

static RsSpan source[2];
static uint8_t selectors[2], destination, observed, output;
static bool available[2], write_ok, wrote;
static unsigned calls;
static size_t length;

static bool operand(Machine *m, Reader *r, RsSpan *result)
{
    (void)m;
    uint8_t sel;
    assert(calls < 2);
    if (!rs_byte(r, &sel)) return false;
    unsigned index = calls++;
    assert(sel == selectors[index]);
    *result = source[index];
    return available[index];
}

static bool save(Machine *m, unsigned dst, RsSpan value)
{
    (void)m;
    assert(dst == destination && !wrote);
    wrote = true;
    length = value.len;
    if (observed < length) output = value.data[observed];
    return write_ok;
}

#define rs_operand operand
#define rs_write_value save
#include "../values.c"

static uint64_t reference_word(RsSpan value)
{
    uint64_t n = 0;
    for (size_t i = 0; i < value.len; ++i) n = n * 256 + value.data[i];
    return n;
}

int main(void)
{
    uint8_t a[RS_VALUE_BYTES], b[RS_VALUE_BYTES], args[4];
    __CPROVER_havoc_object(&a);
    __CPROVER_havoc_object(&b);
    __CPROVER_havoc_object(&args);
    /* Each oversize source is rejected before its first byte is read. */
    extern uint16_t nondet_length(void);
    uint16_t n = nondet_length(), m = nondet_length();
    __CPROVER_assume(n <= sizeof(a) && m <= sizeof(b));
    source[0] = (RsSpan){a, n};
    source[1] = (RsSpan){b, m};
    selectors[0] = args[0];
    selectors[1] = args[1];
    available[0] = nondet_bool();
    available[1] = nondet_bool();
    write_ok = nondet_bool();
    observed = nondet_byte();
    destination = nondet_byte();
    __CPROVER_assume(destination < 16);

    Machine machine = nondet_machine();
    ValueState state = observe_state(&machine);
    Reader r = {{args, sizeof(args)}, 0};
    bool ok = rs_base_op(&machine, &r, OP_JOIN_BITS, destination);
    bool ready = available[0] && available[1] && n <= 8 && m <= 8;
    uint64_t hi = 0, lo = 0;
    if (ready) {
        hi = reference_word(source[0]);
        lo = reference_word(source[1]);
        ready = regscript_join_bits_fits(hi, lo, args[2], args[3]);
    }
    assert(ok == (ready && write_ok) && wrote == ready);
    if (ok) {
        assert(r.pos == sizeof(args) && length == args[3]);
        check_state(&machine, state, 0);
        if (observed < length) {
            uint64_t v = regscript_join_bits_value(hi, lo, args[2]);
            assert(output == (uint8_t)(v >> (8 * (length - 1 - observed))));
        }
    }
}
