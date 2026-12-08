#include "machine_frame.h"
#include "../policy.h"

#include <assert.h>

extern uint64_t regscript_policy_arithmetic_low(uint8_t kind, uint64_t x, uint64_t y);
extern uint64_t nondet_u64(void);
extern uint8_t nondet_u8(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);

/* The operand and word codecs are separate contracts. Symbolic decoded
   words include every bit pattern and either lookup or decode can fail. */
static uint8_t header[3], tokens[2];
static bool source_ok[2], decode_ok[2], write_ok[2];
static unsigned sources, writes, destination;
static uint64_t x, y, high_result, low_result;

bool rs_byte(Reader *r, uint8_t *out)
{
    if (r->pos == r->bytes.len) return false;
    *out = r->bytes.data[r->pos++];
    return true;
}

static MachineFrame frame;

bool rs_operand(Machine *m, Reader *r, RsSpan *out)
{
    assert(m == frame.machine);
    uint8_t selector;
    assert(sources < 2);
    bool available = rs_byte(r, &selector);
    assert(available);
    assert(selector == header[(CHECK_OP == P_MUL) + sources]);
    *out = (RsSpan){tokens + sources, 1};
    return source_ok[sources++];
}

bool decoded_word(RsSpan span, uint64_t *out)
{
    assert(span.len == 1 && (span.data == tokens || span.data == tokens + 1));
    bool second = span.data == tokens + 1;
    *out = second ? y : x;
    return decode_ok[second];
}

uint64_t checked_high(uint64_t a, uint64_t b)
{
    assert(a == x && b == y);
    return high_result;
}

bool write_word(Machine *m, unsigned dst, uint64_t word)
{
    assert(m == frame.machine);
    assert(writes <= (CHECK_OP == P_MUL));
    bool high = CHECK_OP == P_MUL && !writes;
    assert(dst == (high ? header[0] : destination));
    assert(word == (high ? high_result : low_result));
    return write_ok[writes++];
}

int main(void)
{
    __CPROVER_havoc_object(&header);
    for (unsigned i = 0; i < 2; ++i) {
        source_ok[i] = nondet_bool();
        decode_ok[i] = nondet_bool();
        write_ok[i] = nondet_bool();
    }
    x = nondet_u64();
    y = nondet_u64();
    high_result = nondet_u64();
    low_result = regscript_policy_arithmetic_low(CHECK_OP, x, y);
    destination = nondet_u8();
    __CPROVER_assume(destination < 16);
    sources = writes = 0;
    bool mul = CHECK_OP == P_MUL;
    Reader r = {{header, mul && nondet_bool() ? 0u : (mul ? 3u : 2u)}, 0};
    Machine m = nondet_machine();
    uint32_t work = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    bool header_ok = !mul || (r.bytes.len && header[0] <= 15 && work >= 1);
    bool ready = header_ok && source_ok[0] && source_ok[1] && decode_ok[0] && decode_ok[1];
    frame = observe_machine(&m);
    bool ok = rs_policy_op(&m, &r, CHECK_OP, destination);
    assert(sources == (header_ok ? 1u + source_ok[0] : 0u));
    assert(writes == (ready ? 1u + (mul && write_ok[0]) : 0u));
    assert(ok == (ready && write_ok[0] && (!mul || write_ok[1])));
    if (ok) {
        check_machine(frame);
        assert(r.pos == r.bytes.len);
        assert(m.result.remaining == work - mul && m.result.spent == spent + mul);
    }
}
