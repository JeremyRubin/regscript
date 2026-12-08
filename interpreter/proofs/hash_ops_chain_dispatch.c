#include "../internal.h"
#include <assert.h>
#define rs_operand unused_concrete_operand
#define rs_segments unused_concrete_segments
#define rs_write_value unused_concrete_write
#include "../memory.c"
#undef rs_operand
#undef rs_segments
#undef rs_write_value
#include "hash_segments_contract.h"

extern uint8_t nondet_byte(void);
extern uint16_t nondet_u16(void);
extern uint32_t nondet_u32(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);

static uint8_t state[520], encoded[520], output[32], expected_selector[2];
static unsigned state_len, field_len, width, size, stop, dst, watched, reads;
static uint64_t start;
static uint32_t extra_work;
static bool available[2], host_ok, write_ok, called, wrote, fast;

/* HASH checks the production summation loop for this segment contract.
 * check_hash_rounds.sh checks the production work formula for every input.
 * Here their observed arguments and results connect the two obligations. */
size_t resolved_total(const RsSpan *parts, size_t n)
{
    assert(parts == resolved_parts && n == count);
    return offsets[n];
}

size_t resolved_chain_work(size_t bytes, size_t parts, unsigned w, unsigned n, unsigned rounds)
{
    assert(bytes == offsets[count] && parts == count && w == width && n == size);
    assert(start <= stop && rounds == stop - (unsigned)start);
    return extra_work;
}

bool rs_operand(Machine *m, Reader *r, RsSpan *value)
{
    assert(m == frame.machine);
    check_machine(frame);
    uint8_t sel;
    bool read = rs_byte(r, &sel);
    assert(read && reads < 2 && sel == expected_selector[reads]);
    *value = reads ? (RsSpan){encoded,field_len} : (RsSpan){state,state_len};
    return available[reads++];
}

static bool observe(const RsSpan *parts, size_t n, RsSpan value,
                       unsigned first, unsigned end, unsigned w, uint8_t *out)
{
    check_machine(frame);
    assert(!called && parts == resolved_parts && n == count && value.data == state && value.len == size);
    assert(first == start && first < end && end == stop && w == width);
    if (selected < count) assert(parts[selected].data == captured.data && parts[selected].len == captured.len);
    called = true;
    memcpy(out, output, 32);
    return host_ok;
}

static bool accelerate(void *user, const RsSpan *parts, size_t n, RsSpan value,
                       unsigned first, unsigned end, unsigned w, uint8_t *out)
{
    (void)user;
    assert(fast);
    return observe(parts,n,value,first,end,w,out);
}

bool resolved_fallback(Machine *m, RsSpan parts[64], size_t n, RsSpan value,
                       unsigned first, unsigned end, unsigned w, uint8_t *out)
{
    assert(m == frame.machine);
    assert(!fast);
    return observe(parts,n,value,first,end,w,out);
}

bool rs_write_value(Machine *m, unsigned dest, RsSpan result)
{
    assert(m == frame.machine);
    check_hash_frame();
    assert(!wrote && dest == dst && result.len == size);
    if (start == stop) assert(result.data == state);
    else if (watched < size) assert(result.data[watched] == output[watched]);
    wrote = true;
    return write_ok;
}

int main(void)
{
    called = wrote = false;
    reads = 0;
    uint8_t args[4];
    __CPROVER_havoc_object(&args);
    expected_selector[0] = args[0];
    expected_selector[1] = args[1];
    stop = args[2];
    width = 1 + (args[3] >> 5);
    size = 1 + (args[3] & 31);
    available[0] = nondet_bool();
    available[1] = nondet_bool();
    count = nondet_byte();
    __CPROVER_assume(count <= 64);
    selected = nondet_byte();
    watched = nondet_byte();
    collected = nondet_bool();
    collection_cost = nondet_u16();
    extra_work = nondet_u32();
    __CPROVER_havoc_object(&offsets);
    __CPROVER_assume(offsets[0] == 0);
    uint16_t total = offsets[count];
    __CPROVER_havoc_object(&encoded);
    __CPROVER_havoc_object(&state);
    __CPROVER_havoc_object(&output);
    state_len = nondet_u16();
    field_len = nondet_u16();
    __CPROVER_assume(field_len <= 520 && state_len <= 520);
    start = 0;
    if (field_len <= 8)
        for (unsigned i = 0; i < field_len; ++i) start = (start << 8) + encoded[i];
    dst = nondet_byte();
    __CPROVER_assume(dst <= 15);
    host_ok = nondet_bool();
    write_ok = nondet_bool();
    fast = nondet_bool();
    const RsVerifier v = {.chain = fast ? accelerate : NULL};
    Machine m = nondet_machine();
    m.v = &v;
    uint32_t work = m.result.remaining, spent = m.result.spent;
    uint32_t old_calls = m.result.hash_calls, old_blocks = m.result.hash_blocks;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    unsigned rounds = start <= stop ? stop - (unsigned)start : 0;
    unsigned blocks = rounds * ((total + width + size + 72) / 64);
    __CPROVER_assume(old_calls <= UINT32_MAX - rounds && old_blocks <= UINT32_MAX - blocks);
    frame = observe_machine(&m);
    Reader r = {{args,sizeof(args)},0};
    bool ok = debit(&m,1) && rs_hash_op(&m,&r,OP_CHAIN,dst);
    bool valid = available[0] && available[1] && field_len <= 8 && collected && count <= 62 &&
        total + width + size <= 1024 && state_len == size && start <= stop;
    if (!valid) {
        assert(!ok && !wrote && !called);
        return 0;
    }
    uint64_t cost = (uint64_t)1 + collection_cost + extra_work;
    bool paid = cost <= work;
    assert(called == (paid && rounds != 0));
    assert(wrote == (paid && (rounds == 0 || host_ok)) && ok == (wrote && write_ok));
    if (ok) {
        assert(m.result.remaining == work - cost && m.result.spent == spent + cost);
        assert(m.result.hash_calls == old_calls + rounds);
        assert(m.result.hash_blocks == old_blocks + blocks);
        check_hash_frame();
    }
}
