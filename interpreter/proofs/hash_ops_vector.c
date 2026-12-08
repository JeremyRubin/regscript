#include "../internal.h"
#include <assert.h>
#include <stddef.h>
#define rs_segments unused_concrete_segments
#define rs_write_value unused_concrete_write
#include "../memory.c"
#undef rs_segments
#undef rs_write_value

extern uint8_t nondet_byte(void);
extern uint16_t nondet_u16(void);
extern uint32_t nondet_u32(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);
extern uint32_t regscript_vector_cost(uint16_t, uint8_t);

static RsSpan captured;
static uint16_t offsets[65];
static unsigned count, selected, watched, dst, width, calls, writes;
static bool collected, digest_ok, write_ok;
static uint32_t collection_cost;
static uint8_t output[32];

/* The proof starts with a decoded instruction. The independent segment
 * contract supplies the ordered spans and the work used to obtain them. */
bool rs_segments(Machine *m, Reader *r, RsSpan parts[64], size_t *n)
{
    if (!collected || !debit(m, collection_cost)) return false;
    __CPROVER_havoc_slice(parts, sizeof(RsSpan) * 64);
    for (unsigned i = 0; i < 64; ++i) {
        if (i < count) {
            __CPROVER_assume(offsets[i] <= offsets[i + 1] && parts[i].len <= RS_VALUE_BYTES);
            __CPROVER_assume(parts[i].len == (size_t)offsets[i + 1] - offsets[i]);
        }
    }
    if (selected < count) captured = parts[selected];
    r->pos = r->bytes.len;
    *n = count;
    return true;
}

static bool digest(void *user, RsHash algorithm, const RsSpan *parts, size_t n, uint8_t *out)
{
    (void)user;
    assert(calls == 0 && algorithm == RS_SHA256 && n == count);
    if (selected < count) {
        assert(parts[selected].data == captured.data);
        assert(parts[selected].len == captured.len);
    }
    ++calls;
    memcpy(out, output, 32);
    return digest_ok;
}

bool rs_write_value(Machine *m, unsigned dest, RsSpan value)
{
    (void)m;
    assert(writes == 0 && dst == dest && value.len == width);
    if (watched < width) assert(value.data[watched] == output[watched]);
    ++writes;
    return write_ok;
}

int main(void)
{
    calls = writes = 0;
    uint8_t operand = nondet_byte();
    width = operand;
    count = nondet_byte();
    __CPROVER_assume(count <= 64);
    dst = nondet_byte();
    __CPROVER_assume(dst <= 15);
    selected = nondet_byte();
    watched = nondet_byte();
    collected = nondet_bool();
    digest_ok = nondet_bool();
    write_ok = nondet_bool();
    collection_cost = nondet_u16();
    __CPROVER_havoc_object(&output);
    __CPROVER_havoc_object(&offsets);
    __CPROVER_assume(offsets[0] == 0);
    uint16_t total = offsets[count];
    const RsVerifier v = {.digest = digest};
    Machine m = nondet_machine();
    m.v = &v;
    uint32_t work = m.result.remaining, spent = m.result.spent, old_calls = m.result.hash_calls;
    uint32_t blocks = ((unsigned)total + 72) / 64, old_blocks = m.result.hash_blocks;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX && old_calls < UINT32_MAX);
    __CPROVER_assume(old_blocks <= UINT32_MAX - blocks);
    unsigned probe = nondet_u32();
    __CPROVER_assume(probe < sizeof(m));
    uint8_t before = ((uint8_t *)&m)[probe];
    Reader args = {{&operand,1},0};
    uint32_t cost = 1 + collection_cost + regscript_vector_cost(total, (uint8_t)count);
    bool ready = width >= 1 && width <= 32 && collected && total <= 1024 && cost <= work;
    bool ok = debit(&m, 1) && rs_hash_op(&m, &args, OP_HASH, dst);
    assert(ok == (ready && digest_ok && write_ok));
    assert(calls == (unsigned)ready && writes == (unsigned)(ready && digest_ok));
    if (ok) {
        assert(m.result.remaining == work - cost && m.result.spent == spent + cost);
        assert(m.result.hash_calls == old_calls + 1 && m.result.hash_blocks == old_blocks + blocks);
        if (probe < offsetof(Machine, result) || probe >= offsetof(Machine, result) + sizeof(RsResult))
            assert(((uint8_t *)&m)[probe] == before);
    }
}
