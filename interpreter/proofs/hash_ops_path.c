#include "machine_frame.h"
#include <assert.h>
#define rs_operand unused_concrete_operand
#define rs_source unused_concrete_source
#define rs_write_value unused_concrete_write
#include "../memory.c"
#undef rs_operand
#undef rs_source
#undef rs_write_value

extern uint8_t nondet_byte(void);
extern uint16_t nondet_u16(void);
extern uint32_t nondet_u32(void);
extern Machine nondet_machine(void);
extern uint64_t nondet_u64(void);
extern bool nondet_bool(void);

static uint8_t witness[32 * 128], source[520], pre[520], index_field[520], answers[128];
static uint8_t packed, mode, selector, dest;
static unsigned prelen, width, size, depth, leaf, lane, watched, next_height, fail_at;
static uint64_t initial_index, expected_index;
static uint32_t blocks, extra_work;

/* check_hash_rounds.sh verifies both pricing helpers over every input.
 * Here their arbitrary results must reach the right debit and counter. */
size_t resolved_path_blocks(size_t preimage, unsigned n, unsigned d, unsigned l)
{
    assert(preimage == prelen + 2 * width + 2 * size && n == size && d == depth && l == leaf);
    return blocks;
}

size_t resolved_path_work(size_t logical, unsigned d, unsigned l)
{
    assert(logical == blocks && d == depth && l == leaf);
    return extra_work;
}

static const uint8_t *node, *siblings;
static bool write_ok, wrote, available[2], node_available, ready_for_hash;
static unsigned field_len, src_len, reads;
static uint8_t selectors[2];

bool rs_operand(Machine *m, Reader *r, RsSpan *value)
{
    (void)m;
    uint8_t s;
    bool ok = rs_byte(r, &s);
    assert(ok && reads < 2 && s == selectors[reads]);
    size_t offset = field_len <= 8 ? 8 - field_len : 0;
    *value = reads ? (RsSpan){index_field + offset,field_len} : (RsSpan){pre,prelen};
    return available[reads++];
}

bool rs_source(Machine *m, uint8_t s, RsSpan *value)
{
    (void)m;
    assert(s == selector && s != 255);
    *value = (RsSpan){source,src_len};
    return node_available;
}

bool rs_write_value(Machine *m, unsigned dst, RsSpan value)
{
    (void)m;
    assert(!wrote && dst == dest && value.len == size && next_height == depth + 1);
    if (depth || leaf) assert(value.data[watched] == answers[depth]);
    else assert(value.data == node);
    wrote = true;
    return write_ok;
}

static bool step(void *user, RsHash alg, const RsSpan *parts, size_t count, uint8_t *out)
{
    (void)user;
    assert(ready_for_hash);
    unsigned h = next_height;
    assert(alg == RS_SHA256 && h <= depth && count == (h ? 5 : 4));
    assert(parts[0].data == pre && parts[0].len == prelen);
    assert(parts[1].len == width && parts[2].len == width);
    assert(parts[1].data[lane] == (lane + 1 == width ? h : 0));
    bool right = h && (expected_index & 1);
    if (h) expected_index >>= 1;
    assert(parts[2].data[lane] == (uint8_t)(expected_index >> (8 * (width - 1 - lane))));
    RsSpan child = parts[right ? 4 : 3];
    assert(child.len == size);
    if (h == 0 || (h == 1 && !leaf)) assert(child.data == node);
    else assert(child.data[watched] == answers[h - 1]);
    if (h) {
        RsSpan sibling = parts[right ? 3 : 4];
        assert(sibling.data == siblings + (h - 1) * size && sibling.len == size);
    }
    if (h == fail_at) return false;
    __CPROVER_havoc_slice(out, 32);
    out[watched] = answers[h];
    ++next_height;
    return true;
}

int main(void)
{
    wrote = false;
    reads = 0;
    selectors[0] = nondet_byte();
    selectors[1] = nondet_byte();
    available[0] = nondet_bool();
    available[1] = nondet_bool();
    node_available = nondet_bool();
    packed = nondet_byte();
    mode = nondet_byte();
    size = 1 + (packed & 31);
    width = 1 + (packed >> 5);
    depth = mode & 127;
    leaf = mode >> 7;
    selector = nondet_byte();
    dest = nondet_byte();
    __CPROVER_assume(dest < 16);
    __CPROVER_havoc_object(&source);
    __CPROVER_havoc_object(&pre);
    __CPROVER_havoc_object(&answers);
    prelen = nondet_u16();
    __CPROVER_assume(prelen <= 520);
    lane = nondet_byte();
    watched = nondet_byte();
    __CPROVER_assume(lane < width && watched < size);
    expected_index = initial_index = nondet_u64();
    field_len = nondet_u16();
    src_len = nondet_u16();
    __CPROVER_assume(field_len <= 520 && src_len <= 520);
    if (!field_len) __CPROVER_assume(!initial_index);
    else if (field_len <= 8) __CPROVER_assume(initial_index <= (UINT64_MAX >> (8 * (8 - field_len))));
    for (unsigned i = 0; i < 8; ++i) index_field[i] = (uint8_t)(initial_index >> (8 * (7 - i)));
    next_height = leaf ? 0 : 1;
    fail_at = nondet_byte();
    write_ok = nondet_bool();
    uint8_t args[] = {selectors[0],selectors[1],mode,packed,selector};
    Reader r = {{args, sizeof(args)}, 0};
    const RsVerifier v = {.digest = step};
    uint32_t witness_len = nondet_u32(), cursor = nondet_u32();
    __CPROVER_assume(cursor <= witness_len && witness_len <= 4000000);
    /* The opcode reads at most one node and 127 siblings. span_at_cursor
       and prefix_covers relate this bounded window to the full witness. */
    uint32_t unread = witness_len - cursor;
    size_t window = unread < sizeof(witness) ? unread : sizeof(witness);
    __CPROVER_havoc_object(&witness);
    extra_work = nondet_u32();
    blocks = nondet_u32();
    Machine m = nondet_machine();
    m.v = &v;
    m.stream = (Reader){{witness,window},0};
    uint32_t work = m.result.remaining, spent = m.result.spent;
    uint32_t old_blocks = m.result.hash_blocks, old_calls = m.result.hash_calls;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    __CPROVER_assume(old_blocks <= UINT32_MAX - blocks && old_calls <= UINT32_MAX - (depth + leaf));
    bool from_stream = selector == 255;
    node = from_stream ? witness : source;
    siblings = witness + (from_stream ? size : 0);
    unsigned used = (depth + (unsigned)from_stream) * size;
    uint64_t cost = 1 + (uint64_t)extra_work;
    bool valid = available[0] && available[1] && field_len <= 8 &&
        initial_index <= (UINT64_MAX >> (8 * (8 - width))) &&
        (from_stream || (node_available && src_len == size)) && used <= witness_len - cursor && cost <= work;
    ready_for_hash = valid;
    bool complete = valid && (fail_at > depth || (!leaf && !fail_at));
    MachineFrame frame = observe_machine(&m);
    __CPROVER_assume(!FRAME_FIELD(frame, stream.pos) && !FRAME_FIELD(frame, result.hash_calls) &&
                     !FRAME_FIELD(frame, result.hash_blocks));
    bool ok = debit(&m,1) && rs_hash_op(&m, &r, OP_PATH, dest);
    assert(wrote == complete && ok == (complete && write_ok));
    if (complete) {
        assert(m.stream.pos == used && cursor + m.stream.pos <= witness_len && m.result.hash_calls == old_calls + depth + leaf);
        assert(m.result.remaining == work - cost && m.result.spent == spent + cost);
        assert(m.result.hash_blocks == old_blocks + blocks);
        check_machine(frame);
    } else if (valid) {
        assert(next_height == fail_at);
    } else {
        assert(next_height == (leaf ? 0u : 1u));
    }
}
