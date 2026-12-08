#include "../internal.h"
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
extern uint64_t nondet_u64(void);
extern bool nondet_bool(void);

static uint8_t witness[32 * 128], source[32], pre[520], index_field[8], answers[128];
static uint8_t packed, mode, selector, dest;
static unsigned prelen, width, size, depth, leaf, lane, watched, next_height, fail_at;
static uint64_t initial_index, expected_index;
static const uint8_t *node, *siblings;
static bool write_ok, wrote;

bool rs_operand(Machine *m, Reader *r, RsSpan *value)
{
    (void)m;
    uint8_t s;
    bool ok = rs_byte(r, &s);
    assert(ok && (s == 0 || s == 1));
    *value = s ? (RsSpan){index_field,8} : (RsSpan){pre,prelen};
    return true;
}

bool rs_source(Machine *m, uint8_t s, RsSpan *value)
{
    (void)m;
    assert(s == selector && s != 255);
    *value = (RsSpan){source,size};
    return true;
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
    __CPROVER_havoc_object(&witness);
    __CPROVER_havoc_object(&answers);
    prelen = nondet_u16();
    __CPROVER_assume(prelen <= 520);
    lane = nondet_byte();
    watched = nondet_byte();
    __CPROVER_assume(lane < width && watched < size);
    expected_index = initial_index = nondet_u64();
    __CPROVER_assume(initial_index <= (UINT64_MAX >> (8 * (8 - width))));
    for (unsigned i = 0; i < 8; ++i) index_field[i] = (uint8_t)(initial_index >> (8 * (7 - i)));
    next_height = leaf ? 0 : 1;
    fail_at = nondet_byte();
    write_ok = nondet_bool();
    uint8_t args[] = {0,1,mode,packed,selector};
    Reader r = {{args, sizeof(args)}, 0};
    const RsVerifier v = {.digest = step};
    Machine m = {.v = &v, .result.remaining = UINT32_MAX, .stream = {{witness,sizeof(witness)},0}};
    bool from_stream = selector == 255;
    node = from_stream ? witness : source;
    siblings = witness + (from_stream ? size : 0);
    bool complete = fail_at > depth || (!leaf && !fail_at);
    bool ok = rs_hash_op(&m, &r, OP_PATH, dest);
    assert(wrote == complete && ok == (complete && write_ok));
    if (complete) {
        assert(m.stream.pos == (depth + (unsigned)from_stream) * size);
        assert(m.result.hash_calls == depth + leaf);
    } else {
        assert(next_height == fail_at);
    }
}
