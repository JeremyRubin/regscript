#include "internal.h"
#include "policy.h"
#include "packed.h"

/* Count padded message blocks even when an implementation reuses a midstate. */
/* BEGIN Lean: blocks */
static size_t blocks(size_t len)
{
    return units(len + 9, 64);
}
/* END Lean: blocks */

/* BEGIN Lean: vector_work */
static size_t vector_work(size_t length, size_t parts)
{
    return blocks(length) + units(parts, 8);
}
/* END Lean: vector_work */

/* BEGIN Lean: chain_work */
static size_t chain_work(size_t prefix, size_t parts, unsigned width, unsigned size, unsigned rounds)
{
    size_t setup = 1 + units(parts + 2, 8);
    return rounds ? setup + prefix / 64 + rounds * blocks(prefix % 64 + width + size) : setup;
}
/* END Lean: chain_work */

/* BEGIN Lean: declared_chain_work */
static size_t declared_chain_work(size_t prefix, size_t parts, unsigned width, unsigned size, unsigned rounds)
{
    size_t revisits = rounds ? rounds - 1 : 0;
    return 1 + units(parts + 2, 8) + rounds * blocks(prefix + width + size)
           + units(revisits * parts, 8);
}
/* END Lean: declared_chain_work */

/* BEGIN Lean: path_blocks */
static size_t path_blocks(size_t preimage, unsigned size, unsigned depth, unsigned leaf)
{
    return depth * blocks(preimage) + leaf * blocks(preimage - size);
}
/* END Lean: path_blocks */

/* BEGIN Lean: path_work */
static size_t path_work(size_t logical_blocks, unsigned depth, unsigned leaf)
{
    return 1 + units(2 + depth, 8) + logical_blocks + depth + leaf;
}
/* END Lean: path_work */

/* BEGIN Lean: declared_path_work */
static size_t declared_path_work(size_t preimage, unsigned depth, unsigned leaf)
{
    return 1 + units(2 + depth, 8) + (depth + leaf) * (blocks(preimage) + 1);
}
/* END Lean: declared_path_work */

/* BEGIN Lean: total_length */
static size_t total_length(const RsSpan *parts, size_t count)
{
    size_t n = 0;
    for (size_t i = 0; i < count; ++i) n += parts[i].len;
    return n;
}
/* END Lean: total_length */

/* BEGIN Lean: digest */
static bool digest(Machine *m, RsHash algorithm, const RsSpan *parts, size_t count, uint8_t *out)
{
    return m->v->digest && m->v->digest(m->v->user, algorithm, parts, count, out);
}
/* END Lean: digest */

/* BEGIN Lean: hash_vector */
static bool hash_vector(Machine *m, Reader *r, unsigned dst)
{
    uint8_t width, out[32];
    RsSpan parts[64];
    size_t count;
    if (m->deques) {
        uint8_t selectors;
        if (!rs_hash_fields(r, &width, &selectors) ||
                !rs_segment_list(m, r, parts, &count, selectors)) return false;
    } else if (!rs_byte(r, &width) || width == 0 || width > 32 ||
            !rs_segments(m, r, parts, &count)) return false;
    size_t length = total_length(parts, count);
    if (length > 1024 || !debit(m, vector_work(length, count)) || !digest(m, RS_SHA256,
            parts, count, out)) return false;
    ++m->result.hash_calls;
    m->result.hash_blocks += (uint32_t)blocks(length);
    return rs_write_value(m, dst, (RsSpan){out, width});
}
/* END Lean: hash_vector */

/* BEGIN Lean: read_integer */
static bool read_integer(RsSpan data, uint64_t *value)
{
    if (data.len > 8) return false;
    *value = 0;
    for (size_t i = 0; i < data.len; ++i) *value = (*value << 8) | data.data[i];
    return true;
}
/* END Lean: read_integer */

/* BEGIN Lean: put_be */
static void put_be(uint8_t bytes[8], size_t width, uint64_t value)
{
    while (width) {
        bytes[--width] = (uint8_t)value;
        value >>= 8;
    }
}
/* END Lean: put_be */

/* The caller reserves two vector slots and has already paid for all rounds. */
/* BEGIN Lean: digest_chain */
static bool digest_chain(Machine *m, RsSpan parts[64], size_t count, RsSpan state, unsigned start,
        unsigned end, unsigned width, uint8_t out[32])
{
    uint8_t counter[8] = {0}, next[32];
    parts[count] = (RsSpan){counter, width};
    parts[count + 1] = state;
    for (unsigned j = start; j < end; ++j) {
        counter[width - 1] = (uint8_t)j;
        /* end is an immediate byte */
        if (!digest(m, RS_SHA256, parts, count + 2, next)) return false;
        memcpy(out, next, state.len);
        parts[count + 1] = (RsSpan){out, state.len};
    }
    return true;
}
/* END Lean: digest_chain */

/* BEGIN Lean: chain */
static bool chain(Machine *m, Reader *r, unsigned dst)
{
    RsSpan state, start_bytes, parts[64];
    uint8_t end, widths, out[32];
    uint64_t start;
    size_t count;
    if (!rs_operand(m, r, &state) || !rs_operand(m, r, &start_bytes) || !rs_byte(r, &end) ||
            !rs_byte(r, &widths) || !read_integer(start_bytes, &start) || !rs_segments(m,
            r, parts, &count)) return false;
    unsigned width = 1 + (widths >> 5), size = 1 + (widths & 31);
    size_t prefix = total_length(parts, count);
    if (count > 62 || prefix + width + size > 1024 || state.len != size || start > end) return false;
    unsigned rounds = end - (unsigned)start;
    size_t work = m->deques ? declared_chain_work(prefix, count, width, size, rounds) : chain_work(prefix,
            count, width, size, rounds);
    if (!debit(m, work)) return false;
    if (!rounds) return rs_write_value(m, dst, state);
    bool ok = m->v->chain ? m->v->chain(m->v->user, parts, count, state, (unsigned)start,
            end, width, out) : digest_chain(m, parts, count, state, (unsigned)start, end,
            width, out);
    if (!ok) return false;
    m->result.hash_calls += rounds;
    m->result.hash_blocks += (uint32_t)(rounds * blocks(prefix + width + size));
    return rs_write_value(m, dst, (RsSpan){out, size});
}
/* END Lean: chain */

/* BEGIN Lean: path */
static bool path(Machine *m, Reader *r, unsigned dst)
{
    RsSpan prefix, index_bytes, node, siblings;
    uint8_t mode, widths, selector;
    uint64_t index;
    if (!rs_operand(m, r, &prefix) || !rs_operand(m, r, &index_bytes) ||
            !read_integer(index_bytes, &index) || !rs_byte(r, &mode) || !rs_byte(r,
            &widths) || !rs_byte(r, &selector)) return false;
    unsigned width = 1 + (widths >> 5), size = 1 + (widths & 31);
    unsigned depth = mode & 127, leaf = mode >> 7;
    if (index > (UINT64_MAX >> (8 * (8 - width)))) return false;
    if (selector == 0xff) {
        if (!rs_take(&m->stream, size, &node)) return false;
    } else if (!rs_source(m, selector, &node)) {
        return false;
    }
    if (node.len != size || !rs_take(&m->stream, depth * size, &siblings)) return false;
    size_t preimage = prefix.len + 2 * width + 2 * size;
    size_t logical_blocks = path_blocks(preimage, size, depth, leaf);
    size_t work = m->deques ? declared_path_work(preimage, depth, leaf) : path_work(logical_blocks,
            depth, leaf);
    if (preimage > 1024 || !debit(m, work)) return false;
    uint8_t height_bytes[8] = {0}, address[8], out[32], current[32];
    RsSpan parts[5] = {prefix, {height_bytes, width}, {address, width}, node, {NULL, 0}};
    if (leaf) {
        put_be(address, width, index);
        if (!digest(m, RS_SHA256, parts, 4, out)) return false;
        memcpy(current, out, size);
        node = (RsSpan){current, size};
    }
    for (unsigned h = 1; h <= depth; ++h) {
        RsSpan sibling = {siblings.data + (h - 1) * size, size};
        bool right = (index & 1u) != 0;
        parts[3] = right ? sibling : node;
        parts[4] = right ? node : sibling;
        index >>= 1;
        height_bytes[width - 1] = (uint8_t)h;
        put_be(address, width, index);
        if (!digest(m, RS_SHA256, parts, 5, out)) return false;
        memcpy(current, out, size);
        node = (RsSpan){current, size};
    }
    m->result.hash_calls += depth + leaf;
    m->result.hash_blocks += (uint32_t)logical_blocks;
    return rs_write_value(m, dst, node);
}
/* END Lean: path */

/* BEGIN Lean: rs_hash_op */
bool rs_hash_op(Machine *m, Reader *r, unsigned op, unsigned dst)
{
    switch (op) {
    case OP_HASH:
        return hash_vector(m, r, dst);
    case OP_PATH:
        return path(m, r, dst);
    case OP_CHAIN:
        return chain(m, r, dst);
    default:
        return false;
    }
}
/* END Lean: rs_hash_op */

/* BEGIN Lean: rs_policy_hash */
bool rs_policy_hash(Machine *m, unsigned kind, RsSpan value, unsigned dst)
{
    RsHash first = RS_SHA256, last;
    switch (kind) {
    case P_RIPEMD160:
        first = last = RS_RIPEMD160;
        break;
    case P_SHA1:
        first = last = RS_SHA1;
        break;
    case P_HASH256:
        last = RS_SHA256;
        break;
    case P_HASH160:
        last = RS_RIPEMD160;
        break;
    default:
        return false;
    }
    unsigned calls = first == RS_SHA256 ? 2 : 1;
    size_t logical_blocks = blocks(value.len) + calls - 1;
    uint8_t out[32], inner[32];
    size_t ripemd_blocks = first == RS_RIPEMD160 ? logical_blocks : last == RS_RIPEMD160;
    if (!debit(m, calls + logical_blocks + units(ripemd_blocks, 4))) return false;
    if (calls == 2) {
        if (!digest(m, first, &value, 1, inner)) return false;
        value = (RsSpan){inner, 32};
    }
    if (!digest(m, last, &value, 1, out)) return false;
    m->result.hash_calls += calls;
    m->result.hash_blocks += (uint32_t)logical_blocks;
    return rs_write_value(m, dst, (RsSpan){out, last == RS_SHA256 ? 32u : 20u});
}
/* END Lean: rs_policy_hash */
