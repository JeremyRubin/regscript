/* SPDX-License-Identifier: BSD-3-Clause */
#include "internal.h"
#include "policy.h"
#include "sha256.h"

/* BEGIN Lean: initial_states */
static const uint8_t initial_states[7][40] = {
    {0x6a, 0x9, 0xe6, 0x67, 0xbb, 0x67, 0xae, 0x85, 0x3c, 0x6e, 0xf3, 0x72, 0xa5, 0x4f, 0xf5, 0x3a, 0x51, 0xe, 0x52, 0x7f, 0x9b, 0x5, 0x68, 0x8c, 0x1f, 0x83, 0xd9, 0xab, 0x5b, 0xe0, 0xcd, 0x19, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0},
    {0x9c, 0xe0, 0xe4, 0xe6, 0x7c, 0x11, 0x6c, 0x39, 0x38, 0xb3, 0xca, 0xf2, 0xc3, 0xf, 0x50, 0x89, 0xd3, 0xf3, 0x93, 0x6c, 0x47, 0x63, 0x6e, 0x60, 0x7d, 0xb3, 0x3e, 0xea, 0xdd, 0xc6, 0xf0, 0xc9, 0x40, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0},
    {0x23, 0xa8, 0x65, 0xa9, 0xb8, 0xa4, 0xd, 0xa7, 0x97, 0x7c, 0x1e, 0x4, 0xc4, 0x9e, 0x24, 0x6f, 0xb5, 0xbe, 0x13, 0x76, 0x9d, 0x24, 0xc9, 0xb7, 0xb5, 0x83, 0xb5, 0xd4, 0xa8, 0xd2, 0x26, 0xd2, 0x40, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0},
    {0xf5, 0x4, 0xa4, 0x25, 0xd7, 0xf8, 0x78, 0x3b, 0x13, 0x63, 0x86, 0x8a, 0xe3, 0xe5, 0x56, 0x58, 0x6e, 0xee, 0x94, 0x5d, 0xbc, 0x78, 0x88, 0xdd, 0x2, 0xa6, 0xe2, 0xc3, 0x18, 0x73, 0xfe, 0x9f, 0x40, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0},
    {0xd1, 0x29, 0xa2, 0xf3, 0x70, 0x1c, 0x65, 0x5d, 0x65, 0x83, 0xb6, 0xc3, 0xb9, 0x41, 0x97, 0x27, 0x95, 0xf4, 0xe2, 0x32, 0x94, 0xfd, 0x54, 0xf4, 0xa2, 0xae, 0x8d, 0x85, 0x47, 0xca, 0x59, 0xb, 0x40, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0},
    {0x9c, 0xec, 0xba, 0x11, 0x23, 0x92, 0x53, 0x81, 0x11, 0x67, 0x91, 0x12, 0xd1, 0x62, 0x7e, 0xf, 0x97, 0xc8, 0x75, 0x50, 0x0, 0x3c, 0xc7, 0x65, 0x90, 0xf6, 0x11, 0x64, 0x33, 0xe9, 0xb6, 0x6a, 0x40, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0},
    {0x86, 0x1c, 0x7f, 0x7d, 0x9f, 0x9b, 0x85, 0x63, 0x11, 0x2d, 0x48, 0x6, 0x29, 0xf2, 0xfb, 0xdb, 0xdb, 0xe0, 0xb9, 0x25, 0x79, 0x46, 0xb0, 0x77, 0x18, 0xc1, 0xd, 0x51, 0x2e, 0xc8, 0xcb, 0x7f, 0x40, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0}
};
/* END Lean: initial_states */

/* BEGIN Lean: rs_initial_state */
Outcome rs_initial_state(Machine *m, unsigned dst, uint64_t id, bool scan)
{
    if (scan) return COMPLETE;
    return rs_write_value(m, dst, (RsSpan){initial_states[id - 16], 40}) ? COMPLETE : INVALID;
}
/* END Lean: rs_initial_state */

/* Both operands may read the target. Only change its live range once. */
static bool trim(Machine *m, Reader *r, unsigned region)
{
    unsigned id = region & 63;
    if ((region & 64) || id >= m->deques->count) return false;
    DequeBank *bank = &m->deques->banks[id];
    uint64_t front = bank->count, back = 0;
    if (!(region & 128) && (!rs_extension_word(m, r, &front) || !rs_extension_word(m, r, &back)))
        return false;
    if (front > bank->count || back > bank->count - front) return false;
    bank->count -= (uint32_t)(front + back);
    bank->first += (uint32_t)front;
    if (bank->first >= bank->capacity) bank->first -= bank->capacity;
    if (!bank->count) bank->first = 0;
    return true;
}

static bool txget(Machine *m, Reader *r, unsigned dst, unsigned field, bool indexed)
{
    uint64_t index = 0;
    if (indexed && !rs_extension_word(m, r, &index)) return false;
    RsSpan value = {0};
    return m->v->transaction && m->v->transaction(m->v->user, field, index, &value) &&
           value.len <= RS_VALUE_BYTES && rs_write_value(m, dst, value);
}

static DequeBank *hash_bank(Machine *m, unsigned id)
{
    if (id >= m->deques->count) return NULL;
    DequeBank *bank = &m->deques->banks[id];
    return bank->width == 32 && bank->stride == 32 ? bank : NULL;
}

static bool loadpath(Machine *m, Reader *r)
{
    uint8_t id;
    uint64_t index;
    if (!rs_byte(r, &id) || !rs_extension_word(m, r, &index)) return false;
    DequeBank *bank = hash_bank(m, id);
    RsSpan path = {0};
    if (!bank || bank->capacity < 128 || !m->v->transaction ||
            !m->v->transaction(m->v->user, RS_TX_INPUT_PATH, index, &path) ||
            path.len > 4096 || path.len % 32 || !debit(m, units(path.len, 8))) return false;
    if (path.len) memcpy(m->deques->arena + bank->offset, path.data, path.len);
    bank->first = 0;
    bank->count = (uint32_t)(path.len / 32);
    return true;
}

typedef struct {
    uint8_t mode, width, count;
    bool framed;
} StreamFields;

/* BEGIN Lean: stream_fields */
static bool stream_fields(Reader *r, StreamFields *fields)
{
    uint8_t code;
    if (!rs_byte(r, &code)) return false;
    fields->width = (code & 31) + 1;
    fields->count = code >> 5;
    fields->mode = 0xa0;
    fields->framed = false;
    if (fields->count) return true;
    if (!rs_byte(r, &code) || code > 0xc7) return false;
    fields->framed = code >= 0x80;
    if (code == 0 || (code >= 8 && code <= 0xc0)) {
        fields->count = code & 127;
        return true;
    }
    /* Only the implicit form may finalize from the literal IV. */
    if (!rs_byte(r, &fields->mode) || fields->mode == 0xa0 || (fields->mode < 0x80 &&
            fields->width != 1)) return false;
    fields->count = (code & 7) - 1;
    if (fields->count == 6) {
        if (!rs_byte(r, &fields->count) || fields->count < 6) return false;
    }
    return true;
}
/* END Lean: stream_fields */

/* Prefix spans are internal to the host call. The VM still meters at most
 * 64 source segments, including each item of a grouped pop. */
static bool digest_framed(Machine *m, const RsSpan *parts, size_t count, uint8_t *out)
{
    uint8_t lengths[64][8];
    RsSpan spans[128];
    for (size_t i = 0; i < count; ++i) {
        rs_frame_length(lengths[i], parts[i].len);
        spans[2 * i] = (RsSpan){lengths[i], 8};
        spans[2 * i + 1] = parts[i];
    }
    return m->v->digest(m->v->user, spans, 2 * count, out);
}

/* External reads borrow a small authenticated buffer. Save the running
 * context before recycling it and never fetch a cell after writing dst. */
static size_t resume_stream(Machine *m, RsSpan state, RsSpan *parts, size_t count,
                            uint8_t *deferred, StreamFields fields, uint8_t out[103])
{
    bool finish = (fields.mode & 128) != 0;
    if (!m->w->external) {
        if (fields.mode == 0xa0) {
            if (!m->v->digest) return 0;
            bool ok = fields.framed ? digest_framed(m, parts, count, out)
                                    : m->v->digest(m->v->user, parts, count, out);
            return ok ? 32 : 0;
        }
        return rs_sha256_resume(state, parts, count, finish, fields.framed, out);
    }
    size_t first = 0;
    for (size_t i = 0; i < count; ++i) {
        if (!deferred[i]) continue;
        size_t size = rs_sha256_resume(state, parts + first, i - first, false, fields.framed, out);
        if (!size) return 0;
        state = (RsSpan){out, size};
        m->w->external->release_reads(m->w);
        if (!rs_source(m, deferred[i] - 1, &parts[i])) return 0;
        first = i;
    }
    return rs_sha256_resume(state, parts + first, count - first, finish, fields.framed, out);
}

/* BEGIN Lean: stream_join */
static bool stream_join(Machine *m, Reader *r, unsigned dst, bool scan)
{
    uint8_t code;
    if (!rs_byte(r, &code)) return false;
    if (scan) return rs_take(r, code & 127, NULL);
    if (code == 1 && r->pos < r->bytes.len && rs_peek(r) < 0x80) return rs_policy_op(m, r, P_MOVE, dst);
    RsSpan parts[64];
    size_t count;
    if (!rs_segment_list(m, r, parts, &count, code & 127)) return false;
    bool framed = code >= 0x80;
    size_t total = framed ? 8 * count : 0;
    for (size_t i = 0; i < count; ++i) total += parts[i].len;
    if (total > RS_VALUE_BYTES || !debit(m, units(total, 8))) return false;
    uint8_t out[520];
    size_t offset = 0;
    for (size_t i = 0; i < count; ++i) {
        if (framed) {
            rs_frame_length(out + offset, parts[i].len);
            offset += 8;
        }
        if (parts[i].len) memcpy(out + offset, parts[i].data, parts[i].len);
        offset += parts[i].len;
    }
    return rs_write_value(m, dst, (RsSpan){out, total});
}
/* END Lean: stream_join */

/* BEGIN Lean: stream_sha256 */
static bool stream_sha256(Machine *m, Reader *r, unsigned dst, bool scan)
{
    StreamFields fields;
    if (!stream_fields(r, &fields)) return false;
    if (scan) return rs_take(r, fields.count, NULL);
    RsSpan state = {initial_states[0], 40};
    if ((fields.mode & 127) != 0x20) {
        if (!rs_source(m, fields.mode & 127, &state) || state.len < 40 || state.len > 103) return false;
    }
    RsSpan parts[64];
    uint8_t deferred[64];
    size_t count;
    if (!rs_stream_segments(m, r, fields.count, parts, &count, deferred)) return false;
    size_t n = state.len - 40;
    if (fields.framed) n += 8 * count;
    for (size_t i = 0; i < count; ++i) n += parts[i].len;
    bool finish = fields.mode >= 0x80;
    size_t blocks = finish ? units(n + 9, 64) : n / 64;
    if (!debit(m, units(count, 8) + blocks)) return false;
    uint8_t out[103];
    size_t size = resume_stream(m, state, parts, count, deferred, fields, out);
    if (!size) return false;
    ++m->result.hash_calls;
    m->result.hash_blocks += (uint32_t)blocks;
    return rs_write_value(m, dst, (RsSpan){out, finish ? fields.width : size});
}
/* END Lean: stream_sha256 */

/* BEGIN Lean: tapbranch */
static bool tapbranch(Machine *m, Reader *r, unsigned dst)
{
    RsSpan node;
    uint8_t id;
    uint64_t count;
    if (!rs_operand(m, r, &node) || node.len != 32 || !rs_byte(r, &id) ||
            !rs_extension_word(m, r, &count)) return false;
    DequeBank *bank = hash_bank(m, id);
    if (!bank || count > 128 || count > bank->count) return false;
    uint32_t depth = (uint32_t)count;
    if (!debit(m, 1 + units(2 + (size_t)depth, 8) + 4 * depth)) return false;
    /* The saved TapBranch prefix still counts as a logical block per parent. */
    RsSpan tag = {initial_states[2], 40};
    uint8_t out[103];
    uint32_t first = bank->first;
    for (unsigned i = 0; i < depth; ++i) {
        RsSpan sibling = {m->deques->arena + bank->offset + 32 * first, 32};
        bool left = memcmp(node.data, sibling.data, 32) <= 0;
        RsSpan pair[2] = {left ? node : sibling, left ? sibling : node};
        if (rs_sha256_resume(tag, pair, 2, true, false, out) != 32) return false;
        node = (RsSpan){out, 32};
        if (++first == bank->capacity) first = 0;
    }
    bank->count -= depth;
    bank->first = bank->count ? first : 0;
    m->result.hash_calls += depth;
    m->result.hash_blocks += 3 * depth;
    return rs_write_value(m, dst, node);
}
/* END Lean: tapbranch */

/* A scan consumes the complete operand bytes, even in untaken branches.
 * Only execution reads banks, invokes host services or spends work ticks. */
/* BEGIN Lean: rs_extension */
Outcome rs_extension(Machine *m, Reader *r, uint8_t op, unsigned dst, bool scan)
{
    uint8_t field;
    bool ok;
    if (op >> 4 == OP_HASH) return stream_sha256(m, r, dst, scan) ? COMPLETE : INVALID;
    if (op >> 4 == OP_JOIN) return stream_join(m, r, dst, scan) ? COMPLETE : INVALID;
    if (op >> 4 == 4) {
        field = op & 15;
        if (field > RS_TX_FEE) return SUCCESS_MARKER;
        bool indexed = field >= RS_TX_INPUT_LEAFHASH && field <= RS_TX_OUTPUT_SCRIPT;
        return (scan ? rs_take(r, indexed ? 1 : 0, NULL) : txget(m, r, dst, field, indexed)) ? COMPLETE : INVALID;
    }
    switch ((unsigned)op) {
    case 0x5f:
        if (!rs_byte(r, &field)) return INVALID;
        ok = scan ? rs_take(r, field & 128 ? 0 : 2, NULL) : trim(m, r, field);
        break;
    case 0xcf:
        ok = scan ? rs_take(r, 2, NULL) : loadpath(m, r);
        break;
    case 0x32:
        if (dst >= RS_REGISTERS) return INVALID;
        ok = scan ? rs_take(r, 3, NULL) : tapbranch(m, r, dst);
        break;
    default:
        return INVALID;
    }
    return ok ? COMPLETE : INVALID;
}
/* END Lean: rs_extension */
