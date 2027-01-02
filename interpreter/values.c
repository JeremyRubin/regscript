#include "internal.h"
#include "packed.h"

/* Extract 1..8 bits, most significant first. The caller checked the range. */
/* BEGIN Lean: field */
static uint8_t field(RsSpan data, size_t bit, unsigned width)
{
    unsigned avail = 8 - bit % 8;
    unsigned value = data.data[bit / 8];
    if (width <= avail) value >>= avail - width;
    else {
        unsigned extra = width - avail;
        value = (value << extra) | (data.data[bit / 8 + 1] >> (8 - extra));
    }
    return (uint8_t)(value & ((1u << width) - 1));
}
/* END Lean: field */

/* BEGIN Lean: rs_packed_slice */
bool rs_packed_slice(Machine *m, Reader *r, unsigned form, unsigned dst)
{
    RsSlice spec;
    size_t start = r->pos;
    if (!rs_slice_fields(r, form, &spec) || !spec.width || spec.width > RS_VALUE_BYTES) return false;
    if (form == RS_SLICE_SHORT) {
        unsigned tag = r->bytes.data[start];
        if ((tag & 15) == 15) {
            if (tag >= 64 && tag < 128 && (spec.length < 2 || spec.length > 56)) return false;
        } else {
            unsigned mode = tag & 0xf0;
            if (mode == 0x30 && ((spec.start < 64 && spec.length == 1) || (!spec.start &&
                    spec.length >= 2 && spec.length <= 56))) return false;
            if ((mode == 64 || mode == 192) && !spec.start && spec.length && spec.length <= 48) return false;
        }
    }
    if (spec.indexed) {
        if (!m->in_loop) return false;
        spec.start += m->ordinal * spec.length;
    }
    if (!debit(m, units(spec.width, 8))) return false;
    if (spec.program) {
        if (spec.start + spec.length > m->program_length) return false;
        return rs_write_value(m, dst, rs_program_range(m, spec.start, spec.length));
    }
    RsSpan value;
    if (!rs_source(m, spec.selector, &value)) return false;
    unsigned scale = spec.bytes ? 8 : 1;
    unsigned offset = spec.start * scale, bits = spec.length * scale;
    if (offset + bits > 8 * value.len || bits > 8 * spec.width) return false;
    uint8_t result[255];
    size_t pad = spec.width - units(bits, 8);
    memset(result, 0, pad);
    if (spec.bytes) {
        if (spec.length) memcpy(result + pad, value.data + spec.start, spec.length);
    } else {
        for (size_t i = pad; i < spec.width; ++i) {
            unsigned n = bits % 8 ? bits % 8 : 8;
            result[i] = field(value, offset, n);
            offset += n;
            bits -= n;
        }
    }
    return rs_write_value(m, dst, (RsSpan){result, spec.width});
}
/* END Lean: rs_packed_slice */

/* BEGIN Lean: digits */
static bool digits(Machine *m, Reader *r, unsigned dst)
{
    RsSpan value;
    uint8_t offset, width, count, result[64];
    uint8_t hi, lo;
    if (!rs_byte(r, &hi) || !rs_byte(r, &lo)) return false;
    if (hi >= 0x62 && hi <= 0x7f) {
        hi -= 0x62;
        offset = 0;
    } else if (!rs_byte(r, &offset) || (hi < 30 && !offset)) return false;
    if (!rs_source(m, hi >> 1, &value)) return false;
    count = (((hi & 1) << 5) | (lo >> 3)) + 1;
    width = (lo & 7) + 1;
    if (offset + (size_t)width * count > 8 * value.len || !debit(m, count)) return false;
    for (unsigned i = 0; i < count; ++i) result[i] = field(value, offset + i * width, width);
    return rs_write_value(m, dst, (RsSpan){result, count});
}
/* END Lean: digits */

/* BEGIN Lean: write_uint */
static bool write_uint(Machine *m, unsigned dst, uint64_t value, unsigned width, bool little)
{
    uint8_t out[8];
    if (!width || width > sizeof(out)) return false;
    for (unsigned i = width; i > 0; --i) {
        out[little ? width - i : i - 1] = (uint8_t)value;
        value >>= 8;
    }
    return value == 0 && rs_write_value(m, dst, (RsSpan){out, width});
}
/* END Lean: write_uint */

/* BEGIN Lean: read_uint */
static uint64_t read_uint(RsSpan bytes)
{
    uint64_t value = 0;
    for (size_t i = 0; i < bytes.len; ++i) value = (value << 8) | bytes.data[i];
    return value;
}
/* END Lean: read_uint */

/* BEGIN Lean: join_bits */
static bool join_bits(Machine *m, Reader *r, unsigned dst)
{
    RsSpan high, low;
    uint8_t x, y, shift;
    if (!rs_byte(r, &x) || !rs_byte(r, &y) || !rs_byte(r, &shift)) return false;
    unsigned width = 1 + (x >> 7) + (y >> 7 << 1) + (shift >> 7 << 2);
    shift &= 127;
    if (shift > 64 || !rs_source(m, x & 127, &high) || !rs_source(m, y & 127, &low) ||
            high.len > 8 || low.len > 8) return false;
    uint64_t a = read_uint(high), b = read_uint(low);
    if (shift == 64) return a == 0 && write_uint(m, dst, b, width, false);
    if (b >> shift || a > (UINT64_MAX >> shift)) return false;
    return write_uint(m, dst, (a << shift) | b, width, false);
}
/* END Lean: join_bits */

/* BEGIN Lean: join */
static bool join(Machine *m, Reader *r, unsigned dst)
{
    RsSpan parts[64];
    uint8_t out[520];
    size_t count, total = 0;
    if (!rs_segments(m, r, parts, &count)) return false;
    for (size_t i = 0; i < count; ++i) total += parts[i].len;
    if (total > sizeof(out) || !debit(m, units(total, 8))) return false;
    size_t offset = 0;
    for (size_t i = 0; i < count; ++i) {
        if (parts[i].len) memcpy(out + offset, parts[i].data, parts[i].len);
        offset += parts[i].len;
    }
    return rs_write_value(m, dst, (RsSpan){out, total});
}
/* END Lean: join */

/* BEGIN Lean: reduce_bytes */
static bool reduce_bytes(Machine *m, Reader *r, unsigned dst)
{
    RsSpan left, right = {0};
    uint8_t lhs, source, flags;
    if (!rs_byte(r, &lhs) || !rs_byte(r, &source)) return false;
    if (lhs & 128) {
        flags = source & 7;
        source >>= 3;
    } else if (!rs_byte(r, &flags) || (flags < 8 && source < 32)) return false;
    if (!rs_source(m, lhs & 127, &left)) return false;
    if ((flags & 128) && (!rs_source(m, source, &right) || right.len != left.len)) return false;
    unsigned mode = (flags >> 3) & 15;
    return mode < 6 && write_uint(m, dst, rs_reduce(mode, left, right.data, source), (flags & 7) + 1,
            true);
}
/* END Lean: reduce_bytes */

/* BEGIN Lean: verify_equal */
static bool verify_equal(Machine *m, Reader *r, unsigned dst)
{
    uint8_t selector;
    RsSpan left, right;
    if (!rs_source(m, (uint8_t)dst, &left)) return false;
    if (!rs_equality_field(r, &selector, &right)) return false;
    if (selector < 128 && !rs_source(m, selector, &right)) return false;
    return debit(m, units(left.len > right.len ? left.len : right.len, 8)) && left.len == right.len &&
            (!left.len || !memcmp(left.data, right.data, left.len));
}
/* END Lean: verify_equal */

/* Position is relative to the complete program, even for a routine reader. */
/* BEGIN Lean: sighash */
static bool sighash(Machine *m, Reader *r, unsigned dst)
{
    uint8_t operand;
    if (!rs_byte(r, &operand) || !debit(m, 25)) return false;
    uint8_t flag = (operand & 3) | (operand & 4) << 5;
    bool positioned = operand < 16 ? (operand & 8) != 0 : operand >= 32;
    if (operand >= 16) {
        RsSpan value;
        if (!rs_source(m, operand & 15, &value) || value.len != 1) return false;
        flag = value.data[0];
    }
    unsigned index;
    if (flag <= 3) index = flag;
    else if (flag >= 0x81 && flag <= 0x83) index = flag - 0x81u + 4;
    else return false;
    uint32_t position = UINT32_MAX;
    if (positioned) position = rs_program_position(m, r, r->pos - 2);
    if (m->cached_position != position) {
        m->cached_position = position;
        m->cached_flags = 0;
    }
    if (!(m->cached_flags & (1u << index))) {
        if (!m->v->sighash || !m->v->sighash(m->v->user, flag, position, m->digests[index])) return false;
        m->cached_flags |= (uint8_t)(1u << index);
    }
    return rs_write_value(m, dst, (RsSpan){m->digests[index], 32});
}
/* END Lean: sighash */

/* BEGIN Lean: rs_base_op */
bool rs_base_op(Machine *m, Reader *r, unsigned op, unsigned dst)
{
    RsSpan data;
    uint8_t n;
    switch (op) {
    case OP_READ:
        return rs_byte(r, &n) && n && rs_take(&m->stream, n, &data) && rs_write_value(m, dst, data);
    case OP_HASH:
    case OP_PATH:
    case OP_CHAIN:
        return rs_hash_op(m, r, op, dst);
    case OP_SLICE:
        return rs_packed_slice(m, r, RS_SLICE_SHORT, dst);
    case OP_JOIN_BITS:
        return join_bits(m, r, dst);
    case OP_JOIN:
        return join(m, r, dst);
    case OP_DIGITS:
        return digits(m, r, dst);
    case OP_REDUCE:
        return reduce_bytes(m, r, dst);
    case OP_VERIFY_EQUAL:
        return verify_equal(m, r, dst);
    case OP_SIGHASH:
        return sighash(m, r, dst);
    default:
        return false;
    }
}
/* END Lean: rs_base_op */
