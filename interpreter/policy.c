/* Register Script policy instructions. */
#include "internal.h"
#include "policy.h"
#include "packed.h"

#define SIGN_BIT (UINT64_C(1) << 63)

/* Return the two's-complement word for a little-endian signed magnitude.
 * Nine-byte encodings may contain a sign byte but no ninth magnitude byte. */
/* BEGIN Lean: script_number */
static bool script_number(RsSpan v, uint64_t *out)
{
    if (v.len > 9 || (v.len == 9 && (v.data[8] & 0x7f))) return false;
    bool negative = v.len && (v.data[v.len - 1] & 0x80);
    uint64_t magnitude = 0;
    for (size_t i = 0; i < v.len && i < 8; ++i) {
        unsigned mask = i + 1 == v.len ? 0x7f : 0xff;
        magnitude |= (uint64_t)(v.data[i] & mask) << (8 * i);
    }
    if (magnitude > SIGN_BIT || (magnitude == SIGN_BIT && !negative)) return false;
    *out = negative ? 0 - magnitude : magnitude;
    return true;
}
/* END Lean: script_number */

/* BEGIN Lean: encode_script_number */
static size_t encode_script_number(uint8_t encoded[9], uint64_t bits)
{
    size_t n = 0;
    bool negative = (bits & SIGN_BIT) != 0;
    uint64_t magnitude = negative ? 0 - bits : bits;
    for (; magnitude; magnitude >>= 8) encoded[n++] = (uint8_t)magnitude;
    if (n && (encoded[n - 1] & 0x80)) encoded[n++] = negative ? 0x80 : 0;
    else if (negative) encoded[n - 1] |= 0x80;
    return n;
}
/* END Lean: encode_script_number */

/* BEGIN Lean: put_bool */
static bool put_bool(Machine *m, unsigned dst, bool value)
{
    uint8_t word[8] = {value, 0, 0, 0, 0, 0, 0, 0};
    return rs_write_value(m, dst, (RsSpan){word, sizeof(word)});
}
/* END Lean: put_bool */

/* BEGIN Lean: read_unsigned */
static uint64_t read_unsigned(RsSpan data, bool little)
{
    uint64_t value = 0;
    for (size_t i = 0; i < data.len; ++i) value = (value << 8) | data.data[little ? data.len - 1 - i : i];
    return value;
}
/* END Lean: read_unsigned */

/* BEGIN Lean: encode_unsigned */
static void encode_unsigned(uint8_t *out, uint64_t value, size_t width, bool little)
{
    for (size_t i = 0; i < width; ++i) {
        out[little ? i : width - 1 - i] = (uint8_t)value;
        value >>= 8;
    }
}
/* END Lean: encode_unsigned */

/* BEGIN Lean: write_word */
static bool write_word(Machine *m, unsigned dst, uint64_t value)
{
    uint8_t out[8];
    encode_unsigned(out, value, sizeof(out), true);
    return rs_write_value(m, dst, (RsSpan){out, sizeof(out)});
}
/* END Lean: write_word */

/* BEGIN Lean: word_boundary */
static bool word_boundary(Machine *m, Reader *r, unsigned kind, unsigned dst)
{
    RsSpan input;
    uint64_t value;
    uint8_t out[9], format;
    size_t size;
    if (kind == P_LOAD32) return debit(m, 1) && rs_take(&m->stream, 4, &input) &&
            write_word(m, dst, read_unsigned(input, true));
    if (kind == P_LOADCOMPACT) return rs_compact(&m->stream, &value) && debit(m, 1 + (value > UINT32_MAX)) &&
            write_word(m, dst, value);
    if (!rs_operand(m, r, &input)) return false;
    if (kind == P_PACKCOMPACT) {
        if (input.len != 8) return false;
        value = read_unsigned(input, true);
        if (value < 253) {
            size = 1;
            out[0] = (uint8_t)value;
        } else {
            size = value <= UINT16_MAX ? 3 : value <= UINT32_MAX ? 5 : 9;
            out[0] = size == 3 ? 253 : size == 5 ? 254 : 255;
            encode_unsigned(out + 1, value, size - 1, true);
        }
        return debit(m, units(size, 8)) && rs_write_value(m, dst, (RsSpan){out, size});
    }
    if (!rs_byte(r, &format) || format > 2) return false;
    if (kind == P_UNPACK) {
        if (format == 0) {
            if (!script_number(input, &value)) return false;
            size = encode_script_number(out, value);
            if (size != input.len || (size && memcmp(out, input.data, size))) return false;
        } else {
            if (input.len > 8) return false;
            value = read_unsigned(input, format == 1);
        }
        return debit(m, 1 + (input.len > 8)) && write_word(m, dst, value);
    }
    if (input.len != 8) return false;
    value = read_unsigned(input, true);
    if (format == 0) {
        size = encode_script_number(out, value);
    } else {
        size = 0;
        for (uint64_t remaining = value; remaining; remaining >>= 8) ++size;
        encode_unsigned(out, value, size, format == 1);
    }
    return debit(m, 1 + (size > 8)) && rs_write_value(m, dst, (RsSpan){out, size});
}
/* END Lean: word_boundary */

/* High half of an unsigned full product. Each intermediate fits 64 bits. */
/* BEGIN Lean: product_high */
static uint64_t product_high(uint64_t a, uint64_t b)
{
    uint64_t al = (uint32_t)a, ah = a >> 32;
    uint64_t bl = (uint32_t)b, bh = b >> 32;
    uint64_t mid = ah * bl + ((al * bl) >> 32);
    return ah * bh + (mid >> 32) + ((al * bh + (uint32_t)mid) >> 32);
}
/* END Lean: product_high */

/* BEGIN Lean: numeric_operand */
static inline bool numeric_operand(Machine *m, Reader *r, uint64_t *out)
{
    uint8_t selector;
    RsSpan bytes;
    if (!rs_byte(r, &selector) || !rs_source(m, selector, &bytes)) return false;
    if (selector < RS_REGISTERS || (selector >= 0x40 && selector <= 0x7f)) {
        if (bytes.len != 8) return false;
        uint64_t word = 0;
        for (unsigned i = 0; i < 8; ++i) word |= (uint64_t)bytes.data[i] << (8 * i);
        *out = word;
    } else if (selector >= 0x20 && selector < 0x30) *out = 0;
    else {
        if (bytes.len != 1) return false;
        *out = bytes.data[0];
    }
    return true;
}
/* END Lean: numeric_operand */

bool rs_extension_word(Machine *m, Reader *r, uint64_t *out)
{
    return numeric_operand(m, r, out);
}

/* BEGIN Lean: rs_packed_product */
bool rs_packed_product(Machine *m, Reader *r, unsigned op, unsigned dst)
{
    uint8_t high = op & 15;
    uint64_t a, b, c, d;
    bool accumulate = op == 12;
    if (accumulate && (!rs_byte(r, &high) || high > 15)) return false;
    if (!debit(m, accumulate ? 2 : 1) || !numeric_operand(m, r, &a) || !numeric_operand(m,
            r, &b)) return false;
    RsProduct product = {a * b, product_high(a, b)};
    if (accumulate) {
        if (!numeric_operand(m, r, &c) || !numeric_operand(m, r, &d)) return false;
        product = rs_accumulate(product, c, d);
    }
    return write_word(m, high, product.high) && write_word(m, dst, product.low);
}
/* END Lean: rs_packed_product */

/* BEGIN Lean: arithmetic */
static bool arithmetic(Machine *m, Reader *r, unsigned kind, unsigned dst)
{
    uint64_t x, y;
    if (!numeric_operand(m, r, &x) || !numeric_operand(m, r, &y)) return false;
    switch (kind) {
    case P_ADD:
        return write_word(m, dst, x + y);
    case P_SUB:
        return write_word(m, dst, x - y);
    case P_NUMEQUAL:
        return put_bool(m, dst, x == y);
    case P_LT:
        return put_bool(m, dst, x < y);
    default:
        return false;
    }
}
/* END Lean: arithmetic */

/* BEGIN Lean: truth */
static bool truth(RsSpan a)
{
    if (a.len && a.data[0]) return true;
    uint8_t bits = 0;
    for (size_t i = 0; i < a.len; ++i) bits |= a.data[i];
    return bits != 0;
}
/* END Lean: truth */

/* BEGIN Lean: byteop */
static bool byteop(Machine *m, Reader *r, unsigned kind, unsigned dst)
{
    RsSpan a, b = {0};
    uint8_t result[520];
    if (!rs_operand(m, r, &a)) return false;
    if (kind <= P_OR && !rs_operand(m, r, &b)) return false;
    size_t len = a.len > b.len ? a.len : b.len;
    if (kind == P_BYTEREV) {
        for (size_t i = 0; i < len; ++i) result[i] = a.data[len - 1 - i];
    } else if (kind == P_INVERT) {
        for (size_t i = 0; i < len; ++i) result[i] = (uint8_t)~a.data[i];
    } else {
        size_t common = a.len < b.len ? a.len : b.len;
        switch (kind) {
        case P_XOR:
            for (size_t i = 0; i < common; ++i) result[i] = a.data[i] ^ b.data[i];
            break;
        case P_AND:
            for (size_t i = 0; i < common; ++i) result[i] = a.data[i] & b.data[i];
            break;
        case P_OR:
            for (size_t i = 0; i < common; ++i) result[i] = a.data[i] | b.data[i];
            break;
        default:
            return false;
        }
        if (common < len) {
            RsSpan longer = a.len > b.len ? a : b;
            if (kind == P_AND) memset(result + common, 0, len - common);
            else memcpy(result + common, longer.data + common, len - common);
        }
    }
    return rs_write_value(m, dst, (RsSpan){result, len});
}
/* END Lean: byteop */

/* BEGIN Lean: load_curve */
static bool load_curve(Machine *m, Reader *r)
{
    size_t start = r->pos;
    uint8_t width;
    if (!rs_byte(r, &width)) return false;
    if (width == 0) {
        uint64_t id;
        if (!rs_compact(r, &id) || id > 1) return false;
        m->curve = (RsCurve){.id = (int)id, .width = id == 0 ? 32u : 66u};
        return true;
    }
    RsSpan fields;
    if (width > 66 || !rs_take(r, 6u * width, &fields) || fields.data[0] == 0) return false;
    RsSpan descriptor = {rs_reader_at(r, start), 1 + fields.len};
    size_t limbs = units(width, 8);
    if (!debit(m, units(descriptor.len, 8) + 4 * limbs * limbs)) return false;
    if (!m->v->domain || !m->v->domain(m->v->user, descriptor)) return false;
    m->curve = (RsCurve){.id = -1, .width = width, .descriptor = descriptor};
    return true;
}
/* END Lean: load_curve */

/* BEGIN Lean: schnorr */
static bool schnorr(Machine *m, Reader *r, unsigned dst)
{
    RsSpan pk, sig, msg, expected;
    bool valid;
    if (!rs_operand(m, r, &pk) || !rs_operand(m, r, &sig) || !rs_operand(m, r, &msg)) return false;
    size_t w = m->curve.width;
    if (pk.len != w || sig.len != 2 * w || msg.len != 32) return false;
    size_t limbs = units(w, 8);
    size_t price = (10 * w + 4) * limbs * limbs;
    size_t fixed_limbs = units(w, 4);
    size_t measured = 199 + w * (50 + 4 * fixed_limbs * fixed_limbs);
    if (price < measured) price = measured;
    if (m->curve.id == 0) price = 199;
    if (m->curve.id == 1) price = 2999;
    return debit(m, price) && m->v->schnorr && m->v->schnorr(m->v->user, &m->curve, pk, sig,
            msg, &valid) && (dst < 14 ? rs_source(m, (uint8_t)dst, &expected) &&
            expected.len == 8 && read_unsigned(expected, true) == (uint64_t)valid : dst == 14u + (unsigned)valid);
}
/* END Lean: schnorr */

/* BEGIN Lean: timelock */
static bool timelock(const RsVerifier *v, unsigned mode, RsSpan param)
{
    uint64_t amount;
    if (param.len > 5) return false;
    if (param.len && (param.data[param.len - 1] & 0x7f) == 0 && (param.len == 1 ||
            !(param.data[param.len - 2] & 0x80))) return false;
    if (!script_number(param, &amount) || (amount & SIGN_BIT)) return false;
    uint32_t s = v->sequence;
    const uint32_t threshold = 500000000;
    switch (mode) {
    case P_ABS_HEIGHT:
        return s != UINT32_MAX && amount <= v->lock_time && v->lock_time < threshold;
    case P_ABS_TIME:
        return s != UINT32_MAX && threshold <= amount && amount <= v->lock_time;
    case P_REL_BLOCKS:
    case P_REL_TIME512:
        return v->version >= 2 && !(s & (UINT32_C(1) << 31)) && ((s >> 22) & 1) == (unsigned)(mode == P_REL_TIME512) &&
                amount <= (s & 0xffff);
    default:
        return false;
    }
}
/* END Lean: timelock */

/* BEGIN Lean: rs_policy_op */
bool rs_policy_op(Machine *m, Reader *r, unsigned kind, unsigned dst)
{
    RsSpan a, b;
    uint64_t n;
    bool value;
    switch (kind) {
    case P_CONST:
    case P_ARG:
        {
            Reader *input = kind == P_CONST ? r : &m->stream;
            return rs_compact(input, &n) && n <= 520 && debit(m, units((size_t)n, 8)) &&
                    rs_take(input, (size_t)n, &a) && rs_write_value(m, dst, a);
        }
    case P_LOAD32:
    case P_LOADCOMPACT:
    case P_PACKCOMPACT:
    case P_PACK:
    case P_UNPACK:
        return word_boundary(m, r, kind, dst);
    case P_ADD:
    case P_SUB:
    case P_NUMEQUAL:
    case P_LT:
        return arithmetic(m, r, kind, dst);
    case P_XOR:
    case P_AND:
    case P_OR:
    case P_INVERT:
    case P_BYTEREV:
        return byteop(m, r, kind, dst);
    case P_EQUAL:
        if (!rs_operand(m, r, &a) || !rs_operand(m, r, &b)) return false;
        if (!debit(m, units(a.len > b.len ? a.len : b.len, 8))) return false;
        return put_bool(m, dst, a.len == b.len && (!a.len || !memcmp(a.data, b.data, a.len)));
    case P_BOOLAND:
    case P_BOOLOR:
        if (!rs_operand(m, r, &a) || !rs_operand(m, r, &b)) return false;
        value = kind == P_BOOLAND ? truth(a) && truth(b) : truth(a) || truth(b);
        return put_bool(m, dst, value);
    case P_NOT:
    case P_VERIFY:
        if (!rs_operand(m, r, &a)) return false;
        value = truth(a);
        if (kind == P_VERIFY) return value;
        return put_bool(m, dst, !value);
    case P_SIZE:
        if (r->pos < r->bytes.len && rs_peek(r) == 0xf) {
            ++r->pos;
            return write_word(m, dst, m->program_length);
        }
        return rs_operand(m, r, &a) && write_word(m, dst, a.len);
    case P_MOVE:
        return rs_operand(m, r, &a) && rs_write_value(m, dst, a);
    case P_ABS_HEIGHT:
    case P_ABS_TIME:
    case P_REL_BLOCKS:
    case P_REL_TIME512:
        return rs_operand(m, r, &a) && timelock(m->v, kind, a);
    case P_LOADCURVE:
        return load_curve(m, r);
    case P_BIP340SCHNORRVERIFY:
        return schnorr(m, r, dst);
    default:
        return false;
    }
}
/* END Lean: rs_policy_op */

/* Each entry packs the ALU mode and two four-bit selector groups. */
static const uint16_t alu_groups[1024] = {
#include "generated/alu.inc"
};
static const uint8_t alu_kinds[10] = {P_ADD, P_SUB, P_NUMEQUAL, P_LT, P_AND, P_OR, P_XOR, P_EQUAL,
        P_BOOLAND, P_BOOLOR};

/* Full unused groups are structural markers. Unassigned boolean literals
 * inside a group only fail if the instruction executes. */
/* BEGIN Lean: rs_packed_alu */
Outcome rs_packed_alu(Machine *m, Reader *r, unsigned dst, bool scan)
{
    uint8_t x, y;
    if (!rs_byte(r, &x) || !rs_byte(r, &y)) return INVALID;
    unsigned slot = 32 * (x >> 3) + (y >> 3);
    if (slot >= 996) return SUCCESS_MARKER;
    if (scan) return COMPLETE;
    unsigned entry = alu_groups[slot], mode = entry >> 8;
    uint8_t a = ((entry >> 4) & 15) * 8 + (x & 7), b = (entry & 15) * 8 + (y & 7);
    if (mode >= 8 && ((a >= 0x12 && a <= 0x17) || (b >= 0x12 && b <= 0x17))) return INVALID;
    uint8_t selectors[2] = {a == 15 ? 0x30 : a, b == 15 ? 0x30 : b};
    Reader operands = {{selectors, 2}, 0};
    return rs_policy_op(m, &operands, alu_kinds[mode], dst) ? COMPLETE : INVALID;
}
/* END Lean: rs_packed_alu */
