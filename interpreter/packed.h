#ifndef REGISTER_SCRIPT_PACKED_H
#define REGISTER_SCRIPT_PACKED_H

#include "internal.h"

typedef struct {
    unsigned regions, routines;
    uint32_t contribution;
} RsDirectoryHeader;

/* BEGIN Lean: rs_directory_header */
static inline bool rs_directory_header(Reader *r, RsDirectoryHeader *out)
{
    uint8_t first, routines;
    if (!rs_byte(r, &first)) return false;
    out->contribution = UINT32_MAX;
    if ((first & 128) && (!rs_uleb32(r, &out->contribution) || out->contribution > RS_BLOCK_COMPUTE_LIMIT)) return false;
    unsigned counts = first & 127;
    if (counts < 63) {
        out->regions = counts & 7;
        out->routines = counts >> 3;
        return true;
    }
    if (!rs_byte(r, &routines)) return false;
    out->regions = counts - 63;
    out->routines = routines;
    return out->regions >= 8 || routines >= 8 || (out->regions == 7 && routines == 7);
}
/* END Lean: rs_directory_header */

/* Check every routine span before scanning for SUCCESS in any of them. */
/* BEGIN Lean: rs_directory_ranges */
static inline bool rs_directory_ranges(Reader *r, DequeRoutine *defs, unsigned count)
{
    for (unsigned i = 0; i < count; ++i) {
        uint32_t field;
        if (!rs_uleb32(r, &field) || (!i && field < 16)) return false;
        defs[i].body.len = field / 16;
        defs[i].arity = field % 16;
        defs[i].return_mask = 0;
        if (defs[i].arity == 15) {
            uint8_t ext;
            if (!rs_byte(r, &ext) || ext < 15) return false;
            defs[i].arity = ext % 16;
            int results = ext / 16;
            if (results < 15) defs[i].return_mask = (1 << results) - 1;
            else {
                uint8_t lo, hi;
                if (!rs_byte(r, &lo) || !rs_byte(r, &hi)) return false;
                int mask = lo + 256 * hi;
                if (mask >= 32768 || (mask != 32767 && !(mask & (mask + 1)))) return false;
                defs[i].return_mask = mask;
            }
        }
    }
    for (unsigned i = 0; i < count; ++i) {
        if (!defs[i].body.len) defs[i].body = defs[i - 1].body;
        else if (!rs_take(r, defs[i].body.len, &defs[i].body)) return false;
    }
    return true;
}
/* END Lean: rs_directory_ranges */

/* BEGIN Lean: rs_hash_fields */
static inline bool rs_hash_fields(Reader *r, uint8_t *width, uint8_t *count)
{
    uint8_t field;
    if (!rs_byte(r, &field)) return false;
    *width = (field & 31) + 1;
    *count = field >> 5;
    if (*count) return true;
    return rs_byte(r, count) && (*count == 0 || *count > 7);
}
/* END Lean: rs_hash_fields */

/* BEGIN Lean: rs_equality_field */
static inline bool rs_equality_field(Reader *r, uint8_t *tag, RsSpan *literal)
{
    if (!rs_byte(r, tag)) return false;
    if (*tag < 128) return true;
    uint8_t length = *tag - 128;
    if (*tag == 255 && (!rs_byte(r, &length) || length < 127)) return false;
    return rs_take(r, length, literal);
}
/* END Lean: rs_equality_field */

typedef struct {
    uint32_t start, length, width;
    uint8_t selector;
    bool program, indexed, bytes;
} RsSlice;

enum { RS_SLICE_SHORT = 0x30, RS_SLICE_SCALAR = 0, RS_SLICE_PROGRAM = 0x16, RS_SLICE_INDEXED = 0x17 };

/* BEGIN Lean: rs_slice_fields */
static inline bool rs_slice_fields(Reader *r, unsigned form, RsSlice *out)
{
    RsSpan raw;
    if (form == RS_SLICE_PROGRAM || form == RS_SLICE_INDEXED) {
        if (!rs_take(r, 4, &raw)) return false;
        uint32_t field = 0;
        for (unsigned i = 0; i < 4; ++i) field = (field << 8) | raw.data[i];
        *out = (RsSlice){.start = field >> 10, .length = field & 1023, .width = field & 1023,
                .program = true, .indexed = form == RS_SLICE_INDEXED, .bytes = true};
        return out->start > 255 || out->length > 255;
    }
    bool compact = form == RS_SLICE_SHORT;
    if (compact && r->pos < r->bytes.len && (rs_peek(r) & 15) == 15 && (rs_peek(r) & 0xb0) != 0x80) {
        if (!rs_take(r, 2, &raw)) return false;
        unsigned tag = raw.data[0], item = raw.data[1];
        unsigned n = (tag & 0x30) | (item & 15);
        bool bytes = tag >= 0xc0;
        if (tag >= 0x80) {
            n -= 15;
            *out = (RsSlice){.length = n, .width = bytes ? n : (n + 7) / 8, .selector = item >> 4,
                    .indexed = true, .bytes = bytes};
        } else {
            *out = (RsSlice){.start = tag < 64 ? n : 0, .length = tag < 64 ? 1 : n, .width = 8,
                    .selector = item >> 4};
        }
        return true;
    }
    if (!rs_take(r, compact ? 3 : 4, &raw)) return false;
    unsigned flags = raw.data[0], length = raw.data[2];
    unsigned inferred = flags & 128 ? length : length ? (length + 7) / 8 : 1;
    *out = (RsSlice){.start = raw.data[1], .length = length, .selector = flags & (compact ? 15 : 63),
            .program = compact && (flags == 0x8f || flags == 0xcf), .indexed = (flags & 64) != 0,
            .bytes = (flags & 128) != 0};
    if (compact) {
        unsigned code = (flags >> 4) & 3;
        out->width = code ? 1u << code : inferred;
        return !code || out->width != inferred;
    }
    out->width = raw.data[3];
    return out->selector >= 15 || (out->width != inferred && out->width != 2 && out->width != 4 &&
            out->width != 8);
}
/* END Lean: rs_slice_fields */

/* Both addends have unit weight. The maximum exact result is 2^128-1. */
typedef struct { uint64_t low, high; } RsProduct;

/* BEGIN Lean: rs_accumulate */
static inline RsProduct rs_accumulate(RsProduct product, uint64_t c, uint64_t d)
{
    product.low += c;
    product.high += product.low < c;
    product.low += d;
    product.high += product.low < d;
    return product;
}
/* END Lean: rs_accumulate */

/* BEGIN Lean: byte_distance */
static inline uint8_t byte_distance(uint8_t a, uint8_t b)
{
    return a < b ? b - a : a - b;
}
/* END Lean: byte_distance */

/* BEGIN Lean: byte_popcount */
static inline uint8_t byte_popcount(uint8_t x)
{
    x -= (x >> 1) & 0x55;
    x = (x & 0x33) + ((x >> 2) & 0x33);
    return (x + (x >> 4)) & 15;
}
/* END Lean: byte_popcount */

/* BEGIN Lean: reduce_l1 */
static inline uint32_t reduce_l1(const uint8_t *x, const uint8_t *y, size_t n, uint8_t pivot)
{
    /* Reuse one block for a broadcast so both inputs of the fixed loop are byte arrays. */
    uint8_t repeated[16];
    const size_t step = y ? sizeof(repeated) : 0;
    if (!y) {
        memset(repeated, pivot, sizeof(repeated));
        y = repeated;
    }
    uint32_t sum = 0;
    while (n >= sizeof(repeated)) {
        for (size_t i = 0; i < sizeof(repeated); ++i) {
            int d = x[i] - y[i];
            sum += (uint32_t)(d < 0 ? -d : d);
        }
        x += sizeof(repeated);
        y += step;
        n -= sizeof(repeated);
    }
    for (size_t i = 0; i < n; ++i) sum += byte_distance(x[i], y[i]);
    return sum;
}
/* END Lean: reduce_l1 */

/* BEGIN Lean: reduce_l0 */
static inline uint32_t reduce_l0(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint16_t count = 0;
    for (size_t i = 0; i < n; ++i) count += x[i] != y[i * step];
    return count;
}
/* END Lean: reduce_l0 */

/* BEGIN Lean: reduce_l2sq */
static inline uint32_t reduce_l2sq(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint32_t sum = 0;
    for (size_t i = 0; i < n; ++i) {
        uint32_t d = byte_distance(x[i], y[i * step]);
        sum += d * d;
    }
    return sum;
}
/* END Lean: reduce_l2sq */

/* BEGIN Lean: reduce_linf */
static inline uint32_t reduce_linf(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint8_t peak = 0;
    for (size_t i = 0; i < n; ++i) {
        uint8_t d = byte_distance(x[i], y[i * step]);
        if (d > peak) peak = d;
    }
    return peak;
}
/* END Lean: reduce_linf */

/* BEGIN Lean: reduce_dot */
static inline uint32_t reduce_dot(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint32_t sum = 0;
    for (size_t i = 0; i < n; ++i) sum += (uint32_t)x[i] * y[i * step];
    return sum;
}
/* END Lean: reduce_dot */

/* BEGIN Lean: reduce_hamming */
static inline uint32_t reduce_hamming(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint16_t bits = 0;
    for (size_t i = 0; i < n; ++i) bits += byte_popcount(x[i] ^ y[i * step]);
    return bits;
}
/* END Lean: reduce_hamming */

/* BEGIN Lean: rs_reduce */
static inline uint32_t rs_reduce(unsigned mode, RsSpan lhs, const uint8_t *rhs, uint8_t pivot)
{
    /* The reader checks equal vector lengths and caps both operands at 520 bytes. */
    /* A broadcast uses a zero stride. Choose the stride before entering the loop. */
    const uint8_t *x = lhs.data;
    size_t n = lhs.len;
    switch (mode) {
    case 0:
        return reduce_l1(x, rhs, n, pivot);
    case 1:
        return rhs ? reduce_l0(x, rhs, n, 1) : reduce_l0(x, &pivot, n, 0);
    case 2:
        return rhs ? reduce_l2sq(x, rhs, n, 1) : reduce_l2sq(x, &pivot, n, 0);
    case 3:
        return rhs ? reduce_linf(x, rhs, n, 1) : reduce_linf(x, &pivot, n, 0);
    case 4:
        return rhs ? reduce_dot(x, rhs, n, 1) : reduce_dot(x, &pivot, n, 0);
    case 5:
        return rhs ? reduce_hamming(x, rhs, n, 1) : reduce_hamming(x, &pivot, n, 0);
    default:
        return 0;
    }
}
/* END Lean: rs_reduce */

#endif
