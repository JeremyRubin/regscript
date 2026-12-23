#ifndef REGISTER_SCRIPT_PACKED_H
#define REGISTER_SCRIPT_PACKED_H

#include "internal.h"

typedef struct {
    unsigned regions, routines;
    uint32_t contribution;
} RsDirectoryHeader;

static inline bool rs_directory_header(Reader *r, RsDirectoryHeader *out)
{
    uint8_t first, routines;
    if (!rs_byte(r, &first)) return false;
    out->contribution = UINT32_MAX;
    if ((first & 128) && (!rs_uleb32(r, &out->contribution) ||
            out->contribution > RS_BLOCK_COMPUTE_LIMIT)) return false;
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

/* Check every routine span before scanning for SUCCESS in any of them. */
static inline bool rs_directory_ranges(Reader *r, DequeRoutine *defs, unsigned count)
{
    for (unsigned i = 0; i < count; ++i) {
        uint32_t size;
        if (!rs_uleb32(r, &size) || (!i && !size)) return false;
        defs[i].body.len = size;
    }
    for (unsigned i = 0; i < count; ++i) {
        if (!defs[i].body.len) defs[i].body = defs[i - 1].body;
        else if (!rs_take(r, defs[i].body.len, &defs[i].body)) return false;
    }
    return true;
}

/* Both addends have unit weight. The maximum exact result is 2^128-1. */
typedef struct { uint64_t low, high; } RsProduct;

static inline RsProduct rs_accumulate(RsProduct product, uint64_t c, uint64_t d)
{
    product.low += c;
    product.high += product.low < c;
    product.low += d;
    product.high += product.low < d;
    return product;
}

static inline unsigned byte_distance(unsigned a, unsigned b)
{
    return a < b ? b - a : a - b;
}

static inline unsigned byte_popcount(unsigned x)
{
    x -= (x >> 1) & 0x55;
    x = (x & 0x33) + ((x >> 2) & 0x33);
    return (x + (x >> 4)) & 15;
}

/* A vector rhs was length-checked by the operand reader. An immediate
 * uses a null vector pointer, including when the input length is zero.
 * Each sum is bounded by 520 * 255^2. Keep mode dispatch outside the loop. */
static inline uint32_t rs_reduce(unsigned mode, RsSpan lhs, const uint8_t *rhs, uint8_t pivot)
{
    uint32_t result = 0;
    const uint8_t *x = lhs.data;
    switch (mode) {
    case 0:
        for (size_t i = 0; i < lhs.len; ++i)
            result += byte_distance(x[i], rhs ? rhs[i] : pivot);
        break;
    case 1:
        for (size_t i = 0; i < lhs.len; ++i)
            result += x[i] != (rhs ? rhs[i] : pivot);
        break;
    case 2:
        for (size_t i = 0; i < lhs.len; ++i) {
            unsigned d = byte_distance(x[i], rhs ? rhs[i] : pivot);
            result += d * d;
        }
        break;
    case 3:
        for (size_t i = 0; i < lhs.len; ++i) {
            unsigned d = byte_distance(x[i], rhs ? rhs[i] : pivot);
            if (d > result) result = d;
        }
        break;
    case 4:
        for (size_t i = 0; i < lhs.len; ++i)
            result += (unsigned)x[i] * (rhs ? rhs[i] : pivot);
        break;
    case 5:
        for (size_t i = 0; i < lhs.len; ++i)
            result += byte_popcount(x[i] ^ (rhs ? rhs[i] : pivot));
        break;
    }
    return result;
}

#endif
