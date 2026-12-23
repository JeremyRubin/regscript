#ifndef REGISTER_SCRIPT_PACKED_H
#define REGISTER_SCRIPT_PACKED_H

#include "internal.h"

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
