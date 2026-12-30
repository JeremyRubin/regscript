#ifndef REGISTER_SCRIPT_PACKED_H
#define REGISTER_SCRIPT_PACKED_H

#include "internal.h"
#if defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#elif defined(__SSE2__)
#include <emmintrin.h>
#endif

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
static inline unsigned byte_distance(unsigned a, unsigned b)
{
    return a < b ? b - a : a - b;
}
/* END Lean: byte_distance */

/* BEGIN Lean: byte_popcount */
static inline unsigned byte_popcount(unsigned x)
{
    x -= (x >> 1) & 0x55;
    x = (x & 0x33) + ((x >> 2) & 0x33);
    return (x + (x >> 4)) & 15;
}
/* END Lean: byte_popcount */

/* A vector rhs was length-checked by the operand reader. An immediate
 * uses a null vector pointer, including when the input length is zero.
 * Each sum is bounded by 520 * 255^2. Keep mode dispatch outside the loop. */
/* BEGIN Lean: rs_reduce */
static inline uint32_t rs_reduce(unsigned mode, RsSpan lhs, const uint8_t *rhs, uint8_t pivot)
{
    uint32_t result = 0;
    const uint8_t *x = lhs.data;
#if defined(__aarch64__) && defined(__ARM_NEON)
    /* Widen each group before accumulation. Two 255^2 products
     * would already overflow a 16-bit lane. */
    if (lhs.len >= 16) {
        uint32x4_t sums = vdupq_n_u32(0);
        uint8x16_t maxima = vdupq_n_u8(0);
        do {
            uint8x16_t a = vld1q_u8(x);
            uint8x16_t b = rhs ? vld1q_u8(rhs) : vdupq_n_u8(pivot);
            uint8x16_t d = vabdq_u8(a, b);
            if (mode == 3) {
                maxima = vmaxq_u8(maxima, d);
            } else if (mode == 2 || mode == 4) {
                if (mode == 2) a = b = d;
                sums = vpadalq_u16(sums, vmull_u8(vget_low_u8(a), vget_low_u8(b)));
                sums = vpadalq_u16(sums, vmull_high_u8(a, b));
            } else {
                if (mode == 1) d = vshrq_n_u8(vmvnq_u8(vceqq_u8(a, b)), 7);
                if (mode == 5) d = vcntq_u8(veorq_u8(a, b));
                sums = vpadalq_u16(sums, vpaddlq_u8(d));
            }
            x += 16;
            if (rhs) rhs += 16;
            lhs.len -= 16;
        } while (lhs.len >= 16);
        result = mode == 3 ? vmaxvq_u8(maxima) : vaddvq_u32(sums);
    }
#elif defined(__SSE2__)
    if (lhs.len >= 16) {
        const __m128i zero = _mm_setzero_si128();
        __m128i acc = zero;
        do {
            __m128i a, b;
            memcpy(&a, x, 16);
            if (rhs) memcpy(&b, rhs, 16);
            else b = _mm_set1_epi8((char)pivot);
            if (mode == 2 || mode == 3) {
                a = b = _mm_sub_epi8(_mm_max_epu8(a, b), _mm_min_epu8(a, b));
            }
            if (mode == 3) {
                acc = _mm_max_epu8(acc, a);
            } else if (mode == 2 || mode == 4) {
                /* Zero-extension keeps both signed factors in [0,255].
                 * PMADDWD sums each pair of products into a 32-bit lane. */
                __m128i lo = _mm_madd_epi16(_mm_unpacklo_epi8(a, zero), _mm_unpacklo_epi8(b, zero));
                __m128i hi = _mm_madd_epi16(_mm_unpackhi_epi8(a, zero), _mm_unpackhi_epi8(b, zero));
                acc = _mm_add_epi32(acc, _mm_add_epi32(lo, hi));
            } else {
                if (mode == 1) {
                    a = _mm_andnot_si128(_mm_cmpeq_epi8(a, b), _mm_set1_epi8(1));
                    b = zero;
                } else if (mode == 5) {
                    /* As in byte_popcount, masks exclude bits shifted
                     * across each byte boundary within the 16-bit lanes. */
                    __m128i v = _mm_xor_si128(a, b);
                    v = _mm_sub_epi8(v, _mm_and_si128(_mm_srli_epi16(v, 1), _mm_set1_epi8(0x55)));
                    v = _mm_add_epi8(_mm_and_si128(v, _mm_set1_epi8(0x33)),
                                     _mm_and_si128(_mm_srli_epi16(v, 2), _mm_set1_epi8(0x33)));
                    a = _mm_and_si128(_mm_add_epi8(v, _mm_srli_epi16(v, 4)), _mm_set1_epi8(15));
                    b = zero;
                }
                acc = _mm_add_epi32(acc, _mm_sad_epu8(a, b));
            }
            x += 16;
            if (rhs) rhs += 16;
            lhs.len -= 16;
        } while (lhs.len >= 16);
        if (mode == 3) {
            acc = _mm_max_epu8(acc, _mm_srli_si128(acc, 8));
            acc = _mm_max_epu8(acc, _mm_srli_si128(acc, 4));
            acc = _mm_max_epu8(acc, _mm_srli_si128(acc, 2));
            acc = _mm_max_epu8(acc, _mm_srli_si128(acc, 1));
            result = _mm_cvtsi128_si32(acc) & 255;
        } else {
            acc = _mm_add_epi32(acc, _mm_srli_si128(acc, 8));
            acc = _mm_add_epi32(acc, _mm_srli_si128(acc, 4));
            result = (uint32_t)_mm_cvtsi128_si32(acc);
        }
    }
#endif
    switch (mode) {
    case 0:
        for (size_t i = 0; i < lhs.len; ++i) result += byte_distance(x[i], rhs ? rhs[i] : pivot);
        break;
    case 1:
        for (size_t i = 0; i < lhs.len; ++i) result += x[i] != (rhs ? rhs[i] : pivot);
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
        for (size_t i = 0; i < lhs.len; ++i) result += (unsigned)x[i] * (rhs ? rhs[i] : pivot);
        break;
    case 5:
        for (size_t i = 0; i < lhs.len; ++i) result += byte_popcount(x[i] ^ (rhs ? rhs[i] : pivot));
        break;
    }
    return result;
}
/* END Lean: rs_reduce */

#endif
