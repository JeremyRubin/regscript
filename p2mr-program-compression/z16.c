/* SPDX-License-Identifier: BSD-3-Clause
 * Adapted from Zstandard v1.5.7, doc/educational_decoder/zstd_decompress.c.
 * Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
 * See LICENSE in this directory.
 */
#include "z16.h"
#include <limits.h>
#include <string.h>

_Static_assert(UINT_MAX >= 0xffffffffu, "requires at least 32-bit unsigned");
_Static_assert(sizeof(Z16Workspace) == 9216, "unexpected compact Zstd workspace layout");

/* Keep the sequence loop and its constant copy widths visible together. */
#ifdef __GNUC__
#define Z16_INLINE static inline __attribute__((always_inline))
#else
#define Z16_INLINE static inline
#endif

enum { P2_WINDOW = 16384, PAGE = 2048, SLOTS = 64, MAX_BYTES = 4000000 };
enum { LL, OF, ML };

typedef struct {
    const uint8_t *p;
    size_t n;
} Input;

/* BEGIN Lean: take */
static const uint8_t *take(Input *in, size_t n)
{
    if (n > in->n) return NULL;
    const uint8_t *p = in->p;
    in->p += n;
    in->n -= n;
    return p;
}
/* END Lean: take */

/* BEGIN Lean: le16 */
static uint32_t le16(const uint8_t *p)
{
    return p[0] | ((uint32_t)p[1] << 8);
}
/* END Lean: le16 */

/* BEGIN Lean: le32 */
static uint32_t le32(const uint8_t *p)
{
    return le16(p) | (le16(p + 2) << 16);
}
/* END Lean: le32 */

/* BEGIN Lean: floor_log2 */
static unsigned floor_log2(uint32_t x)
{
    /* All callers pass a positive value. */
#if defined(__GNUC__) && UINT_MAX == 0xffffffffu && !defined(Z16_FORCE_PORTABLE)
    return 31u - (unsigned)__builtin_clz(x);
#else
    unsigned n = 0;
    while (x >>= 1) ++n;
    return n;
#endif
}
/* END Lean: floor_log2 */

/* Huffman and sequence streams run backwards, starting immediately
 * below the final one bit. A stream is at most one block long. */
typedef struct {
    const uint8_t *base;
    unsigned left;
} Bits;

/* BEGIN Lean: start_bits */
static bool start_bits(Bits *b, Input in)
{
    if (!in.n || !in.p[in.n - 1]) return false;
    b->base = in.p;
    b->left = (unsigned)(in.n - 1) * 8 + floor_log2(in.p[in.n - 1]);
    return true;
}
/* END Lean: start_bits */

/* Return the next 57 or more bits at the high end, zero-extended on
 * short input. The caller checks the number of bits actually used. */
/* BEGIN Lean: look */
Z16_INLINE uint64_t look(const Bits *b)
{
    unsigned n = (b->left + 7) / 8;
    uint64_t word;
    if (n >= 8) {
        const uint8_t *p = b->base + n - 8;
        word = le32(p) | ((uint64_t)le32(p + 4) << 32);
    } else {
        word = 0;
        for (unsigned i = 0; i < n; ++i)
            word = (word >> 8) | ((uint64_t)b->base[i] << 56);
    }
    return word << ((0u - b->left) & 7);
}
/* END Lean: look */

/* Splitting the shift also handles a zero-width field without shifting
 * by 64. Each individual field uses at most 17 bits. */
/* BEGIN Lean: field */
static unsigned field(uint64_t *word, unsigned width)
{
    unsigned value = (unsigned)((*word >> 1) >> (63 - width));
    *word <<= width;
    return value;
}
/* END Lean: field */

/* FSE distribution descriptions run forwards. Fields use at most 10
 * bits. These headers are immediately followed by another stream. */
typedef struct {
    Input in;
    unsigned bits, available;
} Header;

/* BEGIN Lean: read_field */
static bool read_field(Header *h, unsigned width, unsigned *value)
{
    while (h->available < width) {
        const uint8_t *next = take(&h->in, 1);
        if (!next) return false;
        h->bits |= (unsigned)*next << h->available;
        h->available += 8;
    }
    *value = h->bits & ((1u << width) - 1);
    h->bits >>= width;
    h->available -= width;
    return true;
}
/* END Lean: read_field */

/* The frequencies sum to 2^log, counting -1 as one. The odd step
 * visits each state once. Low-probability symbols occupy the tail. */
/* BEGIN Lean: build_fse */
static void build_fse(Z16Entry *table, unsigned log, const int16_t *freq, unsigned count)
{
    const unsigned size = 1u << log;
    unsigned high = size, pos = 0;
    uint16_t next[53];
    for (unsigned s = 0; s < count; ++s) {
        if (freq[s] == -1) table[--high].symbol = (uint8_t)s;
        next[s] = freq[s] < 0 ? 1 : (uint16_t)freq[s];
    }
    const unsigned step = (size >> 1) + (size >> 3) + 3;
    for (unsigned s = 0; s < count; ++s) {
        for (int i = 0; i < freq[s]; ++i) {
            table[pos].symbol = (uint8_t)s;
            do {
                pos = (pos + step) & (size - 1);
            } while (pos >= high);
        }
    }
    for (unsigned i = 0; i < size; ++i) {
        unsigned state = next[table[i].symbol]++;
        unsigned bits = log - floor_log2(state);
        table[i].bits = (uint8_t)bits;
        table[i].base = (uint16_t)((state << bits) - size);
    }
}
/* END Lean: build_fse */

/* BEGIN Lean: read_fse */
static bool read_fse(Input *in, Z16Entry *table, unsigned *log,
                     unsigned max_log, unsigned alphabet)
{
    Header h = {*in, 0, 0};
    unsigned low;
    if (!read_field(&h, 4, &low) || low + 5 > max_log) return false;
    *log = low + 5;
    unsigned remaining = 1u << *log;
    int16_t freq[53] = {0};
    unsigned count = 0, nonzero = 0;
    while (remaining) {
        if (count >= alphabet) return false;
        /* Values below the threshold use one fewer bit. */
        unsigned width = floor_log2(remaining + 1);
        unsigned threshold = (2u << width) - remaining - 2;
        unsigned value;
        if (!read_field(&h, width, &value)) return false;
        if (value >= threshold) {
            unsigned extra;
            if (!read_field(&h, 1, &extra)) return false;
            if (extra) value += (1u << width) - threshold;
        }
        freq[count++] = (int16_t)((int)value - 1);
        if (value != 1) {
            remaining -= value ? value - 1 : 1;
            ++nonzero;
        } else {
            unsigned skip;
            do {
                if (!read_field(&h, 2, &skip)) return false;
                count += skip;
                if (count >= alphabet) return false;
            } while (skip == 3);
        }
    }
    if (nonzero < 2) return false;
    *in = h.in;
    build_fse(table, *log, freq, count);
    return true;
}
/* END Lean: read_fse */

/* BEGIN Lean: read_weights */
static bool read_weights(Input in, uint8_t weights[256], unsigned *count)
{
    Z16Entry table[64];
    unsigned log;
    Bits b;
    if (!read_fse(&in, table, &log, 6, 12) ||
        !start_bits(&b, in) || b.left < 2 * log) return false;
    uint64_t word = look(&b);
    unsigned first = field(&word, log);
    unsigned second = field(&word, log);
    b.left -= 2 * log;

    /* Unlike sequences, weights have no explicit count. Both final
     * symbols are emitted when the next transition would run out. */
    for (unsigned i = 0; i < 254; ++i) {
        Z16Entry entry = table[first];
        weights[i] = entry.symbol;
        if (entry.bits > b.left) {
            weights[i + 1] = table[second].symbol;
            *count = i + 2;
            return true;
        }
        first = second;
        word = look(&b);
        second = entry.base + field(&word, entry.bits);
        b.left -= entry.bits;
    }
    return false;
}
/* END Lean: read_weights */

/* BEGIN Lean: read_huffman */
static bool read_huffman(Input *in, uint16_t *table, unsigned *log)
{
    const uint8_t *header = take(in, 1);
    if (!header) return false;
    unsigned count;
    uint8_t weights[256];
    if (*header >= 128) {
        count = *header - 127;
        const uint8_t *p = take(in, (count + 1) / 2);
        if (!p) return false;
        for (unsigned i = 0; i < count; ++i)
            weights[i] = i & 1 ? p[i / 2] & 15 : p[i / 2] >> 4;
    } else {
        Input encoded = {take(in, *header), *header};
        if (!encoded.p || !read_weights(encoded, weights, &count)) return false;
    }

    /* The omitted last weight must complete a power of two. */
    unsigned total = 0, ranks[12] = {0};
    for (unsigned i = 0; i < count; ++i) {
        unsigned w = weights[i];
        if (w > 11) return false;
        if (w) total += 1u << (w - 1);
        ++ranks[w];
    }
    if (!total || total >= 2048) return false;
    *log = floor_log2(total) + 1;
    unsigned rest = (1u << *log) - total;
    if (rest & (rest - 1)) return false;
    unsigned last = floor_log2(rest) + 1;
    weights[count++] = (uint8_t)last;
    ++ranks[last];
    if (ranks[1] < 2 || (ranks[1] & 1)) return false;

    /* Sort by weight, then symbol. Each entry packs symbol and width. */
    unsigned pos = 0;
    for (unsigned w = 1; w <= *log; ++w) {
        unsigned n = ranks[w] << (w - 1);
        ranks[w] = pos;
        pos += n;
    }
    for (unsigned i = 0; i < count; ++i) {
        unsigned w = weights[i];
        if (!w) continue;
        uint16_t entry = (uint16_t)((i << 8) | (*log + 1 - w));
        for (unsigned n = 1u << (w - 1); n; --n) table[ranks[w]++] = entry;
    }
    return true;
}
/* END Lean: read_huffman */

typedef struct {
    Z16Workspace *work;
    unsigned huff_log, log[3], recent[3];
    bool have_sequences;
} Frame;

/* Decode literals only when a sequence needs them. The input stays
 * available, so four bit cursors replace a block-sized staging buffer. */
typedef struct {
    const uint8_t *plain;
    unsigned kind, left;
    Bits streams[4];
    unsigned stream, segment, available;
} Literals;

/* BEGIN Lean: read_literals */
static bool read_literals(Frame *f, Input *in, unsigned limit, Literals *lit)
{
    if (!in->n) return false;
    unsigned format = (in->p[0] >> 2) & 3;
    lit->kind = in->p[0] & 3;
    if (lit->kind <= 1) {
        unsigned bytes = (format & 1) ? (format + 3) / 2 : 1;
        const uint8_t *p = take(in, bytes);
        if (!p) return false;
        lit->left = bytes == 1 ? p[0] >> 3 : le16(p) >> 4;
        if (bytes == 3) lit->left |= (unsigned)p[2] << 12;
        if (lit->left > limit) return false;
        lit->plain = take(in, lit->kind ? 1 : lit->left);
        return lit->plain != NULL;
    }

    unsigned bytes = format < 2 ? 3 : format + 2;
    unsigned width = 4 * bytes - 2;
    const uint8_t *p = take(in, bytes);
    if (!p) return false;
    uint64_t sizes = le16(p) | ((uint64_t)p[2] << 16);
    if (bytes >= 4) sizes |= (uint64_t)p[3] << 24;
    if (bytes == 5) sizes |= (uint64_t)p[4] << 32;
    lit->left = (unsigned)(sizes >> 4) & ((1u << width) - 1);
    if (!lit->left || lit->left > limit) return false;
    size_t size = sizes >> (width + 4);
    Input payload = {take(in, size), size};
    if (!payload.p) return false;
    if (lit->kind == 2 && !read_huffman(&payload, f->work->huffman, &f->huff_log)) return false;
    if (!f->huff_log) return false;

    lit->stream = 0;
    if (!format) {
        lit->available = lit->segment = lit->left;
        return start_bits(lit->streams, payload);
    }
    const uint8_t *jump = take(&payload, 6);
    if (!jump || lit->left < 6) return false;
    lit->available = lit->segment = (lit->left + 3) / 4;
    for (unsigned i = 0; i < 3; ++i) {
        unsigned n = le16(jump + 2 * i);
        Input part = {take(&payload, n), n};
        if (!part.p || !start_bits(&lit->streams[i], part)) return false;
    }
    return start_bits(&lit->streams[3], payload) &&
           (lit->left > 3 * lit->segment || !lit->streams[3].left);
}
/* END Lean: read_literals */

/* BEGIN Lean: smaller */
static unsigned smaller(unsigned a, unsigned b)
{
    return a < b ? a : b;
}
/* END Lean: smaller */

/* The caller checks the literal count and output capacity before copying. */
/* BEGIN Lean: copy_literals */
Z16_INLINE bool copy_literals(const Frame *f, Literals *lit, uint8_t *dst, unsigned n)
{
    if (lit->kind == 0) {
        if (n == 1) *dst = *lit->plain;
        else memcpy(dst, lit->plain, n);
        lit->plain += n;
        lit->left -= n;
    } else if (lit->kind == 1) {
        memset(dst, *lit->plain, n);
        lit->left -= n;
    } else {
        while (n) {
            Bits *b = &lit->streams[lit->stream];
            unsigned count = smaller(n, lit->available);
            lit->available -= count;
            lit->left -= count;
            n -= count;
            while (count) {
                uint64_t word = look(b);
                /* Five codes consume at most 55 of the 57 usable bits. */
                unsigned used = 0, chunk = smaller(5, count);
                count -= chunk;
                while (chunk--) {
                    uint16_t entry = f->work->huffman[word >> (64 - f->huff_log)];
                    *dst++ = (uint8_t)(entry >> 8);
                    unsigned width = entry & 255;
                    word <<= width;
                    used += width;
                }
                if (used > b->left) return false;
                b->left -= used;
            }
            if (!lit->available) {
                if (b->left) return false;
                ++lit->stream;
                lit->available = smaller(lit->segment, lit->left);
            }
        }
    }
    return true;
}
/* END Lean: copy_literals */

/* The first 64 pages occupy their own slots. Later slots are packed
 * directly in the tape. Only the current owner of each slot is mutable. */
typedef struct {
    uint8_t *base;
    unsigned pos, size;
    const uint8_t *tape;
    uint16_t owner[SLOTS];
    uint8_t *current;
    Z16Page visit;
    void *arg;
    uint16_t *last_use;
} Output;

/* BEGIN Lean: page_slot */
static unsigned page_slot(const Output *out, unsigned page)
{
    if (page < SLOTS) return page;
    unsigned bit = (page - SLOTS) * 6;
    const uint8_t *p = out->tape + bit / 8;
    unsigned word = (bit & 7) > 2 ? le16(p) : *p;
    return (word >> (bit & 7)) & 63;
}
/* END Lean: page_slot */

/* BEGIN Lean: destination */
static uint8_t *destination(Output *out)
{
    if (out->pos % PAGE == 0) {
        unsigned page = out->pos / PAGE;
        unsigned slot = page_slot(out, page);
        /* Replace before checking even the first source of the new page. */
        out->owner[slot] = (uint16_t)page;
        out->current = out->base + slot * PAGE;
    }
    return out->current + out->pos % PAGE;
}
/* END Lean: destination */

/* BEGIN Lean: advance */
static void advance(Output *out, unsigned n)
{
    unsigned start = out->pos & ~(PAGE - 1u);
    out->pos += n;
    if (out->visit && (out->pos % PAGE == 0 || out->pos == out->size)) {
        out->visit(out->arg, start, out->current, out->pos - start);
    }
}
/* END Lean: advance */

/* BEGIN Lean: emit_literals */
static bool emit_literals(const Frame *f, Output *out, Literals *lit, unsigned length)
{
    if (!length) return true;
    if (!out->tape) {
        uint8_t *dst = out->base + out->pos;
        out->pos += length;
        return copy_literals(f, lit, dst, length);
    }
    while (length) {
        unsigned n = smaller(length, PAGE - out->pos % PAGE);
        if (!copy_literals(f, lit, destination(out), n)) return false;
        advance(out, n);
        length -= n;
    }
    return true;
}
/* END Lean: emit_literals */

/* For width <= n <= 2 * width the two writes cover exactly n bytes.
 * Any shared bytes have the same source. Neither end needs padding. */
/* BEGIN Lean: copy_ends */
Z16_INLINE void copy_ends(uint8_t *dst, const uint8_t *src, unsigned n, unsigned width)
{
    memcpy(dst, src, width);
    memcpy(dst + (n - width), src + (n - width), width);
}
/* END Lean: copy_ends */

/* BEGIN Lean: copy_match */
Z16_INLINE void copy_match(uint8_t *dst, const uint8_t *src, unsigned distance, unsigned n)
{
    if (n <= distance && n <= 64 && n >= 2) {
        if (n >= 32) copy_ends(dst, src, n, 32);
        else if (n >= 16) copy_ends(dst, src, n, 16);
        else if (n >= 8) copy_ends(dst, src, n, 8);
        else if (n >= 4) copy_ends(dst, src, n, 4);
        else copy_ends(dst, src, n, 2);
        return;
    }
    /* Seed overlapping copies with one period, then double the initialized
     * prefix. Both memcpy ranges are disjoint even at distance one. */
    unsigned done = smaller(distance, n);
    memcpy(dst, src, done);
    while (done < n) {
        unsigned chunk = smaller(done, n - done);
        memcpy(dst + done, dst, chunk);
        done += chunk;
    }
}
/* END Lean: copy_match */

/* BEGIN Lean: emit_paged_match */
static bool emit_paged_match(Output *out, unsigned distance, unsigned length)
{
    if (!distance || distance > out->pos || distance > P2_WINDOW) return false;
    while (length) {
        uint8_t *dst = destination(out);
        unsigned source = out->pos - distance;
        unsigned slot = page_slot(out, source / PAGE);
        if (out->owner[slot] != source / PAGE) return false;
        /* Each fragment stays on one source and one destination page.
         * Destinations only increase, so the last assignment wins. */
        if (out->last_use) out->last_use[source / PAGE] = (uint16_t)(out->pos / PAGE);
        unsigned n = smaller(length, PAGE - out->pos % PAGE);
        n = smaller(n, PAGE - source % PAGE);
        copy_match(dst, out->base + slot * PAGE + source % PAGE, distance, n);
        advance(out, n);
        length -= n;
    }
    return true;
}
/* END Lean: emit_paged_match */

/* Predefined distributions and additional bits from the educational decoder. */
/* BEGIN Lean: sequence_arrays */
static const int16_t LL_DEFAULT[36] = {
    4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1,  1,  2,  2,
    2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1, 1, -1, -1, -1, -1};
static const int16_t OF_DEFAULT[29] = {
    1, 1, 1, 1, 1, 1, 2, 2, 2, 1,  1,  1,  1,  1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1};
static const int16_t ML_DEFAULT[53] = {
    1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1,  1,  1,  1,  1,  1,  1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,  1,  1,  1,  1,  1,  1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1};

static const uint32_t LL_BASE[36] = {
    0,  1,  2,   3,   4,   5,    6,    7,    8,    9,     10,    11,
    12, 13, 14,  15,  16,  18,   20,   22,   24,   28,    32,    40,
    48, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536};
static const uint8_t LL_BITS[36] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  0,  0,  0,  0,  1,  1,
    1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};

static const uint32_t ML_BASE[53] = {
    3,  4,   5,   6,   7,    8,    9,    10,   11,    12,    13,   14, 15, 16,
    17, 18,  19,  20,  21,   22,   23,   24,   25,    26,    27,   28, 29, 30,
    31, 32,  33,  34,  35,   37,   39,   41,   43,    47,    51,   59, 67, 83,
    99, 131, 259, 515, 1027, 2051, 4099, 8195, 16387, 32771, 65539};
static const uint8_t ML_BITS[53] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  0,  0,  0,  0,  0,  0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  0,  0,  0,  1,  1,  1, 1,
    2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};
/* END Lean: sequence_arrays */

/* BEGIN Lean: sequence_table */
static bool sequence_table(Frame *f, Input *in, Z16Entry *table, unsigned type, unsigned mode)
{
    static const unsigned alphabet[] = {36, 32, 53};
    static const unsigned max_log[] = {9, 8, 9};
    static const unsigned default_log[] = {6, 5, 6};
    static const unsigned sizes[] = {36, 29, 53};
    static const int16_t *const defaults[] = {LL_DEFAULT, OF_DEFAULT, ML_DEFAULT};
    unsigned *log = &f->log[type];
    if (mode == 3) return f->have_sequences;
    if (mode == 2) return read_fse(in, table, log, max_log[type], alphabet[type]);
    if (mode == 1) {
        const uint8_t *symbol = take(in, 1);
        if (!symbol || *symbol >= alphabet[type]) return false;
        table[0] = (Z16Entry){0, *symbol, 0};
        *log = 0;
    } else {
        *log = default_log[type];
        build_fse(table, *log, defaults[type], sizes[type]);
    }
    return true;
}
/* END Lean: sequence_table */

/* BEGIN Lean: resolve_offset */
Z16_INLINE unsigned resolve_offset(unsigned value, bool no_literals, unsigned recent[3])
{
    /* When no literals precede a match, codes 1..3 select the second,
     * third and first-minus-one offsets respectively. */
    unsigned index = 3, offset;
    if (value <= 3) {
        index = value - 1 + no_literals;
        if (!index) return recent[0];
        offset = index == 3 ? recent[0] - 1 : recent[index];
    } else {
        offset = value - 3;
    }
    if (index > 1) recent[2] = recent[1];
    recent[1] = recent[0];
    recent[0] = offset;
    return offset;
}
/* END Lean: resolve_offset */

/* BEGIN Lean: compressed_block */
static bool compressed_block(Frame *f, Input in, Output *out, unsigned limit)
{
    Literals lit;
    if (!read_literals(f, &in, limit, &lit)) return false;
    const uint8_t *head = take(&in, 1);
    if (!head) return false;
    if (!*head) return !in.n && lit.left && emit_literals(f, out, &lit, lit.left);

    /* The three-byte form starts at 32,512 sequences. Only a resident
     * block can fit that many matches of at least three bytes each. */
    unsigned count = *head;
    if (count >= 128) {
        const uint8_t *next = take(&in, count == 255 ? 2 : 1);
        if (!next) return false;
        count = count == 255 ? 0x7f00u + le16(next) : ((count - 128) << 8) + *next;
    }
    unsigned room = limit - lit.left;
    if (!count || count > room / 3) return false;

    Z16Workspace *w = f->work;
    const uint8_t *modes = take(&in, 1);
    if (!modes || (*modes & 3) ||
        !sequence_table(f, &in, w->lengths, LL, *modes >> 6) ||
        !sequence_table(f, &in, w->offsets, OF, (*modes >> 4) & 3) ||
        !sequence_table(f, &in, w->matches, ML, (*modes >> 2) & 3)) return false;
    f->have_sequences = true;
    Bits b;
    unsigned start = f->log[LL] + f->log[OF] + f->log[ML];
    if (!start_bits(&b, in) || start > b.left) return false;
    uint64_t word = look(&b);
    unsigned ll = field(&word, f->log[LL]);
    unsigned of = field(&word, f->log[OF]);
    unsigned ml = field(&word, f->log[ML]);
    b.left -= start;

    /* Execute immediately. No array of decoded sequences is needed. */
    while (count--) {
        Z16Entry l = w->lengths[ll], o = w->offsets[of], m = w->matches[ml];
        /* The last three bytes can copy from byte zero. The encoded
         * offset then reaches (128 KiB - 3) + 3 = 2^17. */
        if (o.symbol > 17) return false;
        word = look(&b);
        unsigned offset = (1u << o.symbol) + field(&word, o.symbol);
        unsigned match = ML_BASE[m.symbol] + field(&word, ML_BITS[m.symbol]);
        unsigned length = LL_BASE[l.symbol] + field(&word, LL_BITS[l.symbol]);
        unsigned used = o.symbol + ML_BITS[m.symbol] + LL_BITS[l.symbol];
        if (used > b.left || length > lit.left || match > room) return false;
        b.left -= used;
        room -= match;
        if (count) {
            unsigned step = l.bits + m.bits + o.bits;
            if (step > b.left) return false;
            if (used + step > 57) word = look(&b);
            ll = l.base + field(&word, l.bits);
            ml = m.base + field(&word, m.bits);
            of = o.base + field(&word, o.bits);
            b.left -= step;
        }
        unsigned distance = resolve_offset(offset, !length, f->recent);
        /* A sequence entirely inside the current page can use the same
         * contiguous copy as a resident program. At offset zero the new
         * slot must be installed first, even if all its reads are local. */
        unsigned here = out->tape ? out->pos % PAGE : out->pos;
        if (!out->tape || (here && here + length + match <= PAGE && distance <= here + length)) {
            uint8_t *dst = (out->tape ? out->current : out->base) + here;
            if (!distance || distance > here + length) return false;
            if (length && !copy_literals(f, &lit, dst, length)) return false;
            copy_match(dst + length, dst + length - distance, distance, match);
            advance(out, length + match);
        } else {
            if (length && !emit_literals(f, out, &lit, length)) return false;
            if (!emit_paged_match(out, distance, match)) return false;
        }
    }
    return b.left == 0 && emit_literals(f, out, &lit, lit.left);
}
/* END Lean: compressed_block */

/* The output length determines both the schedule length and the block
 * layout. Read the shortest Bitcoin CompactSize and leave room for a tag. */
/* BEGIN Lean: read_prefix */
static unsigned read_prefix(Input *in, const uint8_t **tape)
{
    if (!in->p || in->n >= MAX_BYTES) return 0;
    const uint8_t *tag = take(in, 1);
    if (!tag || !*tag || *tag == 255) return 0;
    unsigned size = *tag;
    if (*tag >= 253) {
        const uint8_t *p = take(in, *tag == 253 ? 2 : 4);
        if (!p) return 0;
        size = *tag == 253 ? le16(p) : le32(p);
        if (size < (*tag == 253 ? 253u : 65536u) || size > MAX_BYTES) return 0;
    }
    *tape = NULL;
    if (size > SLOTS * PAGE) {
        unsigned bits = 6 * ((size + PAGE - 1) / PAGE - SLOTS);
        *tape = take(in, (bits + 7) / 8);
        if (!*tape || (bits % 8 && ((*tape)[bits / 8] >> (bits % 8)))) return 0;
    }
    if (!in->n || (!*tape && in->n > size)) return 0;
    return size;
}
/* END Lean: read_prefix */

/* BEGIN Lean: z16_size */
bool z16_size(const uint8_t *body, size_t body_size, size_t *decoded_size)
{
    Input in = {body, body_size};
    const uint8_t *tape;
    unsigned size = read_prefix(&in, &tape);
    if (!size || !decoded_size) return false;
    *decoded_size = size;
    return true;
}
/* END Lean: z16_size */

/* BEGIN Lean: decode */
static bool decode(Z16Workspace *work, Input in, Output *out)
{
    if (!work || !out->base || !out->size || read_prefix(&in, &out->tape) != out->size)
        return false;
    Frame frame = {.work = work, .recent = {1, 4, 8}};
    /* A resident item ends with exactly one compressed block's contents.
     * Its kind, byte length and final flag are all implicit. */
    if (!out->tape)
        return compressed_block(&frame, in, out, out->size) && out->pos == out->size;

    /* Bound entropy table rebuilds even if the stream splits the output
     * into many tiny blocks. */
    unsigned blocks = 1 + out->size / 1024;
    while (blocks--) {
        const uint8_t *p = take(&in, 3);
        if (!p) return false;
        unsigned header = le16(p) | ((unsigned)p[2] << 16);
        unsigned kind = (header >> 1) & 3;
        unsigned size = header >> 3;
        if (kind == 3 || !size || size > P2_WINDOW) return false;
        const uint8_t *payload = take(&in, kind == 1 ? 1 : size);
        if (!payload) return false;
        unsigned limit = smaller(P2_WINDOW, out->size - out->pos);
        if (kind == 2) {
            if (!compressed_block(&frame, (Input){payload, size}, out, limit)) return false;
        } else {
            Literals lit = {.plain = payload, .kind = kind, .left = size};
            if (size > limit || !emit_literals(&frame, out, &lit, size)) return false;
        }
        if (header & 1) return !in.n && out->pos == out->size;
    }
    return false;
}
/* END Lean: decode */

/* BEGIN Lean: z16_decode */
bool z16_decode(Z16Workspace *work, const uint8_t *body, size_t body_size,
                uint8_t *output, size_t decoded_size)
{
    if (decoded_size > SLOTS * PAGE) return false;
    Output out = {.base = output, .size = (unsigned)decoded_size};
    return decode(work, (Input){body, body_size}, &out);
}
/* END Lean: z16_decode */

/* BEGIN Lean: z16_decode_p2 */
bool z16_decode_p2(Z16Workspace *work, const uint8_t *body, size_t body_size,
                   uint8_t *slots, size_t decoded_size, Z16Page visit, void *arg)
{
    if (decoded_size <= SLOTS * PAGE || decoded_size > MAX_BYTES) return false;
    Output out = {.base = slots, .size = (unsigned)decoded_size, .visit = visit, .arg = arg};
    return decode(work, (Input){body, body_size}, &out);
}
/* END Lean: z16_decode_p2 */

/* BEGIN Lean: z16_plan */
bool z16_plan(Z16Workspace *work, const uint8_t *body, size_t body_size,
              uint8_t *slots, size_t decoded_size, uint16_t *last_use)
{
    if (!last_use || decoded_size <= SLOTS * PAGE || decoded_size > MAX_BYTES) return false;
    Output out = {.base = slots, .size = (unsigned)decoded_size, .last_use = last_use};
    for (unsigned i = 0; i < (out.size + PAGE - 1) / PAGE; ++i) last_use[i] = (uint16_t)i;
    return decode(work, (Input){body, body_size}, &out);
}
/* END Lean: z16_plan */
