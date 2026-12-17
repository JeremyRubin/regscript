// SPDX-License-Identifier: BSD-3-Clause
#include "z16.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <zstd.h>

#ifdef NDEBUG
#error Tests require assertions
#endif

enum { LIMIT = 4000000, PAGE = 2048, POOL = 64 * PAGE };
static Z16Workspace work;
static uint8_t input[LIMIT + 1], output[LIMIT + 1], slots[POOL];
static uint8_t frame[ZSTD_COMPRESSBOUND(LIMIT + 1)];

static void check_page(void *arg, size_t offset, const uint8_t *data, size_t length)
{
    size_t *next = arg;
    assert(offset == *next && offset % PAGE == 0 && length > 0 && length <= PAGE);
    assert(offset + length <= sizeof(input));
    assert(!memcmp(data, input + offset, length));
    *next += length;
}

static void check_frame(size_t bytes, size_t size)
{
    assert(ZSTD_decompress(output, size, frame, bytes) == size);
    assert(!memcmp(input, output, size));
    memset(output, 0xff, size);
    assert(z16_decode(&work, frame, bytes, output, size));
    assert(!memcmp(input, output, size));

    if (size > POOL) {
        // Recycling the oldest slot always preserves the 16 KiB history.
        uint8_t tape[((LIMIT + PAGE - 1) / PAGE - 64) * 6 / 8 + 1] = {0};
        size_t bits = 0, next = 0;
        for (size_t pos = POOL; pos < size; pos += PAGE) {
            const unsigned slot = (pos / PAGE) % 64;
            for (unsigned j = 0; j < 6; ++j, ++bits)
                tape[bits / 8] |= ((slot >> j) & 1) << (bits % 8);
        }
        assert(z16_decode_p2(&work, frame, bytes, slots, size, tape, (bits + 7) / 8,
                             check_page, &next));
        assert(next == size);
    }
}

static size_t encode(ZSTD_CCtx *ctx, size_t size)
{
    size_t bytes = ZSTD_compress2(ctx, frame, sizeof(frame), input, size);
    assert(!ZSTD_isError(bytes));
    return bytes;
}

static void generated(void)
{
    // A small alphabet gives the encoder both matches and Huffman literals.
    uint32_t state = 123;
    for (size_t i = 0; i < sizeof(input); ++i) {
        state = 1664525U * state + 1013904223U;
        input[i] = state >> 27;
    }
    ZSTD_CCtx *ctx = ZSTD_createCCtx();
    assert(ctx && !ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_windowLog, 14)));
    const size_t lengths[] = {0, 1, 256, 16384, 16385, POOL, LIMIT};
    for (size_t i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i) {
        size_t size = lengths[i];
        size_t bytes = encode(ctx, size);
        check_frame(bytes, size);
        assert(!z16_decode(&work, frame, bytes - 1, output, size));
        assert(!z16_decode(&work, frame, bytes + 1, output, size));
        assert(!z16_decode(&work, frame, bytes, output, size + 1));
        if (size) assert(!z16_decode(&work, frame, bytes, output, size - 1));
    }
    assert(!z16_decode(&work, frame, encode(ctx, LIMIT + 1), output, LIMIT + 1));
    // Valid Zstd frames outside the profile.
    assert(!ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_checksumFlag, 1)));
    assert(!z16_decode(&work, frame, encode(ctx, 1024), output, 1024));
    assert(!ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_checksumFlag, 0)));
    assert(!ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_contentSizeFlag, 0)));
    assert(!z16_decode(&work, frame, encode(ctx, 1024), output, 1024));
    assert(!ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_contentSizeFlag, 1)));
    assert(!ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_windowLog, 15)));
    assert(!z16_decode(&work, frame, encode(ctx, 32768), output, 32768));
    ZSTD_freeCCtx(ctx);
}

static void profile(void)
{
    // 1 KiB window, 1024 repeated 'a' bytes, one literal and a 3-byte
    // match. libzstd can emit the exact window distance.
    static const uint8_t sample[] = {
        0x28,0xb5,0x2f,0xfd,0x40,0,4,3, 2,0x20,0,'a',
        0x4d,0,0,8,'a',1,0x54,1,10,0,3,4
    };
    memcpy(frame, sample, sizeof(sample));
    memset(input, 'a', 1028);
    check_frame(sizeof(sample), 1028);
    frame[sizeof(sample) - 2] = 4;
    assert(!z16_decode(&work, frame, sizeof(sample), output, 1028));

    // The same output in three blocks exceeds this profile's two-block limit.
    static const uint8_t split[] = {10,0,0,'a',27,0,0,'a'};
    memcpy(frame + 12, split, sizeof(split));
    assert(ZSTD_decompress(output, 1028, frame, 12 + sizeof(split)) == 1028);
    assert(!z16_decode(&work, frame, 12 + sizeof(split), output, 1028));
}

static void huffman(void)
{
    // Two one-bit symbols with a direct weight header. There are no
    // sequences, so all sixteen literals are copied at the end.
    static const uint8_t sample[] = {
        0x28,0xb5,0x2f,0xfd,0x20,16, 0x4d,0,0, 2,0x41,1,
        128,0x10, 0x55,0x55,1, 0
    };
    memcpy(frame, sample, sizeof(sample));
    for (unsigned i = 0; i < 16; ++i) input[i] = i & 1;
    check_frame(sizeof(sample), 16);
    frame[16] = 2; // One unused bit.
    assert(!z16_decode(&work, frame, sizeof(sample), output, 16));
    frame[16] = 1;
    frame[13] = 0; // No weight for the first symbol.
    assert(!z16_decode(&work, frame, sizeof(sample), output, 16));
}

static void overlap(void)
{
    // Eight RLE blocks followed by raw "abcd". The last block copies
    // 20 bytes at distance 4, crossing from page 63 to page 64 mid-match.
    static const uint8_t prefix[] = {
        0x28,0xb5,0x2f,0xfd,0x80,0x20, 12,0,2,0,
        2,0,2,'b', 2,0,2,'b', 2,0,2,'b', 2,0,2,'b',
        2,0,2,'b', 2,0,2,'b', 2,0,2,'b', 0xa2,0xff,1,'b',
        0x20,0,0,'a','b','c','d'
    };
    static const uint8_t match[] = {0x3d,0,0, 0,1,0x54,0,0,17,1};
    const size_t bytes = sizeof(prefix) + sizeof(match), size = POOL + 12;
    memcpy(frame, prefix, sizeof(prefix));
    memcpy(frame + sizeof(prefix), match, sizeof(match));
    memset(input, 'b', POOL - 12);
    memcpy(input + POOL - 12, "abcdabcdabcdabcdabcdabcd", 24);
    check_frame(bytes, size);

    // Reuse of the previous frame's sequence tables must fail.
    static const uint8_t repeat[] = {0x25,0,0, 0,1,0xfc,1};
    memcpy(frame + sizeof(prefix), repeat, sizeof(repeat));
    assert(!z16_decode(&work, frame, sizeof(prefix) + sizeof(repeat), output, size));
    memcpy(frame + sizeof(prefix), match, sizeof(match));

    uint8_t tape = 63; // Overwrite the active source before the match ends.
    assert(!z16_decode_p2(&work, frame, bytes, slots, size, &tape, 1, NULL, NULL));
    tape = 64; // Nonzero padding.
    assert(!z16_decode_p2(&work, frame, bytes, slots, size, &tape, 1, NULL, NULL));
    assert(!z16_decode_p2(&work, frame, bytes, slots, size, NULL, 0, NULL, NULL));

    frame[bytes - 1] = 0; // Missing sequence bitstream end marker.
    assert(!z16_decode(&work, frame, bytes, output, size));
}

int main(void)
{
    memset(&work, 0xa5, sizeof(work));
    generated();
    profile();
    huffman();
    overlap();
    puts("Zstd16 round trips, profile bounds and scheduled reads passed.");
}
