// SPDX-License-Identifier: BSD-3-Clause
#include "z16.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <zstd.h>

#ifdef NDEBUG
#error Tests require assertions
#endif

enum { LIMIT = 4000000, PAGE = 2048, POOL = 64 * PAGE, WINDOW = 16384 };
static Z16Workspace work;
static uint8_t input[LIMIT], output[LIMIT], slots[POOL];
static uint8_t frame[ZSTD_COMPRESSBOUND(LIMIT)], body[sizeof(frame) + PAGE];

static void check_page(void *arg, size_t offset, const uint8_t *data, size_t length)
{
    size_t *next = arg;
    assert(offset == *next && offset % PAGE == 0 && length > 0 && length <= PAGE);
    assert(offset + length <= sizeof(input));
    assert(!memcmp(data, input + offset, length));
    *next += length;
}

// Strip a known-size, dictionary-free frame after checking it with libzstd.
static size_t compact(size_t bytes, size_t size)
{
    assert(ZSTD_decompress(output, size, frame, bytes) == size);
    assert(!memcmp(input, output, size));
    size_t start = 5u + !(frame[4] & 32) + (1u << (frame[4] >> 6));
    if (size <= WINDOW) {
        assert((frame[start] & 7) == 5); // Final compressed block.
        start += 3;
    }

    size_t n = size < 253 ? 1 : size <= 65535 ? 3 : 5;
    body[0] = n == 1 ? (uint8_t)size : n == 3 ? 253 : 254;
    for (size_t i = 1; i < n; ++i) body[i] = (uint8_t)(size >> (8 * (i - 1)));

    // Recycling the oldest slot always preserves the 16 KiB history.
    size_t bits = 0;
    for (size_t pos = POOL; pos < size; pos += PAGE) {
        const unsigned slot = (pos / PAGE) % 64;
        for (unsigned j = 0; j < 6; ++j, ++bits) {
            if (bits % 8 == 0) body[n + bits / 8] = 0;
            body[n + bits / 8] |= ((slot >> j) & 1) << (bits % 8);
        }
    }
    n += (bits + 7) / 8;
    memcpy(body + n, frame + start, bytes - start);
    return n + bytes - start;
}

static bool decode(size_t bytes, size_t size)
{
    if (size <= POOL) return z16_decode(&work, body, bytes, output, size);
    return z16_decode_p2(&work, body, bytes, slots, size, NULL, NULL);
}

static size_t check_frame(size_t frame_bytes, size_t size)
{
    size_t bytes = compact(frame_bytes, size), declared;
    assert(z16_size(body, bytes, &declared) && declared == size);
    if (size <= POOL) {
        memset(output, 0xff, size);
        assert(decode(bytes, size));
        assert(!memcmp(input, output, size));
        assert(!z16_decode_p2(&work, body, bytes, slots, size, NULL, NULL));
    } else {
        size_t next = 0;
        assert(z16_decode_p2(&work, body, bytes, slots, size, check_page, &next));
        assert(next == size);
        assert(!z16_decode(&work, body, bytes, output, size));
    }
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
    const size_t lengths[] = {252, 253, WINDOW, WINDOW + 1, 65535, 65536, POOL, POOL + 1, LIMIT};
    for (size_t i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i) {
        size_t size = lengths[i];
        size_t compressed = ZSTD_compress2(ctx, frame, sizeof(frame), input, size);
        assert(!ZSTD_isError(compressed));
        size_t bytes = check_frame(compressed, size);
        assert(!decode(bytes - 1, size));
        body[bytes] = 0;
        assert(!decode(bytes + 1, size));
        assert(!decode(bytes, size - 1));
        assert(!decode(bytes, size + 1));
    }
    ZSTD_freeCCtx(ctx);
}

static void invalid_prefixes(void)
{
    static const uint8_t invalid[][10] = {
        {0}, {253,252,0}, {254,255,255,0,0}, {255,1},
        {8},            // Bare block payload exceeds the single-segment window.
    };
    size_t size;
    for (size_t i = 0; i < sizeof(invalid) / sizeof(*invalid); ++i)
        assert(!z16_size(invalid[i], sizeof(invalid[i]), &size));
    // Keep a complete zero-padded tape so only the length is out of range.
    static const uint8_t too_big[PAGE] = {254,1,9,61,0}; // 4,000,001 bytes.
    assert(!z16_size(too_big, sizeof(too_big), &size));
    const uint8_t scheduled[] = {254,1,0,2,0,0};
    for (size_t i = 0; i <= sizeof(scheduled); ++i)
        assert(!z16_size(scheduled, i, &size)); // Truncated size, tape or payload.
}

static void profile(void)
{
    // The first block fills the window. A literal and a 3-byte match
    // follow. libzstd can emit the exact window distance.
    static const uint8_t sample[] = {
        0x28,0xb5,0x2f,0xfd,0x40,0x20,4,63, 2,0,2,'a',
        0x4d,0,0,8,'a',1,0x54,1,14,0,3,64
    };
    memcpy(frame, sample, sizeof(sample));
    memset(input, 'a', WINDOW + 4);
    size_t bytes = check_frame(sizeof(sample), WINDOW + 4);
    body[bytes - 2] = 4;
    assert(!decode(bytes, WINDOW + 4)); // Distance 16,385 despite sufficient physical history.

    // The same output in 18 blocks exceeds this profile's 17-block limit.
    static const uint8_t split[] = {10,0,0,'a',27,0,0,'a'};
    static const uint8_t kib[] = {2,0x20,0,'a'};
    for (unsigned i = 0; i < 16; ++i) memcpy(frame + 8 + 4 * i, kib, sizeof(kib));
    memcpy(frame + 72, split, sizeof(split));
    assert(!decode(compact(72 + sizeof(split), WINDOW + 4), WINDOW + 4));
}

static void huffman(void)
{
    // Two one-bit symbols with a direct weight header and no sequences.
    static const uint8_t sample[] = {
        0x28,0xb5,0x2f,0xfd,0x20,16, 0x4d,0,0, 2,0x41,1,
        128,0x10, 0x55,0x55,1, 0
    };
    memcpy(frame, sample, sizeof(sample));
    for (unsigned i = 0; i < 16; ++i) input[i] = i & 1;
    size_t bytes = check_frame(sizeof(sample), 16);
    assert(bytes == 10 && body[0] == 16 && !memcmp(body + 1, sample + 9, 9));
    body[8] = 2; // One unused bit.
    assert(!decode(bytes, 16));
    body[8] = 1;
    body[5] = 0; // No weight for the first symbol.
    assert(!decode(bytes, 16));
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
    const size_t size = POOL + 12;
    memcpy(frame, prefix, sizeof(prefix));
    memcpy(frame + sizeof(prefix), match, sizeof(match));
    memset(input, 'b', POOL - 12);
    memcpy(input + POOL - 12, "abcdabcdabcdabcdabcdabcd", 24);
    size_t bytes = check_frame(sizeof(prefix) + sizeof(match), size);

    // Reuse of the previous frame's sequence tables must fail.
    static const uint8_t repeat[] = {0x25,0,0, 0,1,0xfc,1};
    size_t last = bytes - sizeof(match);
    memcpy(body + last, repeat, sizeof(repeat));
    assert(!decode(last + sizeof(repeat), size));
    memcpy(body + last, match, sizeof(match));

    body[5] = 63; // Overwrite the active source before the match ends.
    assert(!decode(bytes, size));
    body[5] = 64; // Nonzero schedule padding.
    size_t declared;
    assert(!z16_size(body, bytes, &declared));
    assert(!decode(bytes, size));
    body[5] = 0;
    body[bytes - 1] = 0; // Missing sequence bitstream end marker.
    assert(!decode(bytes, size));
}

int main(void)
{
    memset(&work, 0xa5, sizeof(work));
    generated();
    invalid_prefixes();
    profile();
    huffman();
    overlap();
    puts("Compact Zstd16 round trips, profile bounds and scheduled reads passed.");
}
