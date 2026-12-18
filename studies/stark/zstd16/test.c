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
    if (size <= POOL) {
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
    if (size <= POOL) {
        memset(output, 0xff, size);
        return z16_decode(&work, body, bytes, output, size);
    }
    return z16_decode_p2(&work, body, bytes, slots, size, NULL, NULL);
}

static size_t check_frame(size_t frame_bytes, size_t size)
{
    size_t bytes = compact(frame_bytes, size), declared;
    assert(z16_size(body, bytes, &declared) && declared == size);
    if (size <= POOL) {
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
    assert(ctx);
    const size_t lengths[] = {252, 253, WINDOW, WINDOW + 1, 65535, 65536, POOL, POOL + 1, LIMIT};
    for (size_t i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i) {
        size_t size = lengths[i];
        assert(!ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_windowLog, size <= POOL ? 17 : 14)));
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

static void resident(void)
{
    // The largest possible distance needs offset code 17. After
    // 131,069 RLE literals the final three bytes copy the first three.
    static const uint8_t far[] = {
        0x28,0xb5,0x2f,0xfd,0xa0,0,0,2,0, 0x75,0,0,
        0xdd,0xff,0x1f,'a', 1,0x54,35,17,0, 0xfd,0xff,0,0,2
    };
    memset(input, 'a', POOL);
    memcpy(frame, far, sizeof(far));
    size_t bytes = check_frame(sizeof(far), POOL);
    body[bytes - 3] = 1;
    assert(!decode(bytes, POOL)); // One byte before the start of output.

    // The three-byte count ff 00 01 means 32,768 sequences. Each
    // emits one literal followed by a three-byte match at distance 1.
    static const uint8_t many[] = {
        0x28,0xb5,0x2f,0xfd,0xa0,0,0,2,0, 0x65,0,0,
        0x0d,0,8,'a', 0xff,0,1, 0x54,1,0,0,1
    };
    memcpy(frame, many, sizeof(many));
    bytes = check_frame(sizeof(many), POOL);
    body[bytes - 7] = 1;
    assert(!decode(bytes, POOL)); // One sequence too many.
}

static void sequence_count(void)
{
    // 16 RLE literals, then either no sequences or a three-byte match.
    static const uint8_t zero[] = {16,0x81,'a',0};
    static const uint8_t long_zero[] = {16,0x81,'a',0x80,0};
    static const uint8_t long_one[] = {19,0x81,'a',0x80,1,0x54,16,0,0,2};
    memset(input, 'a', 19);
    memcpy(body, zero, sizeof(zero));
    assert(decode(sizeof(zero), 16) && !memcmp(output, input, 16));
    // Only 00 terminates the section. Positive counts may use two bytes.
    memcpy(body, long_zero, sizeof(long_zero));
    assert(!decode(sizeof(long_zero), 16));
    memcpy(body, long_one, sizeof(long_one));
    assert(decode(sizeof(long_one), 19) && !memcmp(output, input, 19));
}

static void scheduled(void)
{
    // Fill the pool with 128 blocks. In block 129, copy three bytes
    // at the maximum scheduled distance after one literal.
    static const uint8_t header[] = {0x28,0xb5,0x2f,0xfd,0x80,0x20,4,0,2,0};
    static const uint8_t kib[] = {2,0x20,0,'a'};
    static const uint8_t match[] = {0x4d,0,0,8,'a',1,0x54,1,14,0,3,64};
    const size_t size = POOL + 4;
    memset(input, 'a', size);
    memcpy(frame, header, sizeof(header));
    size_t pos = sizeof(header);
    for (unsigned i = 0; i < POOL / 1024; ++i) {
        memcpy(frame + pos, kib, sizeof(kib));
        pos += sizeof(kib);
    }
    memcpy(frame + pos, match, sizeof(match));
    size_t bytes = check_frame(pos + sizeof(match), size);
    uint16_t last[65];
    assert(z16_plan(&work, body, bytes, slots, size, last));
    for (unsigned i = 0; i < 65; ++i) assert(last[i] == (i == 56 ? 64 : i));
    body[bytes - 2] = 4;
    assert(!decode(bytes, size)); // Distance 16,385 despite sufficient physical history.

    // The same output in 130 blocks exceeds this profile's 129-block limit.
    static const uint8_t split[] = {10,0,0,'a',27,0,0,'a'};
    memcpy(frame + pos, split, sizeof(split));
    assert(!decode(compact(pos + sizeof(split), size), size));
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
    body[5] = 0x1f; // The lone explicit weight uses only the high nibble.
    assert(decode(bytes, 16) && !memcmp(input, output, 16));
    body[5] = 0; // No weight for the first symbol.
    assert(!decode(bytes, 16));

    // Six literals split as 2, 2, 2, 0 followed by a 23-byte match.
    // Even an empty fourth stream must consist of exactly its end marker.
    static const uint8_t four[] = {
        29,0x66,0,3, 128,0x10, 1,0,1,0,1,0, 4,4,4,1, 1,0x54,6,0,20,1
    };
    memcpy(body, four, sizeof(four));
    memset(input, 0, 29);
    assert(decode(sizeof(four), 29) && !memcmp(input, output, 29));
    body[15] = 2;
    assert(!decode(sizeof(four), 29));
}

static void short_matches(void)
{
    // 34 distinct literals, then a single copy from byte zero. Vary
    // only the match length so both ends of each short copy are visible.
    static const uint8_t header[] = {0x28,0xb5,0x2f,0xfd,0x20,0, 0x5d,1,0, 0x24,2};
    static const uint8_t sequence[] = {1,0x54,22,5,0,0x2a,1};
    memcpy(frame, header, sizeof(header));
    for (unsigned i = 0; i < 34; ++i)
        input[34 + i] = input[i] = frame[sizeof(header) + i] = (uint8_t)i;
    size_t pos = sizeof(header) + 34;
    memcpy(frame + pos, sequence, sizeof(sequence));
    // The 43-byte payload must fit the declared output.
    for (unsigned n = 9; n <= 34; ++n) {
        frame[5] = (uint8_t)(34 + n);
        frame[pos + 4] = (uint8_t)(n - 3);
        output[34 + n] = 0xff;
        check_frame(pos + sizeof(sequence), 34 + n);
        assert(output[34 + n] == 0xff);
    }
}

static void local_page(void)
{
    // One literal and a three-byte match at distance one. At the start
    // of page 64 the decoder must install its slot. At the end it must
    // report the completed page exactly once.
    static const uint8_t header[] = {0x28,0xb5,0x2f,0xfd,0x80,0x20,4,0,2,0};
    static const uint8_t full[] = {2,0,2,'a'};
    static const uint8_t partial[] = {0xe2,0x3f,0,'b'};
    static const uint8_t match[] = {0x45,0,0, 8,'c',1,0x54,1,0,0,1};
    memcpy(frame, header, sizeof(header));
    size_t pos = sizeof(header);
    memset(input, 'a', POOL);
    for (unsigned i = 0; i < POOL / WINDOW; ++i) {
        memcpy(frame + pos, full, sizeof(full));
        pos += sizeof(full);
    }
    memcpy(frame + pos, match, sizeof(match));
    memset(input + POOL, 'c', 4);
    check_frame(pos + sizeof(match), POOL + 4);

    frame[6] = 0;
    frame[7] = 8;
    memcpy(frame + pos, partial, sizeof(partial));
    memcpy(frame + pos + sizeof(partial), match, sizeof(match));
    memset(input + POOL, 'b', PAGE - 4);
    memset(input + POOL + PAGE - 4, 'c', 4);
    check_frame(pos + sizeof(partial) + sizeof(match), POOL + PAGE);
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
    uint16_t last_use[65];
    assert(z16_plan(&work, body, bytes, slots, size, last_use));
    assert(last_use[63] == 64 && last_use[64] == 64);

    // Reuse of the previous frame's sequence tables must fail.
    static const uint8_t repeat[] = {0x25,0,0, 0,1,0xfc,1};
    size_t last = bytes - sizeof(match);
    memcpy(body + last, repeat, sizeof(repeat));
    assert(!decode(last + sizeof(repeat), size));
    memcpy(body + last, match, sizeof(match));

    body[5] = 63; // Overwrite the active source before the match ends.
    assert(!decode(bytes, size));
    assert(!z16_plan(&work, body, bytes, slots, size, last_use));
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
    resident();
    sequence_count();
    scheduled();
    huffman();
    short_matches();
    local_page();
    overlap();
    puts("Compact Zstd16 round trips, profile bounds and scheduled reads passed.");
}
