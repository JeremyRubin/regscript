#include "lz4.h"

#include <assert.h>
#include <string.h>

static RsLz4Encoder encoder;
static uint8_t wire[65536 + 272], history[2 * RS_LZ4_WINDOW];

static bool run(RsSpan input, uint32_t declared, uint32_t capacity, uint32_t chunk,
                uint32_t sequences, const uint8_t *expected)
{
    RsLz4Decoder d;
    if (!rs_lz4_begin(&d, input, declared, history, capacity, sequences)) return false;
    uint32_t pos = 0;
    do {
        RsSpan part;
        if (!rs_lz4_pull(&d, chunk, &part)) {
            assert(d.phase == RS_LZ4_BAD && !rs_lz4_pull(&d, chunk, &part));
            return false;
        }
        assert(part.len <= chunk && part.len <= capacity - (pos & (capacity - 1)));
        assert(part.len <= declared - pos);
        assert(part.len || d.phase == RS_LZ4_DONE);
        if (expected && part.len) assert(memcmp(part.data, expected + pos, part.len) == 0);
        pos += (uint32_t)part.len;
    } while (d.phase != RS_LZ4_DONE);
    assert(pos == declared && d.cursor == input.len && d.sequences <= sequences);
    return true;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    if (size < 6 || size > 65536) return 0;
    const uint32_t chunk = data[0] | (uint32_t)(data[1] & 31) << 8;
    const uint32_t capacity = (data[1] & 32) ? sizeof(history) : RS_LZ4_WINDOW;
    const uint32_t declared = data[2] | (uint32_t)data[3] << 8;
    const uint32_t sequences = (data[4] & 1) ? UINT32_MAX : data[5];
    const RsSpan input = {data + 6, size - 6};
    run(input, declared, capacity, chunk + 1, sequences, NULL);

    const size_t encoded = rs_lz4_encode(&encoder, input, wire, sizeof(wire));
    assert(encoded);
    assert(run((RsSpan){wire, encoded}, (uint32_t)input.len, capacity, chunk + 1, UINT32_MAX, input.data));
    return 0;
}
