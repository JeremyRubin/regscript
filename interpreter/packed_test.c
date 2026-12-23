#include "packed.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #test); exit(1); } } while (0)

static void check_directory(void)
{
    for (unsigned regions = 0; regions <= 64; ++regions) {
        for (unsigned routines = 0; routines <= 255; ++routines) {
            bool compact = regions < 8 && routines < 8 && regions + 8 * routines < 63;
            uint8_t bytes[] = {128 + 63 + regions, 0x80, 1, routines};
            Reader r = {{bytes, sizeof(bytes)}, 0};
            RsDirectoryHeader h;
            CHECK(rs_directory_header(&r, &h) == !compact);
            if (compact) {
                bytes[0] = 128 + regions + 8 * routines;
                r.pos = 0;
                CHECK(rs_directory_header(&r, &h));
            }
            CHECK(h.regions == regions && h.routines == routines && h.contribution == 128);
            CHECK(r.pos == (compact ? 3u : 4u));
        }
    }
    const uint8_t bodies[] = {1, 0, 1, 0xf0, 0xb0};
    Reader r = {{bodies, sizeof(bodies)}, 0};
    DequeRoutine defs[3];
    CHECK(rs_directory_ranges(&r, defs, 3));
    CHECK(defs[0].body.data == defs[1].body.data && defs[1].body.len == 1);
    CHECK(defs[2].body.data == bodies + 4 && r.pos == sizeof(bodies));
    r.pos = 0;
    --r.bytes.len;
    CHECK(!rs_directory_ranges(&r, defs, 3));
    r.pos = 1;
    CHECK(!rs_directory_ranges(&r, defs, 1));
}

int main(void)
{
    check_directory();
    const uint64_t max = UINT64_MAX;
    RsProduct value = rs_accumulate((RsProduct){1, max - 1}, max, max);
    CHECK(value.low == max && value.high == max);
    value = rs_accumulate((RsProduct){max, 1}, max, max);
    CHECK(value.low == max - 2 && value.high == 3);
    value = rs_accumulate((RsProduct){0, 0}, max, 1);
    CHECK(value.low == 0 && value.high == 1);

    uint8_t x[RS_VALUE_BYTES + 1], y[RS_VALUE_BYTES + 3];
    for (unsigned i = 0; i < RS_VALUE_BYTES; ++i) {
        x[i + 1] = (uint8_t)(i * 23);
        y[i + 3] = (uint8_t)(i * 51 + 7);
    }
    for (unsigned mode = 0; mode < 6; ++mode) {
        for (unsigned broadcast = 0; broadcast <= 1; ++broadcast) {
            uint32_t expected = 0;
            const uint8_t *right = broadcast ? NULL : y + 3;
            for (size_t n = 0; n <= RS_VALUE_BYTES; ++n) {
                if (n) {
                    int a = x[n], b = broadcast ? 177 : y[n + 2];
                    uint32_t d = (uint32_t)abs(a - b);
                    switch (mode) {
                    case 0: expected += d; break;
                    case 1: expected += a != b; break;
                    case 2: expected += d * d; break;
                    case 3: if (d > expected) expected = d; break;
                    case 4: expected += (uint32_t)(a * b); break;
                    case 5:
                        for (unsigned bits = (unsigned)(a ^ b); bits; bits &= bits - 1)
                            ++expected;
                        break;
                    }
                }
                CHECK(rs_reduce(mode, (RsSpan){x + 1, n}, right, 177) == expected);
            }
        }
    }
    const uint32_t maxima[] = {132600, 520, 33813000, 255, 33813000, 4160};
    for (unsigned mode = 0; mode < 6; ++mode) {
        memset(x, mode == 4 ? 255 : 0, sizeof(x));
        CHECK(rs_reduce(mode, (RsSpan){x + 1, RS_VALUE_BYTES}, NULL, 255) == maxima[mode]);
    }
    return 0;
}
