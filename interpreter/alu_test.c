// SPDX-License-Identifier: BSD-3-Clause
// Compare each wire payload with the policy kernel and selectors named by
// Python. Keep every scalar source live, including both indexed bank modes.
#include "internal.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "ALU %04x: %s\n", payload, #test); exit(1); } } while (0)

int main(void)
{
    unsigned payload = 0;
    // Use distinct words for every register and bank slot, including a
    // zero word in r0 so the boolean cases see both truth values.
    uint8_t inputs[8 * RS_REGISTERS + 8 * 64];
    for (unsigned i = 0; i < sizeof(inputs); ++i)
        inputs[i] = (uint8_t)((i / 8) * (2 * (i % 8) + 1));
    Deques d = {.count = 8, .arena = inputs + 8 * RS_REGISTERS};
    for (unsigned i = 0; i < 8; ++i)
        d.banks[i] = (DequeBank){.offset = i * 64, .capacity = 8, .count = 8, .width = 8, .stride = 8};
    Machine m = {.deques = &d, .w = rs_workspace_create_memory(0), .in_loop = true, .ordinal = 2};
    CHECK(m.w);
    for (unsigned i = 0; i < 14; ++i) CHECK(rs_write_value(&m, i, (RsSpan){inputs + 8 * i, 8}));

    unsigned valid = 0, markers = 0, holes = 0;
    for (; payload < 65536; ++payload) {
        uint8_t expected[3], code[] = {0, 0x8e, payload >> 8, payload};
        CHECK(fread(expected, 1, 3, stdin) == 3);
        RsScan scan = rs_scan_program(m.w, (RsSpan){code, sizeof(code)});
        if (expected[0] == 255) {
            CHECK(scan == RS_SCAN_SUCCESS);
            ++markers;
            continue;
        }
        CHECK(scan == RS_SCAN_COMPLETE);
        const RsSpan original = {inputs + 8 * 14, 8};
        CHECK(rs_write_value(&m, 14, original));
        m.result = (RsResult){.remaining = 256};
        Reader wire = {{code + 2, 2}, 0};
        Outcome result = rs_packed_alu(&m, &wire, 14, false);
        CHECK(wire.pos == 2);
        if (expected[0] == 254) {
            CHECK(result == INVALID);
            ++holes;
            continue;
        }
        RsSpan actual, reference;
        uint8_t saved[RS_VALUE_BYTES];
        CHECK(result == COMPLETE && rs_source(&m, 14, &actual));
        memcpy(saved, actual.data, actual.len);
        unsigned spent = m.result.spent;

        // Restore r14 before resolving the reference operands. Either one
        // may read the destination.
        CHECK(rs_write_value(&m, 14, original));
        m.result = (RsResult){.remaining = 256};
        Reader operands = {{expected + 1, 2}, 0};
        CHECK(rs_policy_op(&m, &operands, expected[0], 14));
        CHECK(rs_source(&m, 14, &reference) && actual.len == reference.len);
        CHECK(!memcmp(saved, reference.data, actual.len) && m.result.spent == spent);
        ++valid;
    }
    CHECK(valid == 62664 && markers == 1792 && holes == 1080);
    rs_workspace_destroy(m.w);
    return 0;
}
