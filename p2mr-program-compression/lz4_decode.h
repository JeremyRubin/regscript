// SPDX-License-Identifier: BSD-3-Clause
#ifndef P2MR_LZ4_DECODE_H
#define P2MR_LZ4_DECODE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum {
    P2MR_LZ4_HISTORY_SIZE = 16 * 1024,
    P2MR_LZ4_MAX_FRAME_SIZE = 64 * 1024,
};

typedef void (*p2mr_lz4_sink)(void *context, const uint8_t *bytes, size_t size);

struct p2mr_lz4_input {
    const uint8_t *data;
    size_t size;
    size_t offset;
};

static inline bool p2mr_lz4_read_length(struct p2mr_lz4_input *input, unsigned code,
                                       size_t base, size_t limit, size_t *length)
{
    *length = base + code;
    if (*length > limit) return false;

    if (code == 15) {
        unsigned extra;
        do {
            if (input->offset == input->size) return false;
            extra = input->data[input->offset++];
            if (extra > limit - *length) return false;
            *length += extra;
        } while (extra == 255);
    }
    return true;
}

static inline void p2mr_lz4_write_byte(uint8_t *history, size_t *produced,
                                      uint8_t byte, p2mr_lz4_sink consume,
                                      void *context)
{
    history[*produced % P2MR_LZ4_HISTORY_SIZE] = byte;
    ++*produced;
    if (*produced % P2MR_LZ4_HISTORY_SIZE == 0) {
        consume(context, history, P2MR_LZ4_HISTORY_SIZE);
    }
}

/* Decode one compressed frame payload into a caller-owned history ring.
 * The payload and the ring must be disjoint. The sink consumes each view
 * before returning. Accept its output only when the decoder returns true. */
static inline bool p2mr_lz4_decode_block(const uint8_t *payload, size_t payload_size,
                                         size_t decoded_size,
                                         uint8_t history[P2MR_LZ4_HISTORY_SIZE],
                                         p2mr_lz4_sink consume, void *context)
{
    if (!payload || !history || !consume || decoded_size > P2MR_LZ4_MAX_FRAME_SIZE) return false;
    struct p2mr_lz4_input input = {payload, payload_size, 0};
    size_t produced = 0;
    bool matched = false;

    while (input.offset < input.size) {
        const uint8_t token = input.data[input.offset++];
        size_t literals;
        if (!p2mr_lz4_read_length(&input, token >> 4, 0, decoded_size - produced, &literals) ||
            literals > input.size - input.offset) return false;

        for (size_t i = 0; i < literals; ++i) {
            p2mr_lz4_write_byte(history, &produced, input.data[input.offset++], consume, context);
        }
        if (input.offset == input.size) {
            if (produced != decoded_size || (matched && literals < 5)) return false;
            const size_t tail = produced % P2MR_LZ4_HISTORY_SIZE;
            if (tail) consume(context, history, tail);
            return true;
        }

        const size_t remaining = decoded_size - produced;
        if (remaining < 12 || input.size - input.offset < 2) return false;
        const size_t distance = input.data[input.offset] |
                                ((size_t)input.data[input.offset + 1] << 8);
        input.offset += 2;
        if (distance == 0 || distance > P2MR_LZ4_HISTORY_SIZE || distance > produced) return false;

        size_t match;
        if (!p2mr_lz4_read_length(&input, token & 15, 4, remaining - 5, &match)) return false;
        for (size_t i = 0; i < match; ++i) {
            const uint8_t byte = history[(produced - distance) % P2MR_LZ4_HISTORY_SIZE];
            p2mr_lz4_write_byte(history, &produced, byte, consume, context);
        }
        matched = true;
    }
    return false;
}

#endif
