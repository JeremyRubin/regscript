// SPDX-License-Identifier: BSD-3-Clause
#ifndef REGSCRIPT_STARK_TRANSPORT_CODEC_H
#define REGSCRIPT_STARK_TRANSPORT_CODEC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum {
    RS_TRANSPORT_MAX_OUTPUT = 4000000,
    RS_TRANSPORT_MAX_RULES = 16384,
    RS_TRANSPORT_MAX_HEIGHT = 48,
};

struct rs_transport_bits {
    const uint8_t *data;
    size_t remaining;
    uint32_t buffer;
    unsigned available;
};

static inline bool rs_transport_read(struct rs_transport_bits *bits, unsigned width,
                                     uint32_t *value)
{
    while (bits->available < width) {
        if (!bits->remaining) return false;
        bits->buffer = (bits->buffer << 8) | *bits->data++;
        --bits->remaining;
        bits->available += 8;
    }
    bits->available -= width;
    *value = (bits->buffer >> bits->available) & ((1U << width) - 1);
    return true;
}

// Input and output must be disjoint. Discard the output on failure.
// Each completed rule names its first contiguous occurrence in the output.
// Its whole extent precedes every reference, so one memcpy suffices.
static inline bool rs_transport_decode(const uint8_t *payload, size_t payload_len,
                                       uint8_t *out, size_t out_len)
{
    struct extent { uint32_t start, length; };
    struct pending { uint32_t start; unsigned left_height; };
    struct extent rules[RS_TRANSPORT_MAX_RULES];
    uint8_t heights[RS_TRANSPORT_MAX_RULES];
    struct pending pending[RS_TRANSPORT_MAX_HEIGHT];
    struct rs_transport_bits bits = {payload, payload_len, 0, 0};
    unsigned count = 0, width = 0, depth = 0;
    size_t pos = 0;
    if (!payload || !out || !out_len || out_len > RS_TRANSPORT_MAX_OUTPUT) return false;
    while (pos < out_len) {
        uint32_t tag, value;
        unsigned height = 0;
        if (!rs_transport_read(&bits, 1, &tag)) return false;
        if (tag == 0) {
            if (!rs_transport_read(&bits, width, &value) || value >= count) return false;
            const struct extent rule = rules[value];
            if (rule.length > out_len - pos) return false;
            memcpy(out + pos, out + rule.start, rule.length);
            pos += rule.length;
            height = heights[value];
        } else {
            if (!rs_transport_read(&bits, 1, &tag)) return false;
            if (tag == 1) {
                if (depth == RS_TRANSPORT_MAX_HEIGHT ||
                    count + depth == RS_TRANSPORT_MAX_RULES) return false;
                pending[depth].start = (uint32_t)pos;
                pending[depth++].left_height = RS_TRANSPORT_MAX_HEIGHT + 1;
                continue;
            }
            if (!rs_transport_read(&bits, 8, &value)) return false;
            out[pos++] = (uint8_t)value;
        }
        while (depth) {
            struct pending *parent = &pending[depth - 1];
            if (parent->left_height > RS_TRANSPORT_MAX_HEIGHT) {
                parent->left_height = height;
                break;
            }
            if (height < parent->left_height) height = parent->left_height;
            if (++height > RS_TRANSPORT_MAX_HEIGHT) return false;
            rules[count].start = parent->start;
            rules[count].length = (uint32_t)pos - parent->start;
            heights[count] = (uint8_t)height;
            if (count == (1U << width)) ++width;
            ++count;
            --depth;
        }
    }
    return !depth && !bits.remaining && (bits.buffer & ((1U << bits.available) - 1)) == 0;
}

#endif
