/* SPDX-License-Identifier: BSD-3-Clause */
#ifndef REG_SCRIPT_Z16_H
#define REG_SCRIPT_Z16_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Scratch for exactly one decoder. No initialization or teardown. */
typedef struct {
    uint16_t base;
    uint8_t symbol, bits;
} Z16Entry;

typedef struct {
    Z16Entry lengths[512], offsets[256], matches[512];
    uint16_t huffman[2048];
} Z16Workspace;

/* Study only. One Zstd frame, declared size, window <= 16 KiB.
 * The caller checks the witness expansion limit before providing storage.
 * Buffers must be disjoint. Discard all output on failure. */
bool z16_decode(Z16Workspace *work, const uint8_t *frame, size_t frame_size,
                uint8_t *output, size_t decoded_size);

/* A completed page is valid until the callback returns. It is provisional
 * until decoding and authentication succeed. No VM reads are checked here. */
typedef void (*Z16Page)(void *arg, size_t offset, const uint8_t *data, size_t length);

/* For programs over 128 KiB. Supply 64 consecutive 2 KiB slots, the packed
 * P2 schedule, and an optional observer. Only the last page may be short. */
bool z16_decode_p2(Z16Workspace *work, const uint8_t *frame, size_t frame_size,
                   uint8_t *slots, size_t decoded_size, const uint8_t *tape,
                   size_t tape_size, Z16Page visit, void *arg);

#ifdef __cplusplus
}
#endif
#endif
