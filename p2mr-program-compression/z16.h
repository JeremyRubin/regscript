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

/* The host checks the P2MR control block and raw commitment first.
 * A raw miss for Tapscript (0xc0) fails without calling the decoder.
 * A body starts at CompactSize(D), after the selector.
 * Check the size and schedule prefix without decoding the blocks. The
 * caller checks the witness expansion limit before providing storage. */
bool z16_size(const uint8_t *body, size_t body_size, size_t *decoded_size);

/* Through 128 KiB, one implicit compressed block uses the entire
 * D-byte output as history. For either decoder buffers must be
 * disjoint. Discard all output on failure. */
bool z16_decode(Z16Workspace *work, const uint8_t *body, size_t body_size,
                uint8_t *output, size_t decoded_size);

/* A completed page is valid until the callback returns. It is provisional
 * until decoding and authentication succeed. No VM reads are checked here. */
typedef void (*Z16Page)(void *arg, size_t offset, const uint8_t *data, size_t length);

/* Above 128 KiB, a packed P2 schedule precedes blocks with a 16 KiB
 * window. Supply 64 consecutive 2 KiB slots and optionally observe
 * each completed page. */
bool z16_decode_p2(Z16Workspace *work, const uint8_t *body, size_t body_size,
                   uint8_t *slots, size_t decoded_size, Z16Page visit, void *arg);

/* Encoder only. Decode as above, recording for each page i the last
 * destination page that copies from i, or i if unused. Supply a separate
 * array of ceil(D / 2048) entries. A provisional tape recycling slot
 * i mod 64 for page i always retains the 16 KiB history. Merge these
 * lifetimes with execution reads before choosing the final tape. */
bool z16_plan(Z16Workspace *work, const uint8_t *body, size_t body_size,
              uint8_t *slots, size_t decoded_size, uint16_t *last_use);

#ifdef __cplusplus
}
#endif
#endif
