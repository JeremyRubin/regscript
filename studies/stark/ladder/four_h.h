/* SPDX-License-Identifier: BSD-3-Clause */
#ifndef P2MR_FOUR_H_H
#define P2MR_FOUR_H_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Call after direct TapLeaf authentication misses. physical_size is the full
 * serialized witness size of this input, including the supplied program item. */
bool p2mr_4h_size(const uint8_t *item, size_t item_size, size_t physical_size,
                  size_t *decoded_size);

/* Exclusive buffers; output has the exact checked size and may be null for D=0.
 * Discard any output on false. The caller authenticates output before execution. */
bool p2mr_4h_decode(const uint8_t *item, size_t item_size, size_t physical_size,
                    uint8_t *output, size_t output_size);

#ifdef __cplusplus
}
#endif
#endif
