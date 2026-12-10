#ifndef REGSCRIPT_LOOKBACK_H
#define REGSCRIPT_LOOKBACK_H

#include "lz4.h"

enum { RS_REGISTER_LEAF = 0xe8, RS_OP_DECOMPRESS = 0xf4 };

typedef struct {
    uint32_t work, decoded_bytes, decodes;
} RsLookbackStats;

/* Like rs_verify, with a caller-owned cache for one decoded frame.
 * The workspace, cache and authenticated input spans are disjoint. */
bool rs_verify_lookback(RsWorkspace *workspace, const RsVerifier *verifier, const RsSpan *items,
                        size_t count, RsResult *result, uint8_t *cache, size_t capacity,
                        RsLookbackStats *stats);

#endif
