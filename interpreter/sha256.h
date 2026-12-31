#ifndef REGSCRIPT_SHA256_H
#define REGSCRIPT_SHA256_H
#include "register_script.h"
void sha256_segments(const RsSpan *parts, size_t count, uint8_t out[32]);
#ifdef RS_EXTENSIONS
/* FRAMED uses the same unsigned big-endian byte count as SIZE. */
static inline void rs_frame_length(uint8_t out[8], uint64_t len)
{
    for (unsigned j = 0; j < 8; ++j) out[7 - j] = (uint8_t)(len >> (8 * j));
}

/* Return the encoded state or digest length, or zero for invalid framing. */
size_t rs_sha256_resume(RsSpan saved, const RsSpan *parts, size_t count,
                        bool finish, bool framed, uint8_t out[103]);
#endif
#endif
