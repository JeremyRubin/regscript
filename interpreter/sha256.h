#ifndef REGSCRIPT_SHA256_H
#define REGSCRIPT_SHA256_H
#include "register_script.h"
void sha256_segments(const RsSpan *parts, size_t count, uint8_t out[32]);
#ifdef RS_EXTENSIONS
/* Return the encoded state or digest length, or zero for invalid framing. */
size_t rs_sha256_resume(RsSpan saved, const RsSpan *parts, size_t count,
                        bool finish, uint8_t out[103]);
#endif
#endif
