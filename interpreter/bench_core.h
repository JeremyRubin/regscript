#ifndef REGSCRIPT_BENCH_CORE_H
#define REGSCRIPT_BENCH_CORE_H
#include "register_script.h"

#ifdef __cplusplus
extern "C" {
#endif

const char *rs_core_sha256_init(void);
bool rs_core_digest(void *, const RsSpan *parts, size_t count, uint8_t *out);
bool rs_core_chain(void *, const RsSpan *prefix, size_t count, RsSpan state,
                   unsigned start, unsigned end, unsigned width, uint8_t *out);

#ifdef __cplusplus
}
#endif
#endif
