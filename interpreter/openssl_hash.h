#ifndef REGISTER_SCRIPT_OPENSSL_HASH_H
#define REGISTER_SCRIPT_OPENSSL_HASH_H

#include "register_script.h"

#ifdef __cplusplus
extern "C" {
#endif

/* RsVerifier.digest and RsVerifier.chain implementations. No user context needed. */
bool rs_openssl_digest(void *user, RsHash algorithm, const RsSpan *parts,
                       size_t count, uint8_t *out);
bool rs_openssl_chain(void *user, const RsSpan *prefix, size_t count, RsSpan state,
                      unsigned start, unsigned end, unsigned counter_width, uint8_t *out);

#ifdef __cplusplus
}
#endif
#endif
