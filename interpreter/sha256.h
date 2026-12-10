#ifndef REGSCRIPT_SHA256_H
#define REGSCRIPT_SHA256_H
#include "register_script.h"
void sha256_segments(const RsSpan *parts, size_t count, uint8_t out[32]);
#endif
