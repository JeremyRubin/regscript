// Benchmark adapter based on src/script/regscript.cpp in the P2MR integration.
// Copyright (c) 2026-present The Bitcoin Core developers
// Distributed under the MIT software license. See vendor/bitcoin-core/COPYING.
#include "bench_core.h"
extern "C" {
#include "sha256.h"
}

#include <crypto/sha256.h>
#include <algorithm>
#include <cassert>
#include <span>

const char *rs_core_sha256_init()
{
    static const auto implementation = SHA256AutoDetect();
    return implementation.c_str();
}

static CSHA256 HashPrefix(const RsSpan* parts, size_t count)
{
    CSHA256 hash;
    for (const auto& part : std::span{parts, count}) {
        if (part.len) hash.Write(part.data, part.len);
    }
    return hash;
}

// The one-input host and explicit curves also use this entry point.
void sha256_segments(const RsSpan* parts, size_t count, uint8_t out[32])
{
    HashPrefix(parts, count).Finalize(out);
}

bool rs_core_digest(void*, const RsSpan* parts, size_t count, uint8_t* out)
{
    sha256_segments(parts, count, out);
    return true;
}

bool rs_core_chain(void*, const RsSpan* parts, size_t count, RsSpan state,
                   unsigned start, unsigned end, unsigned width, uint8_t* out)
{
    assert(width >= 1 && width <= 8 && state.len <= 32 && end <= 255);
    const auto prefix{HashPrefix(parts, count)};
    uint8_t counter[8]{}, digest[32];
    std::copy_n(state.data, state.len, digest);
    for (unsigned i = start; i < end; ++i) {
        counter[width - 1] = i;
        CSHA256{prefix}.Write(counter, width).Write(digest, state.len).Finalize(digest);
    }
    std::copy_n(digest, state.len, out);
    return true;
}
