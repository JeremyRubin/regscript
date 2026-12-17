/* P2MR authentication and signature hashing for one parsed input.
 * Transaction integer fields use the little-endian host ABI. */
#ifndef REGSCRIPT_ONE_INPUT_HOST_H
#define REGSCRIPT_ONE_INPUT_HOST_H
#include "register_script.h"
#include "sha256.h"
#include <string.h>

#define SPAN(bytes) ((RsSpan){(bytes), sizeof(bytes)})
enum { STREAM, PROGRAM, CONTROL, ANNEX, OUTPOINT, AMOUNT, SPENT_SCRIPT, FIRST_OUTPUT, OTHER_OUTPUTS, FIELDS };
enum { REJECTED, ACCEPTED, COMMITMENT_MISMATCH, HOST_ERROR };
typedef struct {
    RsSpan fields[FIELDS];
    RsSpan path; /* Borrowed siblings from the authenticated control block. */
    uint32_t version, lock_time, sequence;
    unsigned error;
    bool synthetic;
    uint8_t leaf[32], script[34], aggregates[5][32], single_output[32], annex[32];
} Tx;

static RsSpan compact(size_t n, uint8_t out[5])
{
    if (n < 253) { out[0] = (uint8_t)n; return (RsSpan){out, 1}; }
    unsigned width = n <= UINT16_MAX ? 2 : 4;
    out[0] = width == 2 ? 253 : 254;
    for (unsigned i = 0; i < width; ++i) out[1 + i] = (uint8_t)(n >> (8 * i));
    return (RsSpan){out, width + 1};
}

static void tagged(const char *tag, size_t tag_len, const RsSpan *parts, size_t count, uint8_t out[32])
{
    uint8_t prefix[32];
    RsSpan name = {(const uint8_t *)tag, tag_len};
    sha256_segments(&name, 1, prefix);
    /* At most 18 one-input SigMsg fields, plus the two tag hashes. */
    RsSpan message[22] = {SPAN(prefix), SPAN(prefix)};
    memcpy(message + 2, parts, count * sizeof(*parts));
    sha256_segments(message, count + 2, out);
}

static void fold_path(const uint8_t leaf[32], RsSpan siblings, uint8_t root[32])
{
    /* SHA256("TapBranch"). Each pair costs exactly three SHA256 blocks. */
    static const uint8_t tag_hash[32] = {
        0x19,0x41,0xa1,0xf2,0xe5,0x6e,0xb9,0x5f,0xa2,0xa9,0xf1,0x94,0xbe,0x5c,0x01,0xf7,
        0x21,0x6f,0x33,0xed,0x82,0xb0,0x91,0x46,0x34,0x90,0xd0,0x5b,0xf5,0x16,0xa0,0x15
    };
    memcpy(root, leaf, 32);
    for (size_t i = 0; i < siblings.len; i += 32) {
        RsSpan sibling = {siblings.data + i, 32}, self = {root, 32};
        bool first = memcmp(self.data, sibling.data, 32) <= 0;
        RsSpan parts[] = {SPAN(tag_hash), SPAN(tag_hash), first ? self : sibling, first ? sibling : self};
        sha256_segments(parts, 4, root);
    }
}

static bool authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    Tx *tx = user;
    uint8_t version = control.data[0] & 0xfe, size[5], root[32];
    RsSpan leaf_parts[] = {{&version, 1}, compact(program.len, size), program};
    tagged("TapLeaf", 7, leaf_parts, 3, tx->leaf);
    RsSpan path = {control.data + 1, control.len - 1};
    fold_path(tx->leaf, path, root);
    tx->script[0] = 0x52;
    tx->script[1] = 32;
    memcpy(tx->script + 2, root, 32);
    if (!tx->synthetic && memcmp(tx->fields[SPENT_SCRIPT].data, tx->script, sizeof(tx->script))) {
        tx->error = COMMITMENT_MISMATCH;
        return false;
    }
    tx->path = path;
    uint8_t script_size = sizeof(tx->script);
    RsSpan script_parts[] = {{&script_size, 1}, SPAN(tx->script)};
    sha256_segments(&tx->fields[OUTPOINT], 1, tx->aggregates[0]);
    sha256_segments(&tx->fields[AMOUNT], 1, tx->aggregates[1]);
    sha256_segments(script_parts, 2, tx->aggregates[2]);
    /* The WebAssembly memory ABI is little-endian. */
    RsSpan sequence = {(const uint8_t *)&tx->sequence, 4};
    sha256_segments(&sequence, 1, tx->aggregates[3]);
    sha256_segments(&tx->fields[FIRST_OUTPUT], 2, tx->aggregates[4]);
    if (tx->fields[OTHER_OUTPUTS].len)
        sha256_segments(&tx->fields[FIRST_OUTPUT], 1, tx->single_output);
    if (annex.len) {
        RsSpan parts[] = {compact(annex.len, size), annex};
        sha256_segments(parts, 2, tx->annex);
    }
    return true;
}

static void signature_hash(Tx *tx, uint8_t flag, uint32_t site, RsSpan commitment,
                           const char *tag, size_t tag_len, uint8_t out[32])
{
    const uint8_t base = flag & 3, zero = 0, script_size = sizeof(tx->script);
    uint8_t spend_type = 2 + (tx->fields[ANNEX].len != 0);
    const uint32_t input_index = 0;
    RsSpan parts[20] = {{&zero, 1}, {&flag, 1},
        {(const uint8_t *)&tx->version, 4}, {(const uint8_t *)&tx->lock_time, 4}};
    size_t n = 4;
    if (!(flag & 0x80)) {
        for (size_t i = 0; i < 4; ++i) parts[n++] = SPAN(tx->aggregates[i]);
    }
    if (base != 2 && base != 3) parts[n++] = SPAN(tx->aggregates[4]);
    parts[n++] = (RsSpan){&spend_type, 1};
    if (flag & 0x80) {
        parts[n++] = tx->fields[OUTPOINT];
        parts[n++] = tx->fields[AMOUNT];
        parts[n++] = (RsSpan){&script_size, 1};
        parts[n++] = SPAN(tx->script);
        parts[n++] = (RsSpan){(const uint8_t *)&tx->sequence, 4};
    } else {
        parts[n++] = (RsSpan){(const uint8_t *)&input_index, 4};
    }
    if (tx->fields[ANNEX].len) parts[n++] = SPAN(tx->annex);
    if (base == 3) {
        const uint8_t *single = tx->fields[OTHER_OUTPUTS].len ? tx->single_output : tx->aggregates[4];
        parts[n++] = (RsSpan){single, 32};
    }
    parts[n++] = commitment;
    parts[n++] = (RsSpan){&zero, 1};
    parts[n++] = (RsSpan){(const uint8_t *)&site, 4};
    tagged(tag, tag_len, parts, n, out);
}

static bool sighash(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    Tx *tx = user;
    signature_hash(tx, flag, site, SPAN(tx->leaf), "TapSighash", 10, out);
    return true;
}

static bool tx_ancestor_sighash(void *user, uint8_t depth, uint32_t site, uint8_t out[32])
{
    Tx *tx = user;
    size_t size = 32u * depth;
    if (!depth || size > tx->path.len) return false;
    uint8_t ancestor[32];
    fold_path(tx->leaf, (RsSpan){tx->path.data, size}, ancestor);
    static const char tag[] = "RegScript/AncestorSighash";
    signature_hash(tx, 0, site, SPAN(ancestor), tag, sizeof(tag) - 1, out);
    return true;
}

#endif
