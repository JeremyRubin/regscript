/* P2MR authentication and signature hashing for one parsed input.
 * Transaction integer fields use the little-endian host ABI. */
#ifndef REGSCRIPT_ONE_INPUT_HOST_H
#define REGSCRIPT_ONE_INPUT_HOST_H
#include "internal.h"
#include "sha256.h"
#include <string.h>

#define SPAN(bytes) ((RsSpan){(bytes), sizeof(bytes)})
enum { STREAM, PROGRAM, CONTROL, ANNEX, OUTPOINT, AMOUNT, SPENT_SCRIPT, FIRST_OUTPUT, OTHER_OUTPUTS, FIELDS };
enum { REJECTED, ACCEPTED, COMMITMENT_MISMATCH, HOST_ERROR };
typedef struct {
    RsSpan fields[FIELDS];
    uint64_t fee;
    uint32_t version, lock_time, sequence;
    unsigned error;
    bool synthetic;
    uint8_t leaf[32], script[34], aggregates[5][32], single_output[32], annex[32];
} Tx;

enum { MAX_INPUT = 4100000 };
/* Each serialized output uses at least eight amount bytes and a length
 * byte. Index once per replay so TXGET in a loop never scans a prefix. */
static uint32_t output_offsets[MAX_INPUT / 9], output_count;

/* Both hosts supply a contiguous output list. Split off the first
 * output for SIGHASH_SINGLE and subtract each amount from the sole
 * input while indexing. This checks the sum without wrapping. */
static bool index_outputs(Tx *tx)
{
    RsSpan first = tx->fields[FIRST_OUTPUT];
    if (first.len > MAX_INPUT || tx->fields[OTHER_OUTPUTS].len > MAX_INPUT - first.len) return false;
    Reader r = {.bytes = {first.data, first.len + tx->fields[OTHER_OUTPUTS].len}};
    memcpy(&tx->fee, tx->fields[AMOUNT].data, sizeof(tx->fee));
    output_count = 0;
    while (r.pos < r.bytes.len) {
        size_t start = r.pos;
        uint64_t amount, size;
        if (!rs_take(&r, 8, NULL) || !rs_compact(&r, &size) || size > r.bytes.len - r.pos)
            return false;
        memcpy(&amount, r.bytes.data + start, sizeof(amount));
        if (amount > tx->fee) return false;
        tx->fee -= amount;
        r.pos += (size_t)size;
        if (!output_count) {
            tx->fields[FIRST_OUTPUT].len = r.pos;
            tx->fields[OTHER_OUTPUTS] = (RsSpan){first.data + r.pos, r.bytes.len - r.pos};
        }
        output_offsets[output_count++] = (uint32_t)start;
    }
    return output_count > 0;
}

static RsStatus transaction_field(void *user, unsigned field, uint64_t index, RsSpan *value)
{
    const Tx *tx = user;
    static const uint32_t zero = 0, one = 1;
    if (field == RS_TX_OUTPUT_AMOUNT || field == RS_TX_OUTPUT_SCRIPT) {
        if (index >= output_count) return RS_INVALID;
        RsSpan first = tx->fields[FIRST_OUTPUT];
        Reader r = {.bytes = {first.data, first.len + tx->fields[OTHER_OUTPUTS].len}, .pos = output_offsets[index]};
        if (!rs_take(&r, 8, value)) return RS_HOST_ERROR;
        if (field == RS_TX_OUTPUT_SCRIPT) {
            uint64_t size;
            if (!rs_compact(&r, &size) || !rs_take(&r, (size_t)size, value)) return RS_HOST_ERROR;
        }
        return RS_VALID;
    }
    if (index) return RS_INVALID;
    /* Both hosts use a little-endian ABI. */
    switch (field) {
    case RS_TX_VERSION: *value = (RsSpan){(const uint8_t *)&tx->version, 4}; break;
    case RS_TX_LOCKTIME: *value = (RsSpan){(const uint8_t *)&tx->lock_time, 4}; break;
    case RS_TX_INPUT_COUNT: *value = (RsSpan){(const uint8_t *)&one, 4}; break;
    case RS_TX_OUTPUT_COUNT: *value = (RsSpan){(const uint8_t *)&output_count, 4}; break;
    case RS_TX_INPUT_INDEX: *value = (RsSpan){(const uint8_t *)&zero, 4}; break;
    case RS_TX_HAS_ANNEX: *value = (RsSpan){(const uint8_t *)(tx->fields[ANNEX].len ? &one : &zero), 1}; break;
    case RS_TX_INPUT_LEAFHASH: *value = SPAN(tx->leaf); break;
    case RS_TX_INPUT_PREVOUT: *value = tx->fields[OUTPOINT]; break;
    case RS_TX_INPUT_SEQUENCE: *value = (RsSpan){(const uint8_t *)&tx->sequence, 4}; break;
    case RS_TX_INPUT_AMOUNT:
    case RS_TX_SPENDING_TOTAL: *value = tx->fields[AMOUNT]; break;
    case RS_TX_FEE: *value = (RsSpan){(const uint8_t *)&tx->fee, 8}; break;
    case RS_TX_INPUT_SCRIPT: *value = SPAN(tx->script); break;
    case RS_TX_INPUT_PATH:
        *value = (RsSpan){tx->fields[CONTROL].data + 1, tx->fields[CONTROL].len - 1};
        break;
    default: return RS_INVALID;
    }
    return RS_VALID;
}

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

static bool authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    Tx *tx = user;
    uint8_t version = control.data[0] & 0xfe, size[5], root[32];
    RsSpan leaf_parts[] = {{&version, 1}, compact(program.len, size), program};
    tagged("TapLeaf", 7, leaf_parts, 3, tx->leaf);
    memcpy(root, tx->leaf, 32);
    for (size_t i = 1; i < control.len; i += 32) {
        RsSpan sibling = {control.data + i, 32}, self = SPAN(root);
        bool first = memcmp(self.data, sibling.data, 32) <= 0;
        RsSpan pair[] = {first ? self : sibling, first ? sibling : self};
        tagged("TapBranch", 9, pair, 2, root);
    }
    tx->script[0] = 0x52;
    tx->script[1] = 32;
    memcpy(tx->script + 2, root, 32);
    if (!tx->synthetic && memcmp(tx->fields[SPENT_SCRIPT].data, tx->script, sizeof(tx->script))) {
        tx->error = COMMITMENT_MISMATCH;
        return false;
    }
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

static bool sighash(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    Tx *tx = user;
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
    parts[n++] = SPAN(tx->leaf);
    parts[n++] = (RsSpan){&zero, 1};
    parts[n++] = (RsSpan){(const uint8_t *)&site, 4};
    tagged("TapSighash", 10, parts, n, out);
    return true;
}

#endif
