/* Browser host for one-input P2MR transactions. */
#include "internal.h"
#include "one_input_host.h"

enum { MAX_INPUT = 4100000 };
static uint8_t input[MAX_INPUT];
static uint32_t lengths[FIELDS];
static RsResult result;
static RsWorkspace *workspace;

uint8_t *play_input(void) { return input; }
uint32_t *play_lengths(void) { return lengths; }
const RsResult *play_result(void) { return &result; }

__attribute__((import_module("crypto"), import_name("registered_schnorr")))
extern int registered_schnorr(int id, unsigned width, const uint8_t *pk,
                             const uint8_t *signature, const uint8_t *message);

__attribute__((import_module("crypto"), import_name("explicit_domain")))
extern int explicit_domain(const uint8_t *descriptor, size_t length);
__attribute__((import_module("crypto"), import_name("explicit_schnorr")))
extern int explicit_schnorr(const uint8_t *descriptor, unsigned width, const uint8_t *pk,
                            const uint8_t *signature, const uint8_t *message);

static bool digest(void *user, const RsSpan *parts, size_t count, uint8_t *out)
{
    (void)user;
    sha256_segments(parts, count, out);
    return true;
}

static RsStatus commitment(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    return authenticate(user, program, control, annex) ? RS_VALID : RS_INVALID;
}

/* Each serialized output uses at least eight amount bytes and a length
 * byte. Index once per replay so TXGET in a loop never scans a prefix. */
static uint32_t output_offsets[MAX_INPUT / 9], output_count;

static bool index_outputs(const Tx *tx)
{
    RsSpan first = tx->fields[FIRST_OUTPUT];
    Reader r = {.bytes = {first.data, first.len + tx->fields[OTHER_OUTPUTS].len}};
    output_count = 0;
    while (r.pos < r.bytes.len) {
        size_t start = r.pos;
        uint64_t size;
        if (!rs_take(&r, 8, NULL) || !rs_compact(&r, &size) || size > r.bytes.len - r.pos)
            return false;
        r.pos += (size_t)size;
        if (!output_count && r.pos != first.len) return false;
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
    /* WebAssembly stores the uint32_t fields in wire order. */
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
    case RS_TX_INPUT_AMOUNT: *value = tx->fields[AMOUNT]; break;
    case RS_TX_INPUT_SCRIPT: *value = SPAN(tx->script); break;
    case RS_TX_INPUT_PATH:
        *value = (RsSpan){tx->fields[CONTROL].data + 1, tx->fields[CONTROL].len - 1};
        break;
    default: return RS_INVALID;
    }
    return RS_VALID;
}

static RsStatus transaction_digest(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    return sighash(user, flag, site, out) ? RS_VALID : RS_HOST_ERROR;
}

static RsStatus domain(void *user, RsSpan descriptor)
{
    (void)user;
    return explicit_domain(descriptor.data, descriptor.len) ? RS_VALID : RS_INVALID;
}

static bool schnorr(void *user, const RsCurve *c, RsSpan pk, RsSpan sig, RsSpan msg, bool *valid)
{
    (void)user;
    if (c->id < 0)
        *valid = explicit_schnorr(c->descriptor.data, c->width, pk.data, sig.data, msg.data) != 0;
    else
        *valid = registered_schnorr(c->id, c->width, pk.data, sig.data, msg.data) != 0;
    return true;
}

void play_debug_start(int32_t stop, const uint8_t *program);

static unsigned verify(uint32_t version, uint32_t lock_time, uint32_t sequence, bool synthetic,
                       int32_t stop)
{
    Tx tx = {.synthetic = synthetic, .version = version, .lock_time = lock_time, .sequence = sequence};
    play_debug_start(stop, input + (lengths[STREAM] <= MAX_INPUT ? lengths[STREAM] : 0));
    size_t used = 0;
    for (size_t i = 0; i < FIELDS; ++i) {
        if (lengths[i] > MAX_INPUT - used) return HOST_ERROR;
        tx.fields[i] = (RsSpan){input + used, lengths[i]};
        used += lengths[i];
    }
    if (lengths[OUTPOINT] != 36 || lengths[AMOUNT] != 8 ||
        lengths[SPENT_SCRIPT] != (synthetic ? 0u : 34u) || !index_outputs(&tx)) return HOST_ERROR;
    if (!workspace) workspace = rs_workspace_create_memory(RS_STACK_LIMIT);
    if (!workspace) return HOST_ERROR;
    const RsHost verifier = {.user = &tx, .version = version, .lock_time = lock_time,
        .sequence = sequence, .authenticate = commitment, .sighash = transaction_digest, .digest = digest,
        .domain = domain, .schnorr = schnorr, .transaction = transaction_field};
    RsStatus status = rs_verify_spend(workspace, &verifier, tx.fields, lengths[ANNEX] ? 4 : 3,
                                      NULL, &result);
    if (status == RS_HOST_ERROR) return HOST_ERROR;
    if (status == RS_VALID) return ACCEPTED;
    return tx.error ? tx.error : REJECTED;
}

unsigned play_run(uint32_t version, uint32_t lock_time, uint32_t sequence, bool synthetic)
{
    return verify(version, lock_time, sequence, synthetic, -1);
}

unsigned play_debug(uint32_t version, uint32_t lock_time, uint32_t sequence, bool synthetic,
                    int32_t stop)
{
    return verify(version, lock_time, sequence, synthetic, stop);
}
