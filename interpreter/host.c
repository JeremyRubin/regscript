/* SPDX-License-Identifier: BSD-3-Clause */
#include "internal.h"

/* Only the host can distinguish a failed service from a completed check.
 * The kernel stops on either. Preserve the distinction through cleanup. */
typedef struct {
    const RsHost *host;
    bool failed;
} Call;

static bool verdict(Call *call, RsStatus status)
{
    if (status != RS_VALID && status != RS_INVALID) call->failed = true;
    return status == RS_VALID;
}

static bool completed(Call *call, bool success)
{
    if (!success) call->failed = true;
    return success;
}

static bool authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    Call *c = user;
    return verdict(c, c->host->authenticate(c->host->user, program, control, annex));
}

static bool sighash(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    Call *c = user;
    return verdict(c, c->host->sighash(c->host->user, flag, site, out));
}

#ifdef RS_EXTENSIONS
static bool transaction(void *user, unsigned field, uint64_t index, RsSpan *value)
{
    Call *c = user;
    if (!c->host->transaction) return verdict(c, RS_HOST_ERROR);
    if (!verdict(c, c->host->transaction(c->host->user, field, index, value))) return false;
    /* Only script fields have arbitrary length. Malformed service replies
     * are host failures. A well-formed script may exceed the register limit. */
    if (value->len && !value->data) return verdict(c, RS_HOST_ERROR);
    static const uint8_t width[] = {4, 4, 4, 4, 4, 1, 32, 36, 4, 8, 0, 8, 0};
    if (field == RS_TX_INPUT_PATH)
        return completed(c, value->len <= 4096 && value->len % 32 == 0);
    if (field >= sizeof(width) || (width[field] && value->len != width[field]))
        return verdict(c, RS_HOST_ERROR);
    return completed(c, field != RS_TX_HAS_ANNEX || value->data[0] <= 1);
}
#endif

static bool domain(void *user, RsSpan descriptor)
{
    Call *c = user;
    return verdict(c, c->host->domain(c->host->user, descriptor));
}

static bool digest(void *user, const RsSpan *parts, size_t count, uint8_t *out)
{
    Call *c = user;
    return completed(c, c->host->digest(c->host->user, parts, count, out));
}

static bool chain(void *user, const RsSpan *parts, size_t count, RsSpan state,
                  unsigned start, unsigned end, unsigned width, uint8_t *out)
{
    Call *c = user;
    return completed(c, c->host->chain(c->host->user, parts, count, state, start, end, width, out));
}

static bool schnorr(void *user, const RsCurve *curve, RsSpan pk, RsSpan sig, RsSpan msg, bool *valid)
{
    Call *c = user;
    return completed(c, c->host->schnorr(c->host->user, curve, pk, sig, msg, valid));
}

RsStatus rs_input_cost(size_t physical, RsSpan program, RsInputCost *out)
{
    if (!out || (program.len && !program.data)) return RS_HOST_ERROR;
    if (physical > RS_MAX_WITNESS - 164u) return RS_INVALID;
    const RsComputeInput input = {physical, &program};
    uint32_t available = RS_BLOCK_COMPUTE_LIMIT, ticks;
    if (!rs_reserve_transaction(&available, &input, 1, &ticks)) return RS_INVALID;
    uint32_t base = 164u + (uint32_t)physical;
    uint32_t allowance = ticks / RS_TICKS_PER_CU;
    *out = (RsInputCost){ticks, allowance > base ? allowance - base : 0};
    return RS_VALID;
}

RsStatus rs_verify_spend(RsWorkspace *w, const RsHost *host, const RsSpan *items, size_t count,
                         const RsSpan *decoded, RsResult *result)
{
    if (result) *result = (RsResult){0};
    if (w) w->error = RS_WORKSPACE_OK;
    if (!w || !host || !items || !host->authenticate || !host->sighash ||
        !host->digest || !host->domain || !host->schnorr) return RS_HOST_ERROR;
    if (count != 3 && count != 4) return RS_INVALID;
    size_t physical = 1;
    for (size_t i = 0; i < count; ++i) {
        size_t n = items[i].len;
        if (n && !items[i].data) return RS_HOST_ERROR;
        if (n > RS_MAX_WITNESS) return RS_INVALID;
        physical += n + (n < 253 ? 1u : n <= UINT16_MAX ? 3u : 5u);
    }
    RsSpan program = decoded ? *decoded : items[1];
    RsInputCost cost;
    RsStatus status = rs_input_cost(physical, program, &cost);
    if (status != RS_VALID) return status;
    Call call = {host, false};
    RsVerifier v = {.user = &call, .version = host->version, .lock_time = host->lock_time,
        .sequence = host->sequence, .authenticate = authenticate, .sighash = sighash,
        .domain = domain, .digest = digest, .chain = host->chain ? chain : NULL, .schnorr = schnorr};
#ifdef RS_EXTENSIONS
    v.transaction = transaction;
#endif
    RsPageReads reads;
    if (decoded) {
        if (!items[1].len || items[1].data[0] != 4) return RS_INVALID;
        if (program.len > 64u * 2048u) {
            if (!rs_page_reads_init(&reads, items[1], program.len)) return RS_INVALID;
            v.pages = &reads;
        }
    }
    RsSpan input[4] = {items[0], program, items[2]};
    if (count == 4) input[3] = items[3];
    bool ok = rs_verify_pooled(w, &v, input, count, items[1].len, &cost.ticks, result);
    if (call.failed || rs_workspace_error(w) != RS_WORKSPACE_OK) return RS_HOST_ERROR;
    return ok ? RS_VALID : RS_INVALID;
}
