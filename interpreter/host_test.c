/* SPDX-License-Identifier: BSD-3-Clause */
#include "register_script.h"
#include <assert.h>
#include <string.h>

#define SPAN(a) ((RsSpan){a, sizeof(a)})

typedef struct {
    RsStatus auth, hash;
    bool available, valid;
} Services;

static RsStatus authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    (void)program; (void)control; (void)annex;
    return ((Services *)user)->auth;
}

static RsStatus sighash(void *user, uint8_t flag, uint32_t site, uint8_t *out)
{
    (void)flag; (void)site;
    memset(out, 0, 32);
    return ((Services *)user)->hash;
}

static RsStatus domain(void *user, RsSpan descriptor)
{
    (void)user; (void)descriptor;
    return RS_INVALID;
}

static bool digest(void *user, const RsSpan *parts, size_t count, uint8_t *out)
{
    (void)parts; (void)count;
    memset(out, 0, 32);
    return ((Services *)user)->available;
}

static bool schnorr(void *user, const RsCurve *curve, RsSpan pk, RsSpan sig, RsSpan msg, bool *valid)
{
    (void)curve; (void)pk; (void)sig; (void)msg;
    Services *s = user;
    if (!s->available) return false;
    *valid = s->valid;
    return true;
}

static RsStatus verify(RsWorkspace *w, const RsHost *host, RsSpan program)
{
    const uint8_t control[] = {0xdb};
    const RsSpan items[] = {{0}, program, SPAN(control)};
    RsResult r = {1, 2, 3, 4, 5};
    RsStatus status = rs_verify_spend(w, host, items, 3, NULL, &r);
    if (status != RS_VALID)
        assert(!r.spent && !r.remaining && !r.dispatches && !r.hash_calls && !r.hash_blocks);
    return status;
}

int main(void)
{
    const uint8_t raw[] = {0}, declared[] = {0x80, 0xe8, 7}, zero[] = {0x80, 0};
    RsInputCost cost;
    assert(rs_input_cost(6, SPAN(raw), &cost) == RS_VALID);
    assert(cost.ticks == 4 * 170 && cost.extra_weight == 0);
    assert(rs_input_cost(8, SPAN(declared), &cost) == RS_VALID);
    assert(cost.ticks == 4000 && cost.extra_weight == 828);
    assert(rs_input_cost(900, SPAN(declared), &cost) == RS_VALID);
    assert(cost.ticks == 4000 && cost.extra_weight == 0);
    assert(rs_input_cost(7, SPAN(zero), &cost) == RS_VALID && !cost.ticks);
    assert(rs_input_cost(4000000 - 163, SPAN(declared), &cost) == RS_INVALID);

    RsWorkspace *w = rs_workspace_create_memory(0);
    assert(w);
    Services s = {RS_VALID, RS_VALID, true, false};
    RsHost host = {.user = &s, .authenticate = authenticate, .sighash = sighash,
                   .domain = domain, .digest = digest, .schnorr = schnorr};
    const uint8_t marker[] = {0, 0x5a, 0};
    assert(verify(w, &host, SPAN(marker)) == RS_VALID);
    assert(verify(w, &host, SPAN(zero)) == RS_INVALID);
    host.digest = NULL;
    assert(verify(w, &host, SPAN(marker)) == RS_HOST_ERROR);
    host.digest = digest;
    s.auth = RS_INVALID;
    assert(verify(w, &host, SPAN(marker)) == RS_INVALID);
    s.auth = RS_HOST_ERROR;
    assert(verify(w, &host, SPAN(marker)) == RS_HOST_ERROR);
    s.auth = RS_VALID;

    const uint8_t version[] = {0, 0xd0, 0x40 + RS_TX_VERSION};
    assert(rs_scan_program(w, SPAN(version)) == RS_SCAN_COMPLETE);
    assert(verify(w, &host, SPAN(version)) == RS_HOST_ERROR);

    const uint8_t hash[] = {0, 0x10, 0x3f, 0x2c}, tx[] = {0, 0xd0, 0};
    assert(verify(w, &host, SPAN(hash)) == RS_VALID);
    s.available = false;
    assert(verify(w, &host, SPAN(hash)) == RS_HOST_ERROR);
    s.hash = RS_INVALID;
    assert(verify(w, &host, SPAN(tx)) == RS_INVALID);
    s.hash = RS_HOST_ERROR;
    assert(verify(w, &host, SPAN(tx)) == RS_HOST_ERROR);
    s.hash = RS_VALID;

    uint8_t check[] = {0, 0x55, 0, 0, 0xbe, 0x24, 0x2c, 0x2e, 0x2c};
    assert(verify(w, &host, SPAN(check)) == RS_HOST_ERROR);
    s.available = true;
    assert(verify(w, &host, SPAN(check)) == RS_VALID);
    check[4] = 0xbf;
    assert(verify(w, &host, SPAN(check)) == RS_INVALID);
    s.valid = true;
    assert(verify(w, &host, SPAN(check)) == RS_VALID);
    rs_workspace_destroy(w);
}
