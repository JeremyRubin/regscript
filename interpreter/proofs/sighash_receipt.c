#include "../register_script.h"
#include "sighash_receipt.h"
#include <assert.h>
#include <string.h>

extern uint8_t nondet_byte(void);
extern bool nondet_bool(void);
extern uint8_t regscript_sighash_slot(uint8_t);

typedef struct {
    RsSpan program;
    uint8_t flag;
    uint32_t position;
    const uint8_t *digest;
    bool host_ok;
    unsigned authentications, requests;
} Host;

static bool authenticate(void *user, RsSpan leaf, RsSpan path, RsSpan annex)
{
    Host *h = user;
    assert(leaf.data == h->program.data && leaf.len == h->program.len);
    assert(path.data == control && path.len == sizeof(control));
    assert(!annex.len && !h->authentications && !h->requests);
    ++h->authentications;
    return true;
}

static bool sighash(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    Host *h = user;
    assert(h->authentications == 1 && !h->requests);
    assert(flag == h->flag && site == h->position);
    ++h->requests;
    if (!h->host_ok) return false;
    memcpy(out, h->digest, 32);
    return true;
}

int main(void)
{
    uint8_t flag = nondet_byte();
    /* Direct initialization leaves the opcode and length bytes visible to
       symbolic execution. Each expansion samples eight independent bytes. */
#define LITERAL8 nondet_byte(), nondet_byte(), nondet_byte(), nondet_byte(), \
                 nondet_byte(), nondet_byte(), nondet_byte(), nondet_byte()
    uint8_t program[] = {SIGHASH_PROGRAM_PREFIX(flag), LITERAL8, LITERAL8, LITERAL8, LITERAL8};
#undef LITERAL8
    const RsSpan witness[] = {
        {NULL, 0}, {program, sizeof(program)}, {control, sizeof(control)}
    };
    uint8_t digest[32];
    __CPROVER_havoc_object(digest);
    Host host = {.program = witness[1], .flag = flag & 0xbf,
                 .position = flag & 0x40 ? 0 : UINT32_MAX, .digest = digest, .host_ok = nondet_bool()};
    bool legal = regscript_sighash_slot(host.flag) < 7;
    uint8_t mismatch = 0;
    for (size_t i = 0; i < sizeof(digest); ++i) {
        mismatch |= program[sizeof(program) - sizeof(digest) + i] ^ digest[i];
    }
    bool expected = legal && host.host_ok && mismatch == 0;
    RsVerifier verifier = {.user = &host, .authenticate = authenticate, .sighash = sighash};
    RsWorkspace *workspace = rs_workspace_create_memory(0);
    assert(workspace);
    RsResult result;
    bool accepted = rs_verify(workspace, &verifier, witness, 3, &result);
    assert(accepted == expected);
    assert(host.authentications == 1 && host.requests == (unsigned)legal);
    assert(result.spent == (expected ? SIGHASH_SPENT : 0));
    assert(result.remaining == (expected ? SIGHASH_REMAINING : 0));
    assert(result.dispatches == (expected ? 2u : 0u) && !result.hash_calls && !result.hash_blocks);
    assert(rs_workspace_error(workspace) == RS_WORKSPACE_OK);
    rs_workspace_destroy(workspace);
    return 0;
}
