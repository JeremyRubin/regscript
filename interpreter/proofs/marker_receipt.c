#include "../register_script.h"
#include <assert.h>
#include <stdlib.h>

extern bool nondet_bool(void);
extern unsigned nondet_unsigned(void);
extern uint8_t nondet_u8(void);
extern uint8_t regscript_marker_header(uint8_t);
extern uint32_t regscript_prefix_remaining(uint32_t, uint8_t, uint8_t, uint8_t);
extern uint32_t regscript_envelope_budget(uint64_t, uint64_t, uint64_t, uint64_t, uint8_t);

static bool authenticated, auth_ok;
static bool authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    (void)user;
    (void)program;
    (void)control;
    (void)annex;
    assert(!authenticated);
    authenticated = true;
    return auth_ok;
}

static uint8_t *bytes(size_t length)
{
    uint8_t *data = malloc(length);
    if (length) {
        assert(data);
        __CPROVER_havoc_object(data);
    }
    return data;
}

int main(void)
{
    uint32_t sn = nondet_unsigned(), pn = nondet_unsigned(), an = nondet_unsigned();
    __CPROVER_assume(sn <= 4000000 && pn <= 4000000 && an <= 4000000);
    bool has_annex = nondet_bool();
    unsigned depth = nondet_u8();
    __CPROVER_assume(depth <= 128);
    unsigned cn = 1 + 32 * depth;
    uint8_t *program = bytes(pn), *stream = bytes(sn), *control = bytes(cn), *annex = bytes(an);
    if (pn) program[0] = regscript_marker_header(nondet_u8());
    control[0] = 0xe9;
    if (an) annex[0] = 0x50;
    RsSpan witness[] = {{stream, sn}, {program, pn}, {control, cn}, {annex, an}};
    RsVerifier verifier = {.authenticate = authenticate};
    auth_ok = nondet_bool();
    RsWorkspace *w = rs_workspace_create_memory(0);
    assert(w);
    RsResult result;
    uint32_t work = regscript_envelope_budget(sn, pn, cn, an, has_annex);
    bool accepted = rs_verify(w, &verifier, witness, has_annex ? 4 : 3, &result);
    assert(authenticated == (work != 0 && (!has_annex || an != 0)));
    uint32_t expected = regscript_prefix_remaining(work, (!has_annex || an != 0) && auth_ok,
                                                  pn == 0, sn == 0);
    assert(accepted == (expected != 0));
    assert(result.remaining == expected && result.spent == 0 &&
           result.dispatches == 0 && result.hash_calls == 0 && result.hash_blocks == 0);
    assert(rs_workspace_error(w) == RS_WORKSPACE_OK);
    rs_workspace_destroy(w);
    free(program);
    free(stream);
    free(control);
    free(annex);
}

/* Every call to the instrumented operand reader must be unreachable. */
void unreachable_operand_read(void)
{
    assert(0);
    __CPROVER_assume(0);
}
