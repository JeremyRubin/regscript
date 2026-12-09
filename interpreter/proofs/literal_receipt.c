#include "../register_script.h"

#include <assert.h>
#include <stdlib.h>

#include "literal_receipt.h"

extern uint8_t nondet_byte(void);
extern uint32_t regscript_literal_remaining(uint64_t len, uint8_t x, uint8_t y, uint8_t a, uint8_t b);

static bool authenticate(void *user, RsSpan leaf, RsSpan path, RsSpan annex)
{
    (void)user;
    (void)leaf;
    (void)path;
    (void)annex;
    return true;
}

int main(void)
{
    uint8_t x = nondet_byte(), y = nondet_byte();
    uint8_t program[] = LITERAL_PROGRAM(x, y);
#ifdef OTHER_LENGTHS
    extern size_t nondet_size(void);
    size_t length = nondet_size();
    /* The kernel certificate covers the two-byte case independently. */
    __CPROVER_assume(length <= 4000000 && length != 2);
    uint8_t *stream = malloc(length);
    if (length) {
        assert(stream);
        __CPROVER_havoc_object(stream);
    }
    uint32_t expected = regscript_literal_remaining(length, x, y, 0, 0);
#else
    uint8_t stream[] = {nondet_byte(), nondet_byte()};
    size_t length = sizeof(stream);
    uint32_t expected = regscript_literal_remaining(length, x, y, stream[0], stream[1]);
#endif
    const RsSpan witness[] = {
        {stream, length}, {program, sizeof(program)}, {control, sizeof(control)}
    };
    const RsVerifier verifier = {.authenticate = authenticate};
    RsWorkspace *workspace = rs_workspace_create_memory(0);
    assert(workspace);

    RsResult result;
    bool accepted = rs_verify(workspace, &verifier, witness, 3, &result);
    assert(accepted == (expected != 0));
    assert(result.remaining == expected && result.spent == (accepted ? 3u : 0u));
    assert(result.dispatches == (accepted ? 2u : 0u) && !result.hash_calls && !result.hash_blocks);
    assert(rs_workspace_error(workspace) == RS_WORKSPACE_OK);

    /* Host.checkInput_depthZero_example authenticates the empty program. */
    const RsSpan depth_zero[] = {{NULL, 0}, {NULL, 0}, {control, 1}};
    assert(!rs_verify(workspace, &verifier, depth_zero, 3, &result));
    assert(!result.spent && !result.remaining && !result.dispatches &&
           !result.hash_calls && !result.hash_blocks);
    assert(rs_workspace_error(workspace) == RS_WORKSPACE_OK);
    rs_workspace_destroy(workspace);
#ifdef OTHER_LENGTHS
    free(stream);
#endif
}
