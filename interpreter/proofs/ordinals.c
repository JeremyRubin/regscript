#include "../register_script.h"

#include <assert.h>
#include <stdlib.h>

#include "ordinals.h"

static bool authenticate(void *user, RsSpan leaf, RsSpan path, RsSpan annex)
{
    (void)user;
    (void)leaf;
    (void)path;
    (void)annex;
    return true;
}

static bool check(RsWorkspace *workspace, const uint8_t *stream, size_t len)
{
    const RsVerifier verifier = {.authenticate = authenticate};
    const RsSpan items[] = {{stream, len}, {program, sizeof(program)}, {control, sizeof(control)}};
    RsResult result;
    bool accepted = rs_verify(workspace, &verifier, items, 3, &result);
    _Static_assert(sizeof(accepted_stream) == 2, "ordinals reads two bytes");
    assert(accepted == (len == sizeof(accepted_stream) &&
                        stream[0] == accepted_stream[0] && stream[1] == accepted_stream[1]));
    if (accepted) {
        assert(result.spent == expected_spent);
        assert(result.remaining == expected_remaining);
    } else {
        assert(result.spent == 0 && result.remaining == 0 && result.dispatches == 0 &&
               result.hash_calls == 0 && result.hash_blocks == 0);
    }
    assert(rs_workspace_error(workspace) == RS_WORKSPACE_OK);
    return accepted;
}

int main(void)
{
    RsWorkspace *workspace = rs_workspace_create_memory(0);
    assert(workspace != NULL);
#ifdef __CPROVER__
    extern size_t nondet_size(void);
    size_t len = nondet_size();
    __CPROVER_assume(len <= 4000000);
    uint8_t *stream = malloc(len);
    if (len != 0) {
        assert(stream != NULL);
        __CPROVER_havoc_object(stream);
    }
    check(workspace, stream, len);
    free(stream);
#else
    const uint8_t wrong[] = {0, 0};
    assert(check(workspace, accepted_stream, sizeof(accepted_stream)));
    assert(!check(workspace, wrong, sizeof(wrong)));
#endif
    rs_workspace_destroy(workspace);
}
