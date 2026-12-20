#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(test) do { \
    if (!(test)) { \
        fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #test); \
        exit(EXIT_FAILURE); \
    } \
} while (0)

/* Deny only the verifier's secondary allocations. The workspace
 * constructor and destructor use the ordinary C library. */
static size_t requested;
static bool zeroed;

static void *deny(size_t size, bool zero)
{
    CHECK(!requested && size);
    requested = size;
    zeroed = zero;
    return NULL;
}

#define malloc(size) deny((size), false)
#define calloc(count, size) deny((count) * (size), true)
#include "verify.c"
#undef calloc
#undef malloc

static bool authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    (void)user; (void)program; (void)control; (void)annex;
    return true;
}

static void rejected(RsWorkspace *w, const RsVerifier *v, const RsSpan *items,
                     uint32_t *balance, RsWorkspaceError error)
{
    RsResult r = {1, 1, 1, 1, 1};
    CHECK(!rs_verify_pooled(w, v, items, 3, items[1].len, balance, &r));
    CHECK(!balance || !*balance);
    CHECK(!r.spent && !r.remaining && !r.hash_calls && !r.hash_blocks && !r.dispatches);
    CHECK(rs_workspace_error(w) == error);
}

int main(void)
{
    /* One bank of single-byte entries, no routines and an empty main. */
    static const uint8_t exact[] = {1, 1, 0x88, 4, 0};       /* 520 bytes */
    static const uint8_t over[] = {1, 1, 0x89, 4, 0};        /* 521 bytes */
    static const uint8_t array[] = {1, 0x81, 0x10, 1, 0};    /* one live slot */
    static const uint8_t control[] = {RS_REGISTER_LEAF_VERSION | 1};
    RsSpan items[] = {{NULL, 0}, {over, sizeof(over)}, {control, sizeof(control)}};
    RsVerifier v = {.authenticate = authenticate};
    RsWorkspace *w = rs_workspace_create_memory(1);
    CHECK(w);

    uint32_t ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_ALLOCATION);
    CHECK(requested == 521 && !zeroed);

    requested = 0;
    items[1] = (RsSpan){exact, sizeof(exact)};
    CHECK(rs_verify(w, &v, items, 3, NULL));
    CHECK(!requested && rs_workspace_error(w) == RS_WORKSPACE_OK);

    items[1] = (RsSpan){array, sizeof(array)};
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_ALLOCATION);
    CHECK(requested == 1 && zeroed);

    requested = 0;
    rejected(w, &v, items, NULL, RS_WORKSPACE_OK);
    CHECK(!requested);
    rs_workspace_destroy(w);
    return EXIT_SUCCESS;
}
