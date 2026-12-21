#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(test) do { \
    if (!(test)) { \
        fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #test); \
        exit(EXIT_FAILURE); \
    } \
} while (0)

/* Intercept only the bank allocation and free in verify.c. The
 * workspace constructor and destructor use the ordinary C library. */
static size_t requested;
static bool zeroed, allow, released;
static void *live;

static void *allocate_bank(size_t size, bool zero)
{
    CHECK(!requested && size);
    requested = size;
    zeroed = zero;
    if (!allow) return NULL;
    live = zero ? calloc(1, size) : malloc(size);
    CHECK(live);
    return live;
}

static void release_bank(void *ptr)
{
    CHECK(!released && ptr == live);
    free(ptr);
    live = NULL;
    released = true;
}

static void check_bank(size_t size, bool zero, bool freed)
{
    CHECK(requested == size && zeroed == zero && released == freed && !live);
    requested = 0;
    zeroed = released = false;
}

#define malloc(size) allocate_bank((size), false)
#define calloc(count, size) allocate_bank((count) * (size), true)
#define free(ptr) release_bank(ptr)
#include "verify.c"
#undef free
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
    static const uint8_t read_one[] = {1, 1, 0x89, 4, 0, 0, 1};
    static const uint8_t marker[] = {1, 1, 0x89, 4, 0, 0x20};
    static const uint8_t control[] = {RS_REGISTER_LEAF_VERSION | 1};
    RsSpan items[] = {{NULL, 0}, {over, sizeof(over)}, {control, sizeof(control)}};
    RsVerifier v = {.authenticate = authenticate};
    RsWorkspace *w = rs_workspace_create_memory(1);
    CHECK(w);

    uint32_t ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_ALLOCATION);
    check_bank(521, false, false);

    items[1] = (RsSpan){exact, sizeof(exact)};
    CHECK(rs_verify(w, &v, items, 3, NULL));
    CHECK(rs_workspace_error(w) == RS_WORKSPACE_OK);
    check_bank(0, false, true); /* free(NULL) */

    items[1] = (RsSpan){array, sizeof(array)};
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_ALLOCATION);
    check_bank(1, true, false);

    rejected(w, &v, items, NULL, RS_WORKSPACE_OK);
    check_bank(0, false, false);

    allow = true;
    CHECK(rs_verify(w, &v, items, 3, NULL));
    check_bank(1, true, true);

    /* A completed walk with unread bytes still frees the live array. */
    static const uint8_t unread[] = {0};
    items[0] = (RsSpan){unread, sizeof(unread)};
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_OK);
    check_bank(1, true, true);

    /* The scan accepts READ, then execution finds an empty stream. */
    items[0] = (RsSpan){NULL, 0};
    items[1] = (RsSpan){read_one, sizeof(read_one)};
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_OK);
    check_bank(521, false, true);

    /* The first batch advances its last cursor from 0 to 1 on each visit.
     * Without the reset, the second visit would read age 2. A narrower
     * batch follows so the last cursor count differs from the peak.
     * The pointer passed to free must precede the array by eight bytes. */
    static const uint8_t batch[] = {
        1, 0x81, 0x10, 2,             /* one array */
        1, 2, 0, 1,                   /* one routine, READ 1 */
        0xb0, RS_DEQUE_BATCH, 1, 3, 1, 2, 0, 0,
        0, 2, 2,                      /* routine 0, cursor 1, delta +1 */
        0xb0, RS_DEQUE_BATCH, 0, 3, 1, 1, 0,
        0, 1, 0                       /* routine 0, cursor 0, delta 0 */
    };
    static const uint8_t inputs[] = {0, 1, 2};
    items[0] = (RsSpan){inputs, sizeof(inputs)};
    items[1] = (RsSpan){batch, sizeof(batch)};
    allow = false;
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_ALLOCATION);
    check_bank(10, true, false);

    allow = true;
    ticks = 100;
    CHECK(rs_verify_pooled(w, &v, items, 3, items[1].len, &ticks, NULL));
    check_bank(10, true, true);

    items[0].len = 1;
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_OK);
    check_bank(10, true, true);

    items[0] = (RsSpan){NULL, 0};
    items[1] = (RsSpan){marker, sizeof(marker)};
    CHECK(rs_verify(w, &v, items, 3, NULL));
    check_bank(0, false, false);
    rs_workspace_destroy(w);
    return EXIT_SUCCESS;
}
