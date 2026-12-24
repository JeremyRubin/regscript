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

/* A RESTORE with one argument and one non-prefix result spans all 255
 * bodies. Every return except the last resumes a batch at its terminator.
 * The declared arena fits in the one reserved cell. */
static void deepest_call(RsWorkspace *w, const RsVerifier *v, RsSpan control)
{
    uint8_t program[1100] = {0x40, 255, 1, 1};
    size_t end = 4;
    memset(program + end, 0x30, 254);
    end += 254;
    const uint8_t last_and_first[] = {
        0x3f, 0xf1, 2, 0, /* f254(r0) RETURNS (r1) */
        0xb1, 0x15, 0     /* f0 copies r0 to r1 */
    };
    memcpy(program + end, last_and_first, sizeof(last_and_first));
    end += sizeof(last_and_first);
    for (unsigned i = 1; i < 255; ++i) {
        program[end++] = 0x5d;
        program[end++] = i - 1;
        program[end++] = 0xff;
    }
    const uint8_t main[] = {
        0x20, 1, 0x11, 0x5e, 254, 0, 1, 0x22,
        0xc0, 0x81, 0x11, 0xc1, 0x81, 0x22
    };
    memcpy(program + end, main, sizeof(main));
    end += sizeof(main);
    RsSpan items[] = {{NULL, 0}, {program, end}, control};
    RsResult result;
    CHECK(rs_verify(w, v, items, 3, &result));
    CHECK(result.dispatches == 5 + 2 * 254);
    check_bank(0, false, true);
}

int main(void)
{
    /* One bank of single-byte entries, no routines and an empty main. */
    static const uint8_t exact[] = {1, 1, 0x88, 4};       /* 520 bytes */
    static const uint8_t over[] = {1, 1, 0x89, 4};        /* 521 bytes */
    static const uint8_t array[] = {1, 0x81, 0x10, 1};    /* one live slot */
    static const uint8_t read_one[] = {1, 1, 0x89, 4, 0, 1};
    static const uint8_t marker[] = {1, 1, 0x89, 4, 0xf0};
    static const uint8_t control[] = {RS_REGISTER_LEAF_VERSION | 1};
    RsSpan items[] = {{NULL, 0}, {over, sizeof(over)}, {control, sizeof(control)}};
    RsVerifier v = {.authenticate = authenticate};
    RsWorkspace *w = rs_workspace_create_memory(1);
    CHECK(w);
    deepest_call(w, &v, items[2]);

    uint32_t ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_ALLOCATION);
    check_bank(521, false, false);

    items[1] = (RsSpan){exact, sizeof(exact)};
    CHECK(rs_verify(w, &v, items, 3, NULL));
    CHECK(rs_workspace_error(w) == RS_WORKSPACE_OK);
    check_bank(0, false, true); /* free(NULL) */

    /* All 255 cursors fit beside the 520-byte bank. Only the header and
     * the single bank declaration cost ticks. */
    static const uint8_t cursors[] = {1, 0x81, 0xe0, 0x3f, 0x88, 4};
    items[1] = (RsSpan){cursors, sizeof(cursors)};
    RsResult receipt;
    ticks = 2;
    CHECK(rs_verify_pooled(w, &v, items, 3, items[1].len, &ticks, &receipt));
    CHECK(!receipt.dispatches && receipt.spent == 2 && !ticks);
    check_bank(0, false, true);

    /* The default queue declares no cursor, even on a reused workspace. */
    static const uint8_t no_cursor[] = {8, 0x21, 0x52, 0x11, 0x5d, 0, 1, 0, 0xff};
    items[1] = (RsSpan){no_cursor, sizeof(no_cursor)};
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_OK);
    check_bank(0, false, false);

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

    /* The batch advances cursor 1 then sets it to age 1. The standalone call
     * moves it back to age 0, which would fail after an implicit reset.
     * The allocation and ticks include only the two live array slots. */
    static const uint8_t batch[] = {
        9, 0x81, 0x50, 2,             /* one array, two cursors */
        0x21, 0, 1,                   /* one argument, READ 1 */
        0x5d, 0, 3, 2, 0, 4, 1, 0xff,
        0x5e, 0, 3, 1                 /* RESTORE, cursor 1, delta -1 */
    };
    static const uint8_t inputs[] = {0, 1, 2};
    items[0] = (RsSpan){inputs, sizeof(inputs)};
    items[1] = (RsSpan){batch, sizeof(batch)};
    allow = false;
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_ALLOCATION);
    check_bank(2, true, false);

    allow = true;
    ticks = 100;
    CHECK(rs_verify_pooled(w, &v, items, 3, items[1].len, &ticks, &receipt));
    CHECK(receipt.dispatches == 7 && receipt.spent == 18 && ticks == 82);
    check_bank(2, true, true);

    items[0].len = 1;
    ticks = 100;
    rejected(w, &v, items, &ticks, RS_WORKSPACE_OK);
    check_bank(2, true, true);

    /* The failed run left c1 at one. Reusing the workspace starts at zero. */
    items[0].len = sizeof(inputs);
    CHECK(rs_verify(w, &v, items, 3, NULL));
    check_bank(2, true, true);

    items[0] = (RsSpan){NULL, 0};
    items[1] = (RsSpan){marker, sizeof(marker)};
    CHECK(rs_verify(w, &v, items, 3, NULL));
    check_bank(0, false, false);
    rs_workspace_destroy(w);
    return EXIT_SUCCESS;
}
