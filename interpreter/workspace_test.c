#include "hash_cells.h"
#include "register_script.h"

#include "internal.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { \
    if (!(test)) { \
        fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #test); \
        exit(EXIT_FAILURE); \
    } \
} while (0)

#define SPAN(array) ((RsSpan){(array), sizeof(array)})

/* The stream and the expected concatenation contain two distinct 33-byte
 * values. JOIN pops both sources and writes back to the first slot. */
static const uint8_t join_program[] = {
    0,                         /* Default bank, no routines */
    0x0f, 33, 0x0f, 33,        /* READ to bank 0 twice */
    0x6f, 1, 0x81,             /* JOIN top two in push order */
    0xb0, 0x70,                /* POP bank 0 to r0 */
    0x01, 66, 0xc0, 1          /* READ r1, 66; VERIFY_EQUAL r0, r1 */
};
static uint8_t stream[132];
static const uint8_t hash33a[32] = {
    0x55, 0x44, 0xa0, 0x4d, 0xc5, 0x97, 0xaa, 0x76,
    0x06, 0xae, 0xb6, 0xe2, 0x12, 0x05, 0xe0, 0xad,
    0x3b, 0x92, 0x8a, 0xec, 0x1c, 0x4a, 0xa2, 0x5e,
    0xfe, 0x5a, 0x39, 0xfa, 0x8d, 0x5b, 0x76, 0xaa,
};
static const uint8_t hash33b[32] = {
    0x2e, 0x1f, 0xc0, 0xc8, 0x79, 0xb6, 0x65, 0x8d,
    0xea, 0x49, 0x6d, 0xf7, 0x6a, 0x6f, 0x50, 0x66,
    0xc6, 0x0e, 0xcb, 0x69, 0x18, 0x0d, 0x6c, 0x37,
    0x1d, 0xb9, 0x90, 0xec, 0x6b, 0x24, 0xda, 0x98,
};
static const uint8_t hash66[32] = {
    0x20, 0x6f, 0xf7, 0x9c, 0x35, 0x9d, 0x55, 0x62,
    0x74, 0xa3, 0x34, 0x9a, 0xe2, 0x38, 0xef, 0x48,
    0x2b, 0xa3, 0x93, 0xa2, 0xd6, 0x67, 0x45, 0x25,
    0x65, 0xc8, 0xcc, 0x41, 0x51, 0xff, 0x72, 0xb4,
};
static const struct { RsSpan value; const uint8_t *hash; } blobs[] = {
    {{stream, 33}, hash33a}, {{stream + 33, 33}, hash33b},
    {{stream, 66}, hash66}
};
enum { BLOB_COUNT = sizeof(blobs) / sizeof(*blobs) };

enum Fault { NONE, DENY_AUTH, FAIL_PUT, MISSING, SHORT_READ, WRONG_DATA, FAIL_HASH, FAIL_CLEAR };
typedef struct {
    enum Fault fault;
    bool present[BLOB_COUNT];
    unsigned writes, reads, clears;
} Store;

/* Known SHA-256 answers for the test's backing-store objects. */
static bool digest(void *user, const RsSpan *parts, size_t count, uint8_t *out)
{
    if (((Store *)user)->fault == FAIL_HASH) return false;
    CHECK(count == 1);
    for (size_t i = 0; i < BLOB_COUNT; ++i) {
        RsSpan value = blobs[i].value;
        if (value.len == parts[0].len && !memcmp(value.data, parts[0].data, value.len)) {
            memcpy(out, blobs[i].hash, 32);
            return true;
        }
    }
    return false;
}

static bool authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    (void)program; (void)control; (void)annex;
    return ((Store *)user)->fault != DENY_AUTH;
}

static bool execute(RsWorkspace *w, const RsVerifier *verifier, RsSpan program, RsSpan input,
                    RsResult *result)
{
    static const uint8_t control[] = {RS_REGISTER_LEAF_VERSION | 1};
    const RsSpan items[] = {input, program, SPAN(control)};
    return rs_verify(w, verifier, items, 3, result);
}

static bool put(void *user, const uint8_t key[32], RsSpan value)
{
    Store *s = user;
    ++s->writes;
    if (s->fault == FAIL_PUT) return false;
    for (size_t i = 0; i < BLOB_COUNT; ++i) {
        if (memcmp(blobs[i].hash, key, 32)) continue;
        CHECK(blobs[i].value.len == value.len);
        CHECK(!memcmp(blobs[i].value.data, value.data, value.len));
        s->present[i] = true;
        return true;
    }
    return false;
}

static size_t get(void *user, const uint8_t key[32], uint8_t *out, size_t capacity)
{
    Store *s = user;
    ++s->reads;
    if (s->fault == MISSING) return 0;
    for (size_t i = 0; i < BLOB_COUNT; ++i) {
        if (!s->present[i] || memcmp(blobs[i].hash, key, 32)) continue;
        RsSpan value = blobs[i].value;
        if (s->fault == SHORT_READ) --value.len;
        /* Both values are truthy. The script would accept the substitution
         * without an independent digest check by the interpreter. */
        if (s->fault == WRONG_DATA) value = blobs[1].value;
        CHECK(value.len <= capacity);
        memcpy(out, value.data, value.len);
        return value.len;
    }
    return 0;
}

static bool clear(void *user)
{
    Store *s = user;
    ++s->clears;
    if (s->fault == FAIL_CLEAR) return false;
    memset(s->present, 0, sizeof(s->present));
    return true;
}

static void expect_failure(RsWorkspace *w, const RsVerifier *v, RsSpan code, RsSpan data,
                           RsWorkspaceError error)
{
    RsResult r = {1, 1, 1, 1, 1};
    CHECK(!execute(w, v, code, data, &r));
    CHECK(rs_workspace_error(w) == error);
    CHECK(!r.spent && !r.remaining && !r.hash_calls && !r.hash_blocks && !r.dispatches);
}

static void check_deque_workspace(RsWorkspace *w, const RsVerifier *verifier)
{
    static const uint8_t program[] = {
        9, 0x81, 0xe0, 0x3f, 0xc0, 0xde, 0x1f,  /* 520,000 one-byte entries and 255 cursors. */
        0x31, 0xc0, 0x81, 0x21, /* Verify the byte supplied in r0. */
        0x00, 1, 0xb0, 0x50, 0x01, 1, 0xb1, 0x50,
        0x5d, 0, 0xfd, 3, 2, 0, 0xfd, 3, 0, 0xff,  /* Advance c254 by 1, then reuse it. */
        0x5e, 0, 0xfd, 3, 0             /* RESTORE through the same cursor. */
    };
    static const uint8_t input[] = {0x21, 0xff};
    CHECK(execute(w, verifier, SPAN(program), SPAN(input), NULL));
    /* Only two entries are live. An unreset c254 would advance to age 2. */
    CHECK(execute(w, verifier, SPAN(program), SPAN(input), NULL));

    /* Values longer than the hash workspace's inline width cross the
     * shadow boundary. The caller keeps its old r0 and gets the new r1. */
    static const uint8_t restore[] = {
        8, 0x5f, 0xf0, 2, 0,     /* f0() RETURNS (r1) */
        0, 33, 0xb1, 0x15, 0,    /* READ r0 then copy it to r1 */
        0, 33, 0x5e, 0,          /* READ r0 then call f0 with RESTORE */
        2, 33, 0xc0, 2, 2, 33, 0xc1, 2
    };
    CHECK(execute(w, verifier, SPAN(restore), SPAN(stream), NULL));
}

int main(void)
{
    memset(stream, 0x11, 33);
    memset(stream + 33, 0x22, 33);
    memcpy(stream + 66, stream, 66);

    Store s = {0};
    RsVerifier v = {.user = &s, .authenticate = authenticate, .digest = digest};
    RsCellStore storage = {.user = &s, .put = put, .get = get, .clear = clear};
    const uint8_t unread[] = {0, 0x0f, 32};  /* One byte left in the input. */
    const uint8_t inline32[] = {0, 0x00, 32, 0x52, 0};
    const uint8_t spill33[] = {0, 0x00, 33, 0x52, 0};
    RsResult baseline = {0};

    CHECK(!rs_workspace_create_memory(RS_STACK_LIMIT + 1));
    CHECK(!rs_workspace_create_hash_cells(0, NULL));
    const RsCellStore incomplete = {.user = &s, .put = put, .get = get};
    CHECK(!rs_workspace_create_hash_cells(0, &incomplete));
    const size_t reserves[] = {0, 1, RS_STACK_LIMIT};
    for (size_t off_device = 0; off_device < 2; ++off_device) {
        for (size_t i = 0; i < sizeof(reserves) / sizeof(*reserves); ++i) {
            RsWorkspace *w = off_device ? rs_workspace_create_hash_cells(reserves[i], &storage)
                                        : rs_workspace_create_memory(reserves[i]);
            CHECK(w);
            expect_failure(w, &v, SPAN(unread), blobs[0].value, RS_WORKSPACE_OK);
            check_deque_workspace(w, &v);
            RsResult r;
            CHECK(execute(w, &v, SPAN(join_program), SPAN(stream), &r));
            if (!off_device && !i) baseline = r;
            CHECK(r.spent == baseline.spent && r.remaining == baseline.remaining);
            CHECK(r.dispatches == baseline.dispatches && !r.hash_calls && !r.hash_blocks);
            rs_workspace_destroy(w);
        }
    }

    RsWorkspace *w = rs_workspace_create_hash_cells(0, &storage);
    CHECK(w);
    s = (Store){0};
    s.fault = DENY_AUTH;
    expect_failure(w, &v, SPAN(spill33), blobs[0].value, RS_WORKSPACE_OK);
    s.fault = FAIL_PUT;
    CHECK(execute(w, &v, SPAN(inline32), (RsSpan){stream, 32}, NULL));
    CHECK(!s.writes && !s.reads && !s.clears);

    /* Execution can reject after a successful put, before any fetch. */
    const uint8_t reject[] = {0, 0x00, 33, 0x52, 0x10};
    s.fault = NONE;
    expect_failure(w, &v, SPAN(reject), blobs[0].value, RS_WORKSPACE_OK);
    CHECK(s.writes == 1 && !s.reads && s.clears == 1 && !s.present[0]);

    /* The two hashes must remain distinct while both operands are live.
     * Repeat on one workspace beyond the capacity of a single scratch span. */
    const uint8_t pair[] = {0, 0, 33, 1, 33, 0xc0, 1};
    for (unsigned attempt = 0; attempt <= RS_VALUE_BYTES / 33; ++attempt) {
        unsigned clears = s.clears, reads = s.reads;
        expect_failure(w, &v, SPAN(pair), blobs[2].value, RS_WORKSPACE_OK);
        CHECK(s.reads == reads + 2 && s.clears == clears + 1 && !s.present[0] && !s.present[1]);
    }

    static const struct { enum Fault fault; RsWorkspaceError error; } cases[] = {
        {FAIL_PUT, RS_WORKSPACE_BACKEND}, {MISSING, RS_WORKSPACE_BACKEND},
        {SHORT_READ, RS_WORKSPACE_INTEGRITY}, {WRONG_DATA, RS_WORKSPACE_INTEGRITY},
        {FAIL_HASH, RS_WORKSPACE_BACKEND}, {FAIL_CLEAR, RS_WORKSPACE_BACKEND}
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); ++i) {
        unsigned clears = s.clears;
        s.fault = cases[i].fault;
        expect_failure(w, &v, SPAN(spill33), blobs[0].value, cases[i].error);
        CHECK(s.clears == clears + (s.fault != FAIL_HASH));
        s.fault = NONE;
        CHECK(execute(w, &v, SPAN(spill33), blobs[0].value, NULL));
        CHECK(rs_workspace_error(w) == RS_WORKSPACE_OK && !s.present[0]);
    }
    rs_workspace_destroy(w);
    return EXIT_SUCCESS;
}
