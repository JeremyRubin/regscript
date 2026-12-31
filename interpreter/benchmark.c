#define _POSIX_C_SOURCE 200809L
#include "native_curve.h"
#ifdef RS_BENCH_CORE
#include "bench_core.h"
#else
#include "openssl_hash.h"
#endif
#include "../web/wasm/one_input_host.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    RsSpan witness[4];
    RsSpan digest;
    bool accepted, use_transaction;
    Tx tx;
    uint32_t ticks;
    RsResult expected;
} Fixture;

static _Noreturn void fail(const char *message)
{
    fprintf(stderr, "regscript_bench: %s\n", message);
    exit(EXIT_FAILURE);
}

static char *read_line(void)
{
    char *line = NULL;
    size_t capacity = 0;
    ssize_t length = getline(&line, &capacity, stdin);
    if (length < 0) fail("incomplete fixture");
    while (length > 0 && (line[length - 1] == '\n' || line[length - 1] == '\r')) --length;
    if (memchr(line, '\0', (size_t)length)) fail("unexpected NUL in fixture");
    line[length] = '\0';
    return line;
}

static uint32_t number(const char *text)
{
    char *end;
    errno = 0;
    unsigned long long value = strtoull(text, &end, 10);
    if (text[0] < '0' || text[0] > '9' || *end || errno || value > UINT32_MAX)
        fail("expected an unsigned 32-bit decimal number");
    return (uint32_t)value;
}

static uint32_t read_number(void)
{
    char *line = read_line();
    uint32_t value = number(line);
    free(line);
    return value;
}

static unsigned nibble(unsigned char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10u;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10u;
    fail("expected hex bytes");
}

static RsSpan read_bytes(void)
{
    char *line = read_line();
    size_t len = strlen(line);
    if (len % 2) fail("expected whole hex bytes");
    uint8_t *bytes = (uint8_t *)line;
    for (size_t i = 0; i < len / 2; ++i)
        bytes[i] = (uint8_t)(16 * nibble(bytes[2 * i]) + nibble(bytes[2 * i + 1]));
    return (RsSpan){bytes, len / 2};
}

/* The fixture supplies a preauthenticated leaf and its default-site digest. */
static bool authenticated(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    (void)user; (void)program; (void)control; (void)annex;
    return true;
}

static bool fixed_sighash(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    const Fixture *fixture = user;
    if (flag != 0 || site != UINT32_MAX) return false;
    memcpy(out, fixture->digest.data, 32);
    return true;
}

static bool transaction(void *user, unsigned field, uint64_t index, RsSpan *value)
{
    RsStatus status = transaction_field(user, field, index, value);
    if (status == RS_HOST_ERROR) fail("invalid transaction field");
    return status == RS_VALID;
}

static void verify(RsWorkspace *workspace, const RsVerifier *verifier, const Fixture *fixture)
{
    RsResult result;
    size_t count = fixture->witness[3].len ? 4 : 3;
    uint32_t ticks = fixture->ticks;
    bool accepted = fixture->use_transaction
        ? rs_verify_pooled(workspace, verifier, fixture->witness, count, fixture->witness[1].len, &ticks, &result)
        : rs_verify(workspace, verifier, fixture->witness, count, &result);
    if (rs_workspace_error(workspace) != RS_WORKSPACE_OK) fail("workspace failure");
    const RsResult *expected = &fixture->expected;
    if (accepted != fixture->accepted || result.remaining != expected->remaining)
        fail("outcome or remaining work differs from the fixture");
    if (fixture->use_transaction &&
        (ticks != expected->remaining || result.spent != expected->spent ||
         result.dispatches != expected->dispatches || result.hash_calls != expected->hash_calls ||
         result.hash_blocks != expected->hash_blocks))
        fail("pooled balance or verification receipt differs from the fixture");
}

static uint64_t nanoseconds(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) fail("clock_gettime failed");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv)
{
#ifdef RS_BENCH_CORE
    const char *implementation = rs_core_sha256_init();
    if (argc == 2 && strcmp(argv[1], "--sha256") == 0) {
        puts(implementation);
        return 0;
    }
#endif
    bool single = argc > 1 && strcmp(argv[argc - 1], "--single-pass") == 0;
    if (single) --argc;
    bool tx_mode = argc == 3 && strcmp(argv[2], "--transaction") == 0;
    if (argc != 2 && !tx_mode) fail("usage: regscript_bench ITERATIONS [--transaction] [--single-pass] < fixture");
    uint32_t iterations = number(argv[1]);
    if (iterations == 0) fail("expected at least one iteration");
    if (single && iterations != 1) fail("single pass requires one iteration");

    Fixture fixture = {0};
    fixture.witness[1] = read_bytes(); /* program */
    fixture.witness[0] = read_bytes(); /* stream */
    fixture.witness[2] = read_bytes(); /* control */
    fixture.witness[3] = read_bytes(); /* annex */
    fixture.digest = read_bytes();
    if (fixture.digest.len != 32) fail("expected a 32-byte default SIGHASH");
    RsVerifier verifier = {.user = &fixture, .authenticate = authenticated, .sighash = fixed_sighash,
#ifdef RS_BENCH_CORE
                           .digest = rs_core_digest, .chain = rs_core_chain,
#else
                           .digest = rs_openssl_digest, .chain = rs_openssl_chain,
#endif
                           .domain = rs_native_domain, .schnorr = rs_native_schnorr};
    verifier.version = read_number();
    verifier.lock_time = read_number();
    verifier.sequence = read_number();
    char *outcome = read_line();
    const bool marker = strcmp(outcome, "success") == 0;
    fixture.accepted = marker || strcmp(outcome, "normal") == 0;
    if (!fixture.accepted && strcmp(outcome, "reject") != 0) fail("expected normal, success or reject");
    free(outcome);
    fixture.expected.remaining = read_number();
    if (tx_mode) {
        fixture.use_transaction = true;
        const uint16_t endian = 1;
        if (*(const uint8_t *)&endian != 1) fail("transaction benchmark requires little endian");
        fixture.tx.version = verifier.version;
        fixture.tx.lock_time = verifier.lock_time;
        fixture.tx.sequence = verifier.sequence;
        for (size_t i = 0; i < 4; ++i) fixture.tx.fields[i] = fixture.witness[i];
        for (size_t i = OUTPOINT; i <= FIRST_OUTPUT; ++i) fixture.tx.fields[i] = read_bytes();
        if (fixture.tx.fields[OUTPOINT].len != 36 || fixture.tx.fields[AMOUNT].len != 8 ||
            fixture.tx.fields[SPENT_SCRIPT].len != 34 || !index_outputs(&fixture.tx))
            fail("invalid transaction fixture");
        fixture.ticks = read_number();
        fixture.expected.spent = read_number();
        fixture.expected.dispatches = read_number();
        fixture.expected.hash_calls = read_number();
        fixture.expected.hash_blocks = read_number();
        verifier.user = &fixture.tx;
        verifier.authenticate = authenticate;
        verifier.sighash = sighash;
        verifier.transaction = transaction;
    }
    if (fgetc(stdin) != EOF || ferror(stdin)) fail("unexpected input after fixture");

    RsWorkspace *workspace = rs_workspace_create_memory(RS_STACK_LIMIT);
    if (!workspace) fail("could not allocate workspace");
    /* A completed empty MAIN and an early SUCCESS both dispatch nothing.
     * Check the actual exit path once outside the measurement loop. */
    if (fixture.accepted && rs_scan_program(workspace, fixture.witness[1]) !=
            (marker ? RS_SCAN_SUCCESS : RS_SCAN_COMPLETE))
        fail("structural SUCCESS differs from the fixture");
    if (!single) verify(workspace, &verifier, &fixture);
    uint64_t start = nanoseconds();
    for (uint32_t i = 0; i < iterations; ++i) verify(workspace, &verifier, &fixture);
    uint64_t elapsed = nanoseconds() - start;
    printf("%" PRIu64 "\n", elapsed);

    rs_workspace_destroy(workspace);
    for (size_t i = 0; i < 4; ++i) free((void *)fixture.witness[i].data);
    free((void *)fixture.digest.data);
    if (tx_mode)
        for (size_t i = OUTPOINT; i <= FIRST_OUTPUT; ++i) free((void *)fixture.tx.fields[i].data);
    return EXIT_SUCCESS;
}
