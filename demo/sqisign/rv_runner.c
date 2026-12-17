/* Benchmark driver for the native declared-bank interpreter, with a widened
 * work meter. Accepts a supplied ordinary digest or authenticates the leaf
 * and computes its digests from a one-input transaction fixture. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#include "verify.c"
#include "one_input_host.h"

static bool read_file(const char *path, RsSpan *span)
{
    FILE *file = fopen(path, "rb");
    if (!file) return false;
    long size = fseek(file, 0, SEEK_END) == 0 ? ftell(file) : -1;
    bool ok = size >= 0 && size <= RS_MAX_WITNESS && fseek(file, 0, SEEK_SET) == 0;
    if (ok) {
        uint8_t *data = malloc((size_t)size + 1);
        ok = data && fread(data, 1, (size_t)size, file) == (size_t)size && !ferror(file);
        if (ok) *span = (RsSpan){data, (size_t)size};
        else free(data);
    }
    fclose(file);
    return ok;
}

static int hex_value(char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static bool supplied_digest(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    if (flag || site != UINT32_MAX) return false;
    memcpy(out, user, 32);
    return true;
}

static bool hash(void *user, RsHash algorithm, const RsSpan *parts, size_t count, uint8_t *out)
{
    (void)user;
    if (algorithm != RS_SHA256) return false;
    sha256_segments(parts, count, out);
    return true;
}

int main(int argc, char **argv)
{
    bool from_tx = argc == 7 && !strcmp(argv[3], "--tx");
    if (!(from_tx || (argc == 5 && strlen(argv[3]) == 64))) {
        fprintf(stderr, "usage: %s PROGRAM STREAM (DIGEST_HEX | --tx CONTEXT CONTROL) TICKS\n", argv[0]);
        return 2;
    }
    uint8_t digest[32];
    for (size_t i = 0; !from_tx && i < sizeof(digest); ++i) {
        int hi = hex_value(argv[3][2*i]), lo = hex_value(argv[3][2*i+1]);
        if (hi < 0 || lo < 0) return 2;
        digest[i] = (uint8_t)((hi << 4) | lo);
    }
    char *end;
    errno = 0;
    const char *ticks = argv[argc-1];
    uintmax_t limit = strtoumax(ticks, &end, 10);
    if (*ticks < '0' || *ticks > '9' || errno || *end || limit > UINT64_MAX) return 2;
    RsSpan program = {0}, stream = {0};
    if (!read_file(argv[1], &program) || !read_file(argv[2], &stream)) {
        fprintf(stderr, "could not read program or stream, maximum %d bytes each\n", RS_MAX_WITNESS);
        return 2;
    }

    RsVerifier v = {.user = digest, .sighash = supplied_digest, .digest = hash};
    RsSpan context = {0}, control = {0};
    Tx tx = {0};
    if (from_tx) {
        /* One input, one output and no annex. SHA256 covers the exact
         * serialized output and the authenticated previous scriptPubKey. */
        if (!read_file(argv[4], &context) || context.len < 99 ||
            !read_file(argv[5], &control) || control.len < 1 || control.len > 4097 ||
            control.len % 32 != 1 || control.data[0] != (RS_REGISTER_LEAF_VERSION | 1)) return 2;
        memcpy(&tx.version, context.data, 4);
        memcpy(&tx.lock_time, context.data + 4, 4);
        memcpy(&tx.sequence, context.data + 8, 4);
        tx.fields[OUTPOINT] = (RsSpan){context.data + 12, 36};
        tx.fields[AMOUNT] = (RsSpan){context.data + 48, 8};
        tx.fields[SPENT_SCRIPT] = (RsSpan){context.data + 56, 34};
        tx.fields[FIRST_OUTPUT] = (RsSpan){context.data + 90, context.len - 90};
        if (!authenticate(&tx, program, control, tx.fields[ANNEX])) return 2;
        v = (RsVerifier){.user = &tx, .version = tx.version, .lock_time = tx.lock_time,
                         .sequence = tx.sequence, .sighash = sighash,
                         .ancestor_sighash = tx_ancestor_sighash, .digest = hash};
    }
    RsWorkspace *w = rs_workspace_create_memory(0);
    if (!w) return 2;
    Machine m = {.w = w, .v = &v, .stream = {stream, 0}, .site = UINT32_MAX,
                 .path_depth = (uint8_t)(control.len / 32),
                 .free_head = UINT16_MAX, .curve = {.id = 1, .width = 66}};
    m.result.remaining = limit;

    struct timespec start, finish;
    if (clock_gettime(CLOCK_MONOTONIC, &start)) return 2;
    bool ok = debit(&m, units(program.len, 8)) && run_deque_program(&m, program);
    if (!rs_workspace_finish(w) || clock_gettime(CLOCK_MONOTONIC, &finish)) return 2;
    double seconds = (finish.tv_sec - start.tv_sec) + (finish.tv_nsec - start.tv_nsec) / 1e9;
    printf("{\"accepted\":%s,\"ticks\":%" PRIu64 ",\"dispatches\":%" PRIu64
           ",\"stream_bytes_read\":%zu,\"exhausted\":%s,\"seconds\":%.6f}\n",
           ok ? "true" : "false", m.result.spent, m.result.dispatches, m.stream.pos,
           m.result.exhausted ? "true" : "false", seconds);
    rs_workspace_destroy(w);
    free((void *)program.data);
    free((void *)stream.data);
    free((void *)context.data);
    free((void *)control.data);
    return ok ? 0 : 1;
}
