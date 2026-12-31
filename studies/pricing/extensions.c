/* Measure extension dispatch and metering with resident operands. */
#define _POSIX_C_SOURCE 200809L
#include "bench_core.h"
#include "scan.h"
#include "sha256.h"

/* Exercise the same transaction and digest adapters as rs_verify_spend. */
#include "host.c"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifdef NDEBUG
#error "Extension pricing requires transaction, dispatch and tick assertions"
#endif

static uint8_t arena[RS_DEQUE_BYTES], data[4096], backing[512 * 4096];
static RsSpan fields[RS_TX_FEE + 1], path, indexed[1024];
/* Zero selects a fixed index. Otherwise the fixture has mask + 1 entries. */
static unsigned mask;

static RsStatus tx_read(void *user, unsigned field, uint64_t index, RsSpan *out)
{
    if (index || (field > RS_TX_FEE && field != RS_TX_INPUT_PATH)) return RS_INVALID;
    *out = field == RS_TX_INPUT_PATH ? path : ((RsSpan *)user)[field];
    return RS_VALID;
}

static RsStatus indexed_read(void *user, unsigned field, uint64_t index, RsSpan *out)
{
    (void)user;
    if ((field != RS_TX_OUTPUT_SCRIPT && field != RS_TX_INPUT_PATH) || index > mask) return RS_INVALID;
    *out = indexed[index];
    return RS_VALID;
}

static bool portable_hash(void *user, const RsSpan *parts, size_t count, uint8_t *out)
{
    (void)user;
    sha256_segments(parts, count, out);
    return true;
}

static uint64_t now_ns(void)
{
    struct timespec t;
    int e = clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    assert(!e);
    return (uint64_t)t.tv_sec * 1000000000u + t.tv_nsec;
}

static int compare_time(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static uint64_t execute(Machine *m, WalkState *s, unsigned ticks, unsigned count, uint32_t first,
                        uint32_t live)
{
    m->result = (RsResult){.remaining = UINT32_MAX};
    DequeBank *bank = m->deques->banks;
    uint8_t *reg = m->w->payload + 7 * m->w->cell_width;
    /* In the two varying-index cases the stride visits every row. */
    unsigned vary = mask;
    uint64_t start = now_ns();
    for (unsigned i = 0; i < count; ++i) {
        if (vary) {
            unsigned j = (i * 317u) & vary;
            reg[0] = (uint8_t)j;
            reg[1] = (uint8_t)(j >> 8);
        }
        bank->first = first;
        bank->count = live;
        s->reader.pos = 0;
        assert(rs_walk_step(m, false, s) == WALK_MORE);
    }
    uint64_t elapsed = now_ns() - start;
    assert(s->reader.pos == s->reader.bytes.len);
    assert(m->result.dispatches == count);
    assert(m->result.spent == ticks * count && m->result.remaining == UINT32_MAX - ticks * count);
    return elapsed;
}

static void test(Machine *m, const char *label, unsigned ticks, RsSpan code)
{
    WalkState s = {0};
    start_walk(&s, code);
    m->program_start = code.data;
    m->program_length = code.len;
    DequeBank original = m->deques->banks[0];
    assert(walk(m, code, true) == COMPLETE);
    /* Calibrate the batch to roughly two milliseconds per sample. */
    unsigned iters = 16;
    uint64_t elapsed;
    for (;;) {
        elapsed = execute(m, &s, ticks, iters, original.first, original.count);
        if (elapsed >= 100000 || iters >= 262144) break;
        iters *= 2;
    }
    if (elapsed >= 100000) iters = (unsigned)(iters * 2000000.0 / elapsed) + 1;
    if (iters > 300000) iters = 300000;
    double times[9];
    for (unsigned j = 0; j < 9; ++j) {
        elapsed = execute(m, &s, ticks, iters, original.first, original.count);
        times[j] = (double)elapsed / iters;
    }
    qsort(times, 9, sizeof(double), compare_time);
    printf("%s,%u,%u,%.2f,%.2f,%.2f,%.2f\n", label, ticks, iters, times[4], times[4] / ticks, times[2],
           times[6]);
    m->deques->banks[0] = original;
}

#define BENCH(name, ticks, ...) do { \
    const uint8_t code[] = {__VA_ARGS__}; \
    test(&m, name, ticks, (RsSpan){code, sizeof code}); \
} while (0)

static void set_word(Machine *m, unsigned reg, uint32_t n)
{
    uint8_t bytes[8] = {0};
    for (unsigned i = 0; i < 4; ++i) bytes[i] = (uint8_t)(n >> (8 * i));
    assert(rs_write_value(m, reg, (RsSpan){bytes, sizeof bytes}));
}

int main(void)
{
    RsHost host = {.transaction = tx_read, .digest = portable_hash, .user = fields};
    Call call = {.host = &host};
    RsVerifier v = {.transaction = transaction, .user = &call, .digest = digest};
    Deques d = {.count = 1, .arena = arena};
    Machine m = {.w = rs_workspace_create_memory(0), .v = &v, .deques = &d};
    assert(m.w);
    unsigned seed = 47;
    for (size_t i = 0; i < sizeof data; ++i) {
        seed = seed * 1664525u + 1013904223u;
        data[i] = (uint8_t)(seed >> 24);
    }
    memcpy(arena, data, sizeof data);
    /* r0 is the IV, r1 has a 63-byte tail, r2..r4 supply segments.
     * r6, r7 and r9 hold counts or indices. Instructions write r8. */
    assert(rs_initial_state(&m, 0, 16, false) == COMPLETE);
    RsSpan iv;
    assert(rs_source(&m, 0, &iv));
    uint8_t saved[103];
    RsSpan pending = {data, 63};
    assert(rs_sha256_resume(iv, &pending, 1, false, false, saved) == 103);
    assert(rs_write_value(&m, 1, (RsSpan){saved, 103}));
    assert(rs_write_value(&m, 2, (RsSpan){data, 32}));
    assert(rs_write_value(&m, 3, (RsSpan){data, 512}));
    assert(rs_write_value(&m, 4, (RsSpan){data, 16}));
    set_word(&m, 6, RS_DEQUE_BYTES);
    set_word(&m, 7, 0);
    /* Precomputed for a single 100,000 sat input and 90,000 sat output. */
    static const uint8_t amount[8] = {0xa0, 0x86, 1}, fee[8] = {0x10, 0x27};
    fields[RS_TX_VERSION] = (RsSpan){data, 4};
    fields[RS_TX_INPUT_AMOUNT] = (RsSpan){amount, sizeof amount};
    fields[RS_TX_INPUT_LEAFHASH] = (RsSpan){data, 32};
    fields[RS_TX_OUTPUT_SCRIPT] = (RsSpan){data, 34};
    fields[RS_TX_SPENDING_TOTAL] = fields[RS_TX_INPUT_AMOUNT];
    fields[RS_TX_FEE] = (RsSpan){fee, sizeof fee};
    path = (RsSpan){data, 0};
    fprintf(stderr, "Core callback: %s\n", rs_core_sha256_init());
    puts("case,ticks,iterations,median_ns,ns_per_tick,q1_ns,q3_ns");

    DequeBank *b = d.banks;
    *b = (DequeBank){.capacity = RS_DEQUE_BYTES, .width = 1, .stride = 1};
    BENCH("VERIFY b1", 1, 0x52, 0x11);
    BENCH("COUNT m0", 1, 0xb8, 0x90);
    BENCH("SPECSTR SHA256IV", 1, 0x28, 255, 16);
    BENCH("TRIM ALL empty", 1, 0x5f, 0x80);
    b->count = b->capacity;
    BENCH("TRIM ALL 520000 cells", 1, 0x5f, 0x80);
    BENCH("TRIM 2 3", 1, 0x5f, 0, 0x12, 0x13);
    BENCH("TRIM 520000 0 via registers", 1, 0x5f, 0, 6, 7);

    BENCH("TXGET VERSION", 2, 0xb8, 0x30, RS_TX_VERSION);
    BENCH("TXGET INPUT_AMOUNT", 2, 0xb8, 0x30, RS_TX_INPUT_AMOUNT, 0x10);
    BENCH("TXGET SPENDING_TOTAL", 2, 0xb8, 0x30, RS_TX_SPENDING_TOTAL);
    BENCH("TXGET TX_FEE", 2, 0xb8, 0x30, RS_TX_FEE);
    BENCH("TXGET INPUT_LEAFHASH", 5, 0xb8, 0x30, RS_TX_INPUT_LEAFHASH, 0x10);
    BENCH("TXGET OUTPUT_SCRIPT 34 B", 6, 0xb8, 0x30, RS_TX_OUTPUT_SCRIPT, 0x10);
    fields[RS_TX_OUTPUT_SCRIPT].len = 0;
    BENCH("TXGET OUTPUT_SCRIPT 0 B", 1, 0xb8, 0x30, RS_TX_OUTPUT_SCRIPT, 0x10);
    fields[RS_TX_OUTPUT_SCRIPT].len = 520;
    BENCH("TXGET OUTPUT_SCRIPT 520 B", 66, 0xb8, 0x30, RS_TX_OUTPUT_SCRIPT, 7);

    *b = (DequeBank){.capacity = 128, .count = 128, .width = 32, .stride = 32, .first = 7};
    static const unsigned depths[] = {0, 1, 8, 32, 128};
    char label[96];
    for (unsigned i = 0; i < sizeof depths / sizeof *depths; ++i) {
        unsigned depth = depths[i];
        path.len = 32 * depth;
        snprintf(label, sizeof label, "LOADPATH depth %u", depth);
        BENCH(label, 1 + 4 * depth, 0xcf, 0, 0x10);
    }
    for (unsigned i = 0; i < sizeof depths / sizeof *depths; ++i) {
        unsigned depth = depths[i];
        set_word(&m, 9, depth);
        snprintf(label, sizeof label, "PATH TAPBRANCH depth %u", depth);
        BENCH(label, 2 + units(2 + depth, 8) + 4 * depth, 0xb8, 0x32, 2, 0, 9);
        assert(m.result.hash_blocks == 3 * depth * m.result.dispatches);
    }

    *b = (DequeBank){.capacity = 64, .count = 64, .width = 16, .stride = 16};
    BENCH("JOIN 2 x 32 B", 11, 0x68, 2, 2, 2);
    BENCH("JOIN FRAMED 2 x 32 B", 13, 0x68, 0x82, 2, 2);
    BENCH("SHA256STREAM UPDATE 0 B", 1, 0x18, 0, 1, 0);
    BENCH("SHA256STREAM UPDATE 32 B", 4, 0x18, 0, 2, 0, 2);
    BENCH("SHA256STREAM UPDATE 1 B after 63 B", 5, 0x18, 0, 2, 1, 0x11);
    BENCH("SHA256STREAM UPDATE 64 B (2 x 32 B)", 5, 0x18, 0, 3, 0, 2, 2);
    BENCH("SHA256STREAM UPDATE 1024 B (2 x 512 B)", 20, 0x18, 0, 3, 0, 3, 3);
    BENCH("SHA256STREAM FINALIZE 0 B", 2, 0x18, 0x1f, 1, 0x80);
    BENCH("SHA256STREAM FINALIZE 0 B after 63 B", 3, 0x18, 0x1f, 1, 0x81);
    BENCH("SHA256STREAM FINALIZE 32 B", 5, 0x18, 0x1f, 2, 0x80, 2);
    BENCH("SHA256STREAM FINALIZE 64 B (2 x 32 B)", 6, 0x18, 0x1f, 3, 0x80, 2, 2);
    BENCH("SHA256STREAM FINALIZE 1024 B (2 x 512 B)", 21, 0x18, 0x1f, 3, 0x80, 3, 3);
    BENCH("SHA256STREAM FINALIZE 1024 B after 63 B (2 x 512 B)", 22, 0x18, 0x1f, 3, 0x81, 3, 3);
    BENCH("SHA256STREAM FINALIZE 1024 B after 63 B (pop 64)", 36, 0x18, 0x1f, 2, 0x81, 0xbf);
    uint8_t selectors[69] = {0x18, 0x1f, 7, 0x81, 64};
    memset(selectors + 5, 4, 64);
    test(&m, "SHA256STREAM FINALIZE 1024 B after 63 B (64 x 16 B)", 43,
         (RsSpan){selectors, sizeof selectors});

    for (unsigned i = 0; i < 2; ++i) {
        const char *provider = i ? "Bitcoin Core" : "portable";
        if (i) host.digest = rs_core_digest;
        snprintf(label, sizeof label, "HASH 32 B (%s)", provider);
        BENCH(label, 5, 0x18, 0x3f, 2);
        snprintf(label, sizeof label, "HASH 64 B (%s)", provider);
        BENCH(label, 6, 0x18, 0x5f, 2, 2);
        snprintf(label, sizeof label, "HASH 1024 B (%s)", provider);
        BENCH(label, 21, 0x18, 0x5f, 3, 3);
        snprintf(label, sizeof label, "FINALIZE IV pop 35 x 16 B (%s)", provider);
        BENCH(label, 21, 0x18, 0x3f, 0xa2);
        snprintf(label, sizeof label, "FINALIZE IV FRAMED pop 35 x 16 B (%s)", provider);
        BENCH(label, 26, 0x18, 0x1f, 0x81, 0xa2);
        snprintf(label, sizeof label, "FINALIZE IV FRAMED 64 x 512 B (%s)", provider);
        uint8_t full[67] = {0x18, 0x1f, 0xc0};
        memset(full + 3, 3, 64);
        test(&m, label, 546, (RsSpan){full, sizeof full});
    }

    for (unsigned i = 0; i < sizeof backing; ++i) backing[i] = (uint8_t)(i + 5u);
    host.transaction = indexed_read;
    mask = 1023;
    for (unsigned i = 0; i <= mask; ++i) indexed[i] = (RsSpan){backing + i * 520, 520};
    BENCH("TXGET 520 B varying across 1024 scripts", 66, 0xb8, 0x30, RS_TX_OUTPUT_SCRIPT, 7);
    *b = (DequeBank){.capacity = 128, .count = 128, .width = 32, .stride = 32, .first = 7};
    mask = 511;
    for (unsigned i = 0; i <= mask; ++i) indexed[i] = (RsSpan){backing + i * 4096, 4096};
    BENCH("LOADPATH 128 siblings varying across 512 paths", 513, 0xcf, 0, 7);
    assert(!call.failed);
    rs_workspace_destroy(m.w);
}
