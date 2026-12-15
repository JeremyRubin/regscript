/* Isolated hot-cache kernels, compiled against the release interpreter.
 * Including verify.c gives the study the same private structural walker
 * used by SIGSITE HERE/SAVE without adding a verifier entry point. */
#define _POSIX_C_SOURCE 200809L
#include "../../interpreter/verify.c"
#include <assert.h>
#include <time.h>

static uint64_t cpu_ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

uint64_t sample_take(unsigned stride, unsigned age, unsigned iterations)
{
    uint8_t arena[RS_DEQUE_BYTES];
    const unsigned capacity = age + 2;
    assert(stride && stride <= RS_VALUE_BYTES && capacity <= sizeof(arena) / stride);
    memset(arena, 0x55, capacity * stride);
    Deques d = {.count = 1, .arena = arena};
    DequeBank *bank = &d.banks[0];
    *bank = (DequeBank){.capacity = capacity, .first = capacity / 2,
                        .count = capacity, .width = stride, .stride = stride};
    Machine m = {.w = rs_workspace_create_memory(0), .deques = &d};
    assert(m.w);
    uint64_t start = cpu_ns();
    for (unsigned i = 0; i < iterations; ++i) {
        /* Identical fixed-size slots allow the original occupancy to be
         * restored between samples without timing another opcode. */
        bank->count = capacity;
        m.result.remaining = UINT32_MAX;
        RsSpan out;
        if (!rs_stack_at(&m, age, true, &out) || !rs_write_value(&m, 0, out)) abort();
    }
    uint64_t duration = cpu_ns() - start;
    assert(m.w->length[0] == stride && m.w->payload[0] == 0x55);
    rs_workspace_destroy(m.w);
    return duration;
}

uint64_t sample_layout(const uint8_t *program, size_t bytes, unsigned iterations,
                       size_t *main_bytes)
{
    Deques d = {0};
    DequeRoutine defs[MAX_ROUTINES];
    Machine m = {.deques = &d, .result.remaining = UINT32_MAX};
    Reader reader = {{program, bytes}, 0};
    RsSpan main;
    if (!deque_layout(&m, &reader, &d.bank_bytes) || !deque_definitions(&m, &reader, defs) ||
        !rs_take(&reader, bytes - reader.pos, &main) || !main.len) abort();
    *main_bytes = main.len;
    /* Select the first lexical position to exercise the layout bookkeeping
     * on an ordinary valid main. The walk examines the whole main for any
     * requested position. The actual signer need not use SIGSITE. */
    const uint8_t ordinals[MAX_REPEAT] = {0};
    uint64_t start = cpu_ns();
    for (unsigned i = 0; i < iterations; ++i) {
        Layout layout = {.offset = 0, .ordinals = ordinals};
        if (walk(&m, main, true, &layout) != COMPLETE || layout.result != 0) abort();
    }
    return cpu_ns() - start;
}
