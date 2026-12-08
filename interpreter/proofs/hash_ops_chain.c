#include "machine_frame.h"
#include "../hash.c"
#include <assert.h>

extern uint8_t nondet_byte(void);
extern uint16_t nondet_u16(void);
extern Machine nondet_machine(void);

static unsigned count, width, size, start, next_round, fail_at, watched, col, selected;
static RsSpan saved;
static uint8_t initial[32], answers[256], final[32];
static RsSpan inputs[64];
static MachineFrame frame;

/* For a universally chosen state byte, answers[j] names the result byte
 * of obtaining a SHA-256 digest for round j. Other result bytes are free. */
static bool round_digest(void *user, RsHash algorithm, const RsSpan *parts, size_t n, uint8_t *out)
{
    (void)user;
    check_machine(frame);
    assert(algorithm == RS_SHA256 && n == count + 2 && parts == inputs);
    if (selected < count) {
        assert(parts[selected].data == saved.data && parts[selected].len == saved.len);
    }
    RsSpan counter = parts[count], state = parts[count + 1];
    assert(counter.len == width && state.len == size);
    assert(counter.data[col] == (col + 1 == width ? (uint8_t)next_round : 0));
    if (next_round == start) {
        assert(state.data == initial);
    } else {
        assert(state.data == final && state.data[watched] == answers[next_round - 1]);
    }
    if (next_round == fail_at) return false;
    __CPROVER_havoc_slice(out, 32);
    out[watched] = answers[next_round++];
    return true;
}

int main(void)
{
    count = nondet_byte();
    width = nondet_byte();
    size = nondet_byte();
    start = nondet_byte();
    unsigned end = nondet_byte();
    __CPROVER_assume(count <= 62 && 1 <= width && width <= 8 && 1 <= size && size <= 32);
    __CPROVER_assume(start <= end);
    watched = nondet_byte();
    col = nondet_byte();
    __CPROVER_assume(watched < size && col < width);
    selected = nondet_byte();
    __CPROVER_assume(selected < 64);
    fail_at = nondet_u16();
    __CPROVER_havoc_object(&inputs);
    saved = inputs[selected];
    __CPROVER_havoc_object(&answers);
    __CPROVER_havoc_object(&initial);
    next_round = start;
    const RsVerifier v = {.digest = round_digest};
    Machine m = nondet_machine();
    m.v = &v;
    frame = observe_machine(&m);
    uint32_t work = m.result.remaining, spent = m.result.spent;
    bool ok = digest_chain(&m, inputs, count, (RsSpan){initial,size}, start, end, width, final);
    assert(ok == (fail_at < start || fail_at >= end));
    assert(next_round == (ok ? end : fail_at));
    if (ok) {
        if (end > start) assert(final[watched] == answers[end - 1]);
        assert(m.result.remaining == work && m.result.spent == spent);
        check_machine(frame);
    }
}
