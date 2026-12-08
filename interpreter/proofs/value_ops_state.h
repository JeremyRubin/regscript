#ifndef REGSCRIPT_PROOF_VALUE_STATE_H
#define REGSCRIPT_PROOF_VALUE_STATE_H

#include "../internal.h"
#include <assert.h>
#include <stddef.h>

extern Machine nondet_machine(void);
extern size_t nondet_probe(void);

typedef struct {
    uint32_t work, spent;
    size_t probe;
    uint8_t before;
} ValueState;

/* Source resolution and the observed destination action have independent
   contracts. Check the decoded handler's own state effect between them. */
static ValueState observe_state(const Machine *m)
{
    ValueState state = {m->result.remaining, m->result.spent, nondet_probe(), 0};
    __CPROVER_assume((uint64_t)state.work + state.spent <= UINT32_MAX);
    __CPROVER_assume(state.probe < sizeof(*m));
    state.before = ((const uint8_t *)m)[state.probe];
    return state;
}

static void check_state(const Machine *m, ValueState state, size_t cost)
{
    assert(m->result.remaining == state.work - cost && m->result.spent == state.spent + cost);
    size_t spent = offsetof(Machine, result) + offsetof(RsResult, spent);
    size_t remaining = offsetof(Machine, result) + offsetof(RsResult, remaining);
    if ((state.probe < spent || state.probe >= spent + sizeof(m->result.spent)) &&
        (state.probe < remaining || state.probe >= remaining + sizeof(m->result.remaining)))
        assert(((const uint8_t *)m)[state.probe] == state.before);
}

#endif
