#include "../verify.c"
#include <assert.h>
#include <stdlib.h>

extern uint16_t regscript_header_action(uint8_t, uint8_t, uint8_t);
extern uint8_t nondet_u8(void);
extern uint32_t nondet_u32(void);
extern size_t nondet_size(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);
extern Reader nondet_reader(void);

static Machine machine;
static WalkState state;
static RsSpan program;
static uint32_t pc, end, work, spent, dispatches;
static uint8_t header, kind;
static uint16_t action;
static bool called, handler_ok;
static size_t mi, si, wi;
static uint8_t old_machine, old_control, old_workspace, after_machine, after_state, after_workspace;
static RsWorkspace *workspace;

static bool field(size_t i, size_t start, size_t width)
{
    return i >= start && i - start < width;
}

#define IN_FIELD(i, type, member) field((i), offsetof(type, member), sizeof(((type *)0)->member))

/* Check the caller's state at the call boundary. The arbitrary post-state
   represents effects of the selected handler, even when it returns false. */
static bool handler(Machine *m, Reader *r, uint32_t next)
{
    assert(!called && m == &machine && r == &state.reader && m->w == workspace);
    called = true;
    assert(r->bytes.data == program.data && r->bytes.len == end && r->pos == next);
    assert(work > 0 && m->result.remaining == work - 1 && m->result.spent == spent + 1 &&
           m->result.dispatches == dispatches + 1);
    if (!IN_FIELD(mi, Machine, result.spent) && !IN_FIELD(mi, Machine, result.remaining) &&
        !IN_FIELD(mi, Machine, result.dispatches)) assert(((uint8_t *)m)[mi] == old_machine);
    if (!IN_FIELD(si, WalkState, reader.pos)) assert(((uint8_t *)&state)[si] == old_control);
    assert(((uint8_t *)workspace)[wi] == old_workspace);

    *m = nondet_machine();
    *r = nondet_reader();
    ((uint8_t *)workspace)[wi] = nondet_u8();
    after_machine = ((uint8_t *)m)[mi];
    after_state = ((uint8_t *)&state)[si];
    after_workspace = ((uint8_t *)workspace)[wi];
    return handler_ok;
}

bool rs_base_op(Machine *m, Reader *r, unsigned op, unsigned dst)
{
    assert(action == 2 && op == header >> 4 && dst == (header & 15));
    return handler(m, r, pc + 1);
}

bool rs_policy_op(Machine *m, Reader *r, unsigned k, unsigned dst)
{
    assert(action >= 4 && action <= 10 && action != 9);
    assert(k == kind && dst == (header & 15));
    return handler(m, r, pc + 2);
}

bool route_site(Machine *m, Reader *r, RsSpan leaf, uint32_t pos, const uint8_t ordinals[MAX_REPEAT])
{
    assert(action == 11 && leaf.data == program.data && leaf.len == program.len &&
           pos == pc && ordinals == state.ordinals);
    return handler(m, r, pc + 2);
}

int main(void)
{
    uint32_t size = nondet_u32();
    pc = nondet_u32();
    end = nondet_u32();
    __CPROVER_assume(pc < end && end <= size && size <= RS_MAX_WITNESS);
    uint8_t *bytes = malloc(size);
    assert(bytes);
    __CPROVER_havoc_object(bytes);
    program = (RsSpan){bytes, size};
    header = bytes[pc];
    bool has_kind = pc + 1 < end;
    kind = has_kind ? bytes[pc + 1] : 0;
    action = regscript_header_action(header, kind, has_kind);
    /* IF has action 9. Unconditional policy markers have action 12. For
       LOADCURVE the ordinary call also covers arguments preflight rejects. */
    __CPROVER_assume(action == 2 || (action >= 4 && action <= 11 && action != 9));

    __CPROVER_havoc_object(&state);
    state.reader = (Reader){{bytes, end}, pc};
    __CPROVER_assume(state.loops <= MAX_REPEAT && state.depth >= state.loops &&
                     state.depth - state.loops <= MAX_IF);
    size_t ws = nondet_size();
    __CPROVER_assume(ws >= sizeof(*workspace) && ws <=
        sizeof(*workspace) + (RS_REGISTERS + RS_STACK_LIMIT) * RS_VALUE_BYTES);
    workspace = malloc(ws);
    assert(workspace);
    machine = nondet_machine();
    machine.deques = NULL;
    machine.w = workspace;
    work = machine.result.remaining;
    spent = machine.result.spent;
    dispatches = machine.result.dispatches;
    __CPROVER_assume(!work || (spent < UINT32_MAX && dispatches < UINT32_MAX));
    mi = nondet_size();
    si = nondet_size();
    wi = nondet_size();
    __CPROVER_assume(mi < sizeof(machine) && si < sizeof(state) && wi < ws);
    old_machine = ((uint8_t *)&machine)[mi];
    old_control = ((uint8_t *)&state)[si];
    old_workspace = ((uint8_t *)workspace)[wi];
    handler_ok = nondet_bool();

    Outcome outcome = walk_header(&machine, program, false, NULL, &state);
    assert(called == (work > 0));
    assert(outcome == (called && handler_ok ? COMPLETE : INVALID));
    if (called) {
        assert(((uint8_t *)&machine)[mi] == after_machine);
        assert(((uint8_t *)&state)[si] == after_state);
        assert(((uint8_t *)workspace)[wi] == after_workspace);
    } else {
        assert(state.reader.pos == pc + 1 && ((uint8_t *)&machine)[mi] == old_machine);
        if (!IN_FIELD(si, WalkState, reader.pos)) assert(((uint8_t *)&state)[si] == old_control);
        assert(((uint8_t *)workspace)[wi] == old_workspace);
    }
    free(bytes);
    free(workspace);
}

/* The exported ordinary action predicate excludes both control headers. */
void unexpected_control(void)
{
    assert(0);
    __CPROVER_assume(0);
}
