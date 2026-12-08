#include "../verify.c"
#include "machine_frame.h"
#include <assert.h>
#include <stdlib.h>

extern uint8_t regscript_read_fits(uint32_t, uint64_t, uint8_t);
extern size_t nondet_size(void);
extern uint8_t nondet_u8(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);

int main(void)
{
    size_t program_size = nondet_size(), pc = nondet_size();
    size_t stream_size = nondet_size(), cursor = nondet_size();
    __CPROVER_assume(pc <= program_size && program_size <= MAX_WITNESS);
    __CPROVER_assume(cursor <= stream_size && stream_size <= MAX_WITNESS);
    uint8_t *code = malloc(program_size), *stream = malloc(stream_size);
    uint8_t dst = nondet_u8() & 15, count = nondet_u8();
    __CPROVER_assume(dst < RS_REGISTERS);
    if (program_size) {
        assert(code);
        __CPROVER_havoc_object(code);
    }
    if (stream_size) {
        assert(stream);
        __CPROVER_havoc_object(stream);
    }
    size_t left = program_size - pc;
    if (left) code[pc] = dst;
    if (left >= 2) code[pc + 1] = count;

    Machine m = nondet_machine();
    m.w = rs_workspace_create_memory(0);
    assert(m.w);
    m.stream = (Reader){{stream, stream_size}, cursor};
    uint32_t work = m.result.remaining, spent = m.result.spent, dispatches = m.result.dispatches;
    __CPROVER_assume((uint64_t)spent + work <= UINT32_MAX && dispatches <= spent);
    RsSpan program = {code, program_size};
    WalkState state;
    start_walk(&state, program);
    assert(state.reader.pos == 0 && state.depth == 0 && state.loops == 0);
    state.reader.pos = pc;
    bool scan = nondet_bool();
    size_t wi = nondet_size(), mi = nondet_size();
    __CPROVER_assume(wi < sizeof(*m.w) + RS_REGISTERS * RS_VALUE_BYTES && mi < sizeof(m));
    uint8_t old_w = ((uint8_t *)m.w)[wi], old_m = ((uint8_t *)&m)[mi];
    size_t pi = nondet_size(), si = nondet_size();
    uint8_t old_code = pi < program_size ? code[pi] : 0;
    uint8_t old_stream = si < stream_size ? stream[si] : 0;
    bool fits = left >= 2 && regscript_read_fits(work, stream_size - cursor, count);
    bool advance = scan ? left >= 2 : fits;

    Outcome result = walk_step(&m, program, scan, NULL, &state);
    assert(result == (!left ? COMPLETE : advance ? WALK_MORE : INVALID));
    if (pi < program_size) assert(code[pi] == old_code);
    if (si < stream_size) assert(stream[si] == old_stream);
    assert(state.reader.bytes.data == code && state.reader.bytes.len == program_size);
    assert(state.depth == 0 && state.loops == 0);
    if (advance || !left) assert(state.reader.pos == pc + (advance ? 2 : 0));
    if (!left || scan || fits) {
        bool written = !scan && fits;
        assert(m.stream.bytes.data == stream && m.stream.bytes.len == stream_size);
        assert(m.stream.pos == cursor + (written ? count : 0));
        assert(m.result.remaining == work - written && m.result.spent == spent + written &&
               m.result.dispatches == dispatches + written);
        MachineFrame observed = {&m, mi, old_m};
        if (!written || (!FRAME_FIELD(observed, stream.pos) && !FRAME_FIELD(observed, result.remaining) &&
                         !FRAME_FIELD(observed, result.spent) && !FRAME_FIELD(observed, result.dispatches)))
            check_machine(observed);
        size_t slot = offsetof(RsWorkspace, payload) + dst * RS_VALUE_BYTES;
        size_t size_field = offsetof(RsWorkspace, length) + dst * sizeof(m.w->length[0]);
        if (written) assert(m.w->length[dst] == count);
        if (written && wi >= slot && wi < slot + count) {
            assert(((uint8_t *)m.w)[wi] == stream[cursor + (wi - slot)]);
        } else if (!written || wi < size_field || wi >= size_field + sizeof(m.w->length[0])) {
            assert(((uint8_t *)m.w)[wi] == old_w);
        }
    }
    rs_workspace_destroy(m.w);
    free(code);
    free(stream);
}

/* The base READ is the sole executable opcode in the induction family. */
void other_family(void)
{
    assert(0);
    __CPROVER_assume(0);
}
