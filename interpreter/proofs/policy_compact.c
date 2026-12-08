#include "machine_frame.h"
#include "../policy.h"

#include <assert.h>
#include <stddef.h>
#include <stdlib.h>

/* Keep the actual CompactSize and span readers. Observe writes at the same
   cell boundary as the other decoded policy-handler proofs. */
#define rs_write_value unused_memory_write
#include "../memory.c"
#undef rs_write_value

extern uint32_t regscript_policy_compact_length(uint8_t tag, uint8_t lo, uint8_t hi);
extern Machine nondet_machine(void);
extern size_t nondet_size(void);
extern uint8_t nondet_u8(void);
extern bool nondet_bool(void);

static const uint8_t *expected_data;
static uint32_t size;
static unsigned destination;
static bool write_ok, wrote;

static MachineFrame frame;

bool rs_write_value(Machine *m, unsigned dst, RsSpan value)
{
    assert(m == frame.machine);
    assert(!wrote && dst == destination && value.len == size && value.data == expected_data);
    wrote = true;
    return write_ok;
}

int main(void)
{
    size_t len = nondet_size(), pos = nondet_size();
    __CPROVER_assume(pos <= len && len <= 4000000);
    uint8_t *bytes = malloc(len);
    if (len) {
        assert(bytes != NULL);
        __CPROVER_havoc_object(bytes);
    }
    size_t available = len - pos;
    uint8_t tag = available > 0 ? bytes[pos] : 0;
    uint8_t lo = available > 1 ? bytes[pos + 1] : 0;
    uint8_t hi = available > 2 ? bytes[pos + 2] : 0;
    size = regscript_policy_compact_length(tag, lo, hi);
    size_t width = tag == 253 ? 3u : 1u;
    bool prefix_ok = size <= RS_VALUE_BYTES && width <= available;
    /* CONST's decoded operand ends at its declared payload. ARG may leave
       subsequent witness data in the stream. Include truncation on both. */
    if (CHECK_OP == P_CONST && prefix_ok)
        __CPROVER_assume(available <= width + size);
    bool fits = prefix_ok && size <= available - width;
    if (fits) expected_data = bytes + pos + width;
    write_ok = nondet_bool();
    wrote = false;
    destination = nondet_u8();
    __CPROVER_assume(destination < 16);
    Reader input = {{bytes, len}, pos}, r = {0};
    Machine m = nondet_machine();
    if (CHECK_OP == P_ARG) m.stream = input;
    else r = input;
    uint32_t remaining = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)remaining + spent <= UINT32_MAX);
    size_t charge = (size + 7) / 8;
    frame = observe_machine(&m);
    bool ok = rs_policy_op(&m, &r, CHECK_OP, destination);
    assert(wrote == (fits && charge <= remaining));
    assert(ok == (wrote && write_ok));
    if (ok) {
        if (CHECK_OP != P_ARG || !FRAME_FIELD(frame, stream.pos)) check_machine(frame);
        assert((CHECK_OP == P_ARG ? m.stream.pos : r.pos) == pos + width + size);
        assert(m.result.remaining == remaining - charge && m.result.spent == spent + charge);
    }
    free(bytes);
}
