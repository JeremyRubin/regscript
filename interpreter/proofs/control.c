#include "machine_frame.h"
#include "../verify.c"
#include <assert.h>

extern uint8_t regscript_branch_choice(uint16_t, uint8_t);
extern uint16_t regscript_repeat_charge(uint8_t, uint8_t);
extern uint16_t regscript_next_ordinal(uint8_t, uint8_t);
extern Machine nondet_machine(void);
extern uint64_t nondet_size(void);
extern uint32_t nondet_u32(void);
extern uint8_t nondet_u8(void);
extern uint16_t nondet_u16(void);
extern bool nondet_bool(void);

static uint8_t condition[RS_VALUE_BYTES], selector;
static uint16_t length;
static bool available, read_operand;
static MachineFrame frame;

bool rs_source(Machine *m, uint8_t sel, RsSpan *out)
{
    assert(m == frame.machine);
    assert(sel == selector && !read_operand);
    read_operand = true;
    *out = (RsSpan){condition, length};
    return available;
}

int main(void)
{
    Machine m = nondet_machine();
    const uint32_t balance = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)balance + spent <= UINT32_MAX);
    const uint32_t pos = nondet_u32(), end = nondet_u32();
    __CPROVER_assume(pos <= end && end <= MAX_WITNESS);
    Reader r = {{NULL, end}, pos};
    Frame f;
    bool scan = nondet_bool();
    frame = observe_machine(&m);
    if (nondet_bool()) {
        uint64_t yes = nondet_size(), no = nondet_size();
        length = nondet_u16();
        __CPROVER_assume(length <= sizeof(condition));
        __CPROVER_havoc_object(&condition);
        available = nondet_bool();
        selector = nondet_u8();
        uint8_t arm = scan ? 1 : regscript_branch_choice(length, condition[0]);
        bool fits = yes <= end - pos && no <= end - pos - yes;
        bool ok = enter_branch(&m, &r, &f, selector, yes, no, scan);
        assert(ok == (fits && (scan || available) && arm <= 1));
        assert(read_operand == (fits && !scan));
        check_machine(frame);
        assert(m.result.remaining == balance && m.result.spent == spent);
        if (ok) {
            assert(f.visits_left == 0 && f.parent_end == end && f.resume == pos + yes + no);
            assert(r.pos == (arm ? pos : pos + yes));
            assert(r.bytes.len == (arm ? pos + yes : f.resume));
        }
    } else if (nondet_bool()) {
        uint8_t count = nondet_u8(), len = nondet_u8(), ord = nondet_u8();
        uint8_t saved = m.ordinal, saved_ord = ord;
        __CPROVER_assume(len <= end - pos);
        uint16_t charge = regscript_repeat_charge(count, len);
        bool ok = scan || charge_repeat(&m, count, len);
        if (ok) enter_repeat(&m, &r, &f, &ord, count, len, scan);
        assert(ok == (scan || (charge != UINT16_MAX && charge <= balance)));
        if (!ok || scan || (!FRAME_FIELD(frame, in_loop) && !FRAME_FIELD(frame, ordinal)))
            check_machine(frame);
        if (!ok || scan) assert(ord == saved_ord);
        if (!ok) assert(m.result.remaining == balance && m.result.spent == spent);
        if (ok) {
            assert(f.parent_end == end && f.resume == pos + len && r.pos == pos);
            assert(f.repeat_len == len && f.outer_ordinal == saved && r.bytes.len == f.resume);
            assert(f.visits_left == (scan ? 1 : count));
            assert(scan || (m.in_loop && m.ordinal == 0 && ord == 0));
            assert(m.result.remaining == balance - (scan ? 0 : charge));
            assert(m.result.spent == spent + (scan ? 0 : charge));
        }
    } else {
        uint8_t count = nondet_u8(), current = nondet_u8(), len = nondet_u8();
        __CPROVER_assume(count >= 2 && current < count && len <= end);
        f = (Frame){.visits_left = count - current, .resume = end, .repeat_len = len};
        uint8_t ordinal = current;
        bool again = next_repeat(&f, &ordinal, &m, &r);
        uint16_t expected = regscript_next_ordinal(count, current);
        assert(again == (expected != 256));
        assert(f.visits_left == count - current - 1);
        if (!again || !FRAME_FIELD(frame, ordinal)) check_machine(frame);
        assert(m.result.remaining == balance && m.result.spent == spent);
        if (again) {
            assert(ordinal == expected && m.ordinal == expected && r.pos == end - len);
        } else {
            assert(r.pos == pos && ordinal == current);
        }
    }
}
