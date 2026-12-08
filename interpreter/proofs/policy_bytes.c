#include "machine_frame.h"
#include "../policy.h"

#include <assert.h>
#include <stddef.h>

/* Operand lookup and destination writes are the interface to the cell
   store. Each successful lookup supplies an arbitrary valid value. */
extern uint8_t regscript_policy_byte_at(uint8_t op, uint8_t a, uint8_t b);
extern Machine nondet_machine(void);
extern size_t nondet_size(void);
extern uint8_t nondet_u8(void);
extern bool nondet_bool(void);

static uint8_t left[RS_VALUE_BYTES], right[RS_VALUE_BYTES], selectors[2];
static size_t left_len, right_len, output_len, watched, destination;
static uint8_t expected_byte;
static bool left_ok, right_ok, write_ok, wrote;

static MachineFrame frame;

bool rs_operand(Machine *m, Reader *r, RsSpan *out)
{
    assert(m == frame.machine);
    assert(r->pos < r->bytes.len && r->pos < 2);
    size_t at = r->pos++;
    assert(r->bytes.data[at] == selectors[at]);
    if (at == 0) {
        *out = (RsSpan){left, left_len};
        return left_ok;
    }
    *out = (RsSpan){right, right_len};
    return right_ok;
}

bool rs_write_value(Machine *m, unsigned dst, RsSpan value)
{
    assert(m == frame.machine);
    assert(!wrote && dst == destination && value.len == output_len);
    wrote = true;
    if (watched < value.len) assert(value.data[watched] == expected_byte);
    return write_ok;
}

int main(void)
{
    bool binary = CHECK_OP == P_XOR || CHECK_OP == P_AND || CHECK_OP == P_OR;
    left_len = nondet_size();
    right_len = binary ? nondet_size() : 0;
    __CPROVER_assume(left_len <= sizeof(left) && right_len <= sizeof(right));
    __CPROVER_havoc_object(&left);
    __CPROVER_havoc_object(&right);
    __CPROVER_havoc_object(&selectors);
    output_len = left_len > right_len ? left_len : right_len;
    watched = nondet_size();
    if (watched < output_len) {
        size_t i = CHECK_OP == P_BYTEREV ? left_len - 1 - watched : watched;
        uint8_t a = i < left_len ? left[i] : 0;
        uint8_t b = watched < right_len ? right[watched] : 0;
        expected_byte = regscript_policy_byte_at(CHECK_OP, a, b);
    }
    destination = nondet_u8();
    __CPROVER_assume(destination < 16);
    left_ok = nondet_bool();
    right_ok = !binary || nondet_bool();
    write_ok = nondet_bool();
    wrote = false;
    Reader r = {{selectors, binary ? 2u : 1u}, 0};
    Machine m = nondet_machine();
    uint32_t remaining = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)remaining + spent <= UINT32_MAX);
    size_t charge = (left_len + right_len + 7) / 8;
    frame = observe_machine(&m);
    bool ok = rs_policy_op(&m, &r, CHECK_OP, (unsigned)destination);
    assert(wrote == (left_ok && right_ok && charge <= remaining));
    assert(ok == (wrote && write_ok));
    if (ok) {
        check_machine(frame);
        assert(r.pos == r.bytes.len);
        assert(m.result.remaining == remaining - charge && m.result.spent == spent + charge);
    }
}
