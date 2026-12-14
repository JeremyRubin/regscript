#include "machine_frame.h"
#include "../policy.h"

#include <assert.h>

extern uint8_t regscript_policy_small_len(uint16_t n);
extern uint8_t regscript_policy_small_byte(uint16_t n, uint8_t i);
extern uint8_t regscript_policy_truth_byte(uint8_t value, uint8_t last);
extern uint8_t regscript_policy_truth_result(uint8_t op, uint8_t x, uint8_t y);
extern Machine nondet_machine(void);
extern size_t nondet_size(void);
extern uint8_t nondet_u8(void);
extern bool nondet_bool(void);

static uint8_t left[RS_VALUE_BYTES], right[RS_VALUE_BYTES], selectors[2];
static size_t left_len, right_len, left_witness, right_witness, watched, destination;
static bool left_true, right_true, equal_bytes, left_ok, right_ok, write_ok, wrote;
static size_t expected_len;
static uint8_t expected_byte;

/* These two shapes partition all inputs. True has a witnessing byte. False
   is zero throughout, except for an optional negative sign in the last byte. */
static void truth_input(uint8_t *bytes, size_t len, bool truth, size_t witness)
{
    if (truth) {
        __CPROVER_assume(witness < len &&
            regscript_policy_truth_byte(bytes[witness], witness + 1 == len));
    } else {
        __CPROVER_array_set(bytes, (uint8_t)0);
        if (len && nondet_bool()) bytes[len - 1] = 0x80;
    }
}

static MachineFrame frame;

bool rs_operand(Machine *m, Reader *r, RsSpan *out)
{
    assert(m == frame.machine);
    assert(r->pos < r->bytes.len && r->pos < 2);
    size_t at = r->pos++;
    assert(r->bytes.data[at] == selectors[at]);
    if (!at) {
        *out = (RsSpan){left, left_len};
        return left_ok;
    }
    *out = (RsSpan){right, right_len};
    return right_ok;
}

/* Model the standard-library comparison at the specified operands. */
int memcmp(const void *a, const void *b, size_t n)
{
    assert(a == left && b == right && n == left_len && n == right_len && n > 0);
    return equal_bytes ? 0 : 1;
}

bool rs_write_value(Machine *m, unsigned dst, RsSpan value)
{
    assert(m == frame.machine);
    assert(!wrote && dst == destination && value.len == expected_len);
    wrote = true;
    if (watched < value.len) assert(value.data[watched] == expected_byte);
    return write_ok;
}

int main(void)
{
    bool binary = CHECK_OP == P_EQUAL || CHECK_OP == P_BOOLAND || CHECK_OP == P_BOOLOR;
    bool truth = CHECK_OP == P_TRUTH || CHECK_OP == P_NOT || CHECK_OP == P_VERIFY ||
                 CHECK_OP == P_BOOLAND || CHECK_OP == P_BOOLOR;
    left_len = nondet_size();
    right_len = binary ? nondet_size() : 0;
    __CPROVER_assume(left_len <= sizeof(left) && right_len <= sizeof(right));
    __CPROVER_havoc_object(&left);
    __CPROVER_havoc_object(&right);
    __CPROVER_havoc_object(&selectors);
    left_witness = nondet_size();
    right_witness = nondet_size();
    left_true = nondet_bool();
    right_true = nondet_bool();
    if (truth) {
        truth_input(left, left_len, left_true, left_witness);
        if (binary) truth_input(right, right_len, right_true, right_witness);
    }
    equal_bytes = nondet_bool();
    bool result = CHECK_OP == P_EQUAL
        ? left_len == right_len && (!left_len || equal_bytes)
        : regscript_policy_truth_result(CHECK_OP, left_true, right_true);
    Machine m = nondet_machine();
    m.deques = NULL;
    __CPROVER_assume((unsigned)m.main_count + m.alt_count <= RS_STACK_LIMIT);
    uint32_t remaining = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)remaining + spent <= UINT32_MAX);
    destination = CHECK_OP == P_VERIFY ? 0 : nondet_u8();
    __CPROVER_assume(destination < 16);
    watched = nondet_size();
    left_ok = CHECK_OP == P_DEPTH || nondet_bool();
    right_ok = !binary || nondet_bool();
    write_ok = nondet_bool();
    wrote = false;
    size_t charge = 0;
    if (CHECK_OP == P_SIZE || CHECK_OP == P_DEPTH) {
        uint16_t n = CHECK_OP == P_SIZE ? (uint16_t)left_len : m.main_count;
        expected_len = regscript_policy_small_len(n);
        expected_byte = regscript_policy_small_byte(n, (uint8_t)watched);
    } else if (CHECK_OP == P_MOVE) {
        expected_len = left_len;
        if (watched < left_len) expected_byte = left[watched];
        charge = (left_len + 7) / 8;
    } else {
        expected_len = result ? 1 : 0;
        expected_byte = 1;
        size_t bytes = CHECK_OP == P_EQUAL ? (left_len > right_len ? left_len : right_len)
                                           : left_len + right_len;
        charge = (bytes + 7) / 8;
    }
    Reader r = {{selectors, CHECK_OP == P_DEPTH ? 0u : (binary ? 2u : 1u)}, 0};
    frame = observe_machine(&m);
    bool ok = rs_policy_op(&m, &r, CHECK_OP, (unsigned)destination);
    bool ready = left_ok && right_ok && charge <= remaining;
    assert(wrote == (CHECK_OP != P_VERIFY && ready));
    assert(ok == (ready && (CHECK_OP == P_VERIFY ? result : write_ok)));
    if (ok) {
        check_machine(frame);
        assert(r.pos == r.bytes.len);
        assert(m.result.remaining == remaining - charge && m.result.spent == spent + charge);
    }
}
