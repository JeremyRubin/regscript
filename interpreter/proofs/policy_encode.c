#include "machine_frame.h"
#include "../policy.c"

#include <assert.h>

extern uint8_t regscript_policy_word_negative(uint64_t bits);
extern uint64_t regscript_policy_word_magnitude(uint64_t bits);
extern uint8_t regscript_policy_word_tail(uint64_t m);
extern uint8_t regscript_policy_word_digit(uint64_t m, uint8_t negative);
extern uint8_t regscript_policy_word_sign(uint8_t negative);
extern uint64_t nondet_u64(void);
extern size_t nondet_size(void);
extern unsigned nondet_unsigned(void);
extern bool nondet_bool(void);

extern Machine nondet_machine(void);

static MachineFrame frame;
static uint8_t oracle[9];
static size_t length, watched;
static unsigned destination;
static bool wrote, write_ok;

bool rs_write_value(Machine *m, unsigned dst, RsSpan v)
{
    assert(m == frame.machine);
    assert(!wrote && dst == destination && v.len == length);
    wrote = true;
    if (watched < length) assert(v.data[watched] == oracle[watched]);
    return write_ok;
}

int main(void)
{
    uint64_t bits = nondet_u64();
    bool negative = regscript_policy_word_negative(bits);
    uint64_t magnitude = regscript_policy_word_magnitude(bits);
    length = 0;
    if (bits) {
        for (;;) {
            uint8_t width = regscript_policy_word_tail(magnitude);
            oracle[length++] = regscript_policy_word_digit(magnitude, negative);
            if (width != 0) {
                if (width == 2) oracle[length++] = regscript_policy_word_sign(negative);
                break;
            }
            magnitude /= 256;
        }
    }
    watched = nondet_size();
    destination = nondet_unsigned();
    write_ok = nondet_bool();
    wrote = false;
    Machine m = nondet_machine();
    uint32_t work = m.result.remaining, spent = m.result.spent;
    frame = observe_machine(&m);
    bool ok = put_word(&m, destination, bits);
    assert(wrote && ok == write_ok);
    check_machine(frame);
    assert(m.result.remaining == work && m.result.spent == spent);
}
