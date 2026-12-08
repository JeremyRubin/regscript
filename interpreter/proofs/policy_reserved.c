#include "../internal.h"
#include "../policy.h"

#include <assert.h>
#include <stddef.h>

extern uint64_t regscript_debit_remaining(uint32_t remaining, uint64_t charge);
extern size_t nondet_size(void);
extern uint8_t nondet_byte(void);
extern Machine nondet_machine(void);

int main(void)
{
    Machine m = nondet_machine();
    uint32_t remaining = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)remaining + spent <= UINT32_MAX);
    size_t i = nondet_size();
    __CPROVER_assume(i < sizeof(m));
    uint8_t before = ((unsigned char *)&m)[i];
    uint8_t ignored = nondet_byte();
    Reader r = {{&ignored, 1}, 0};
    uint64_t expected = regscript_debit_remaining(remaining, 1);
    bool accepted = debit(&m, 1) && rs_policy_op(&m, &r, CHECK_OP, 0);
    assert(accepted == (expected != UINT64_C(0x100000000)));
    if (accepted) {
        assert(r.pos == 1 && m.result.remaining == expected && m.result.spent == spent + 1);
        size_t rem = offsetof(Machine, result.remaining), cost = offsetof(Machine, result.spent);
        if ((i < rem || i >= rem + sizeof(remaining)) && (i < cost || i >= cost + sizeof(spent)))
            assert(((unsigned char *)&m)[i] == before);
    }
}
