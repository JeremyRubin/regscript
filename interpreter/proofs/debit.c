#include "../internal.h"

#include <assert.h>
#include <stddef.h>

extern uint64_t regscript_debit_remaining(uint32_t remaining, uint64_t charge);
extern size_t nondet_size(void);
extern Machine nondet_machine(void);

int main(void)
{
    Machine machine = nondet_machine();
    size_t charge = nondet_size();
    uint32_t remaining = machine.result.remaining;
    uint32_t spent = machine.result.spent;
    uint64_t budget = (uint64_t)spent + remaining;
    __CPROVER_assume(budget <= UINT32_MAX);

    /* Observe any byte outside the two counters that debit may change. */
    size_t i = nondet_size();
    __CPROVER_assume(i < sizeof(machine));
    unsigned char *bytes = (unsigned char *)&machine;
    unsigned char before = bytes[i];

    uint64_t expected = regscript_debit_remaining(remaining, charge);
    bool accepted = debit(&machine, charge);
    assert(accepted == (expected != UINT64_C(0x100000000)));
    if (accepted) {
        assert(machine.result.remaining == expected);
        assert((uint64_t)machine.result.spent + machine.result.remaining == budget);
    } else {
        assert(machine.result.remaining == remaining);
        assert(machine.result.spent == spent);
    }

    size_t rem_off = offsetof(Machine, result.remaining);
    size_t spent_off = offsetof(Machine, result.spent);
    if ((i < rem_off || i >= rem_off + sizeof(remaining)) &&
        (i < spent_off || i >= spent_off + sizeof(spent)))
        assert(bytes[i] == before);
}
