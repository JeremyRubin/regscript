#include "../policy.c"

#include <assert.h>

extern uint64_t nondet_u64(void);
extern uint64_t regscript_policy_product_high(uint64_t x, uint64_t y);

int main(void)
{
    uint64_t x = nondet_u64(), y = nondet_u64();
    assert(product_high(x, y) == regscript_policy_product_high(x, y));
}
