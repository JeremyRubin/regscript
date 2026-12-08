#include "../verify.c"
#include <assert.h>

extern uint8_t regscript_short_scan(uint8_t, uint8_t, uint8_t);
extern uint8_t nondet_byte(void);

int main(void)
{
    uint8_t bytes[] = {nondet_byte(), nondet_byte()};
    uint8_t length = nondet_byte();
    __CPROVER_assume(length <= sizeof(bytes));
    Machine m = {0};
    Outcome result = walk(&m, (RsSpan){bytes, length}, true, NULL);
    uint8_t tag = result == INVALID ? 0 : result == COMPLETE ? 1 : 2;
    assert(tag == regscript_short_scan(length, bytes[0], bytes[1]));
}
