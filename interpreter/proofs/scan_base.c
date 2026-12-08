#include "../verify.c"
#include <assert.h>
#include <stdlib.h>

extern uint8_t nondet_byte(void);
extern uint32_t nondet_u32(void);
extern uint16_t regscript_base_operand_width(uint8_t, uint8_t, uint8_t, uint8_t);

int main(void)
{
    uint8_t op = nondet_byte();
    __CPROVER_assume(op == OP_READ || op == OP_HASH || op == OP_SLICE || op == OP_JOIN_BITS ||
        op == OP_JOIN || op == OP_PATH || op == OP_DIGITS || op == OP_SUM_ABS ||
        op == OP_VERIFY_EQUAL || op == OP_SIGHASH || op == OP_CHAIN);
    uint32_t end = nondet_u32(), pos = nondet_u32();
    __CPROVER_assume(pos <= end && end <= MAX_WITNESS);
    uint8_t *bytes = malloc(end);
    assert(!end || bytes);
    if (end) __CPROVER_havoc_object(bytes);
    Reader r = {{bytes, end}, pos};
    uint32_t available = end - pos;
    uint16_t width = regscript_base_operand_width(op, available ? bytes[pos] : 0,
        available > 1 ? bytes[pos + 1] : 0, available > 4 ? bytes[pos + 4] : 0);
    Outcome result = scan_base(&r, op);
    assert(result == (width <= available ? COMPLETE : INVALID));
    if (result == COMPLETE) assert(r.pos == pos + width);
    free(bytes);
}
