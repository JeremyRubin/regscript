#include "../policy.c"
#include <assert.h>

extern uint8_t regscript_timelock_allowed(uint8_t, uint32_t, uint32_t, uint32_t, uint64_t);
extern uint32_t nondet_u32(void);
extern uint16_t nondet_u16(void);
extern uint8_t nondet_byte(void);

int main(void)
{
    const uint8_t modes[] = {P_ABS_HEIGHT, P_ABS_TIME, P_REL_BLOCKS, P_REL_TIME512};
    uint8_t mode = modes[nondet_byte() % 4];
    uint8_t bytes[RS_VALUE_BYTES];
    size_t n = nondet_u16();
    __CPROVER_assume(n <= sizeof(bytes));
    __CPROVER_havoc_object(&bytes);
    RsVerifier v = {.version = nondet_u32(), .lock_time = nondet_u32(), .sequence = nondet_u32()};

    /* A nonnegative Script number needs the smallest width whose sign bit
       lies above its magnitude. Zero uses the empty string. */
    uint64_t amount = 0;
    for (size_t i = 0; i < n && i < 5; ++i)
        amount |= (uint64_t)bytes[i] << (8 * i);
    size_t width = 0;
    for (uint64_t k = amount; k; k >>= 8) ++width;
    if (width && (amount >> (8 * (width - 1))) >= 128) ++width;
    bool expected = n == width && n <= 5 &&
        regscript_timelock_allowed(mode, v.version, v.lock_time, v.sequence, amount);
    assert(timelock(&v, mode, (RsSpan){bytes, n}) == expected);
}
