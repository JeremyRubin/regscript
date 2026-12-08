#include "../values.c"

#include <assert.h>

extern uint16_t regscript_window_field(uint8_t a, uint8_t b, uint8_t shift, uint8_t width);
extern size_t nondet_size(void);
extern uint8_t nondet_byte(void);

int main(void)
{
    uint8_t data[RS_VALUE_BYTES];
    __CPROVER_havoc_object(&data);
    size_t len = nondet_size(), bit = nondet_size();
    uint8_t width = nondet_byte();
    __CPROVER_assume(len <= sizeof(data) && bit < len * 8);
    __CPROVER_assume(width > 0 && width <= 8 && bit + width <= len * 8);

    size_t i = bit / 8;
    uint8_t next = i + 1 < len ? data[i + 1] : 0;
    uint8_t shift = (uint8_t)(16 - (bit % 8 + width));
    assert(field((RsSpan){data, len}, bit, width) ==
           regscript_window_field(data[i], next, shift, width));
}
