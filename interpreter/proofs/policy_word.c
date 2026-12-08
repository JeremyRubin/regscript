#include "../policy.c"

#include <assert.h>

extern uint64_t regscript_policy_append_digit(uint64_t acc, uint8_t b);
extern uint8_t regscript_policy_word_fits(uint8_t negative, uint64_t magnitude);
extern uint64_t regscript_policy_finish_word(uint8_t negative, uint64_t magnitude);
extern size_t nondet_size(void);

int main(void)
{
    uint8_t bytes[RS_VALUE_BYTES];
    __CPROVER_havoc_object(&bytes);
    size_t len = nondet_size();
    __CPROVER_assume(len <= sizeof(bytes));
    uint64_t bits, oracle = 0;
    bool ok = word((RsSpan){bytes, len}, &bits);
    bool fits = len <= 9;
    if (fits && len) {
        uint8_t top = bytes[len - 1];
        bool negative = top >= 128;
        uint64_t magnitude = top % 128;
        fits = len < 9 || !magnitude;
        if (fits) {
            for (size_t i = len - 1; i > 0; --i)
                magnitude = regscript_policy_append_digit(magnitude, bytes[i - 1]);
            fits = regscript_policy_word_fits(negative, magnitude);
            oracle = regscript_policy_finish_word(negative, magnitude);
        }
    }
    assert(ok == fits);
    if (ok) assert(bits == oracle);
}
