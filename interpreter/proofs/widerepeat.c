#include "../widerepeat.h"
#include <assert.h>

extern uint8_t nondet_byte(void);
extern uint32_t nondet_u32(void);

int main(void)
{
    uint8_t bytes[3] = {nondet_byte(), nondet_byte(), nondet_byte()};
    uint32_t available = nondet_u32();
    __CPROVER_assume(available <= 4000000u);
    /* Only the header is read. The rest of the current range contributes
       its logical size and is fetched by the walker after admission. */
    Reader reader = {{bytes, available}, 0};
    uint32_t length = 0;
    uint32_t expected = (uint32_t)bytes[0] | ((uint32_t)bytes[1] << 8) |
                        ((uint32_t)bytes[2] << 16);
    bool ok = rs_read_widerepeat(&reader, &length);
    assert(ok == (available >= 3u && expected >= 256u && expected <= available - 3u));
    assert(reader.pos == (available >= 3u ? 3u : 0u));
    if (ok) {
        assert(length == expected);
        assert(reader.pos + length <= available);
    }
}
