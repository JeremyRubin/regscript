#include "../internal.h"
#include <assert.h>
#include <stdlib.h>

extern uint8_t regscript_span_fits(uint64_t, uint64_t, uint64_t);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern bool nondet_bool(void);

int main(void)
{
    size_t length = nondet_u32(), cursor = nondet_u32(), n = nondet_u64();
    __CPROVER_assume(cursor <= length && length <= 4000000);
    uint8_t *bytes = malloc(length);
    assert(!length || bytes);
    Reader r = {{bytes,length},cursor};
    RsSpan span = {NULL,0};
    bool output = nondet_bool();
    bool ok = rs_take(&r, n, output ? &span : NULL);
    assert(ok == regscript_span_fits(length, cursor, n));
    assert(r.pos == (ok ? cursor + n : cursor) && r.bytes.data == bytes && r.bytes.len == length);
    if (ok && output) {
        assert(span.len == n && span.data == (bytes ? bytes + cursor : NULL));
        uint32_t i = nondet_u32();
        if (i < n) assert(span.data[i] == bytes[cursor + i]);
    }
    free(bytes);
}
