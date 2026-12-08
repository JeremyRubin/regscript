#include "../internal.h"

#include <assert.h>

extern uint16_t regscript_verify_equal_charge(uint16_t a, uint16_t b);
extern size_t nondet_size(void);
extern uint8_t nondet_byte(void);
extern uint32_t nondet_work(void);
extern bool nondet_bool(void);

static RsSpan left, right;
static uint8_t destination, selector;
static bool left_ok, right_ok, equal;
static unsigned lookups;

static bool resolve(Machine *m, uint8_t sel, RsSpan *out)
{
    (void)m;
    if (lookups++ == 0) {
        assert(sel == destination);
        if (left_ok) *out = left;
        return left_ok;
    }
    assert(lookups == 2 && sel == selector && selector != 255);
    if (right_ok) *out = right;
    return right_ok;
}

/* C11 memcmp is zero exactly when all n bytes agree. Its two call
   arguments and length are checked at the library boundary. */
static int compare_bytes(const void *a, const void *b, size_t n)
{
    assert(a == left.data && b == right.data && n == left.len && n == right.len && n > 0);
    return equal ? 0 : 1;
}

#define rs_source resolve
#define memcmp compare_bytes
#include "../values.c"

int main(void)
{
    uint8_t a[RS_VALUE_BYTES], b[RS_VALUE_BYTES], args[257];
    destination = nondet_byte();
    selector = nondet_byte();
    __CPROVER_assume(destination < RS_REGISTERS);
    size_t alen = nondet_size(), blen = nondet_size();
    __CPROVER_assume(alen <= sizeof(a) && blen <= sizeof(b));
    args[0] = selector;
    if (selector == 255) {
        __CPROVER_assume(blen <= 255);
        args[1] = (uint8_t)blen;
        right = (RsSpan){args + 2, blen};
    } else {
        right = (RsSpan){b, blen};
    }
    left = (RsSpan){a, alen};
    left_ok = nondet_bool();
    right_ok = nondet_bool();
    equal = nondet_bool();
    uint32_t work = nondet_work();
    Machine m = {.result.remaining = work};
    size_t size = selector == 255 ? 2 + blen : 1;
    Reader r = {{args, size}, 0};
    bool ok = rs_base_op(&m, &r, OP_VERIFY_EQUAL, destination);
    uint16_t cost = regscript_verify_equal_charge((uint16_t)alen, (uint16_t)blen);
    bool expected = left_ok && (selector == 255 || right_ok) && work >= cost &&
                    alen == blen && (alen == 0 || equal);
    assert(ok == expected);
    if (ok) {
        assert(m.result.remaining == work - cost && m.result.spent == cost);
        assert(r.pos == size && lookups == (selector == 255 ? 1u : 2u));
    }
}
