#include "../internal.h"
#include "../policy.h"

#include <assert.h>
#include <stddef.h>

#define rs_operand unused_concrete_operand
#define rs_write_value unused_concrete_write
#include "../memory.c"
#undef rs_operand
#undef rs_write_value

extern uint8_t nondet_byte(void);
extern unsigned nondet_uint(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);
extern uint32_t regscript_curve_load_cost(uint8_t);
extern uint32_t regscript_schnorr_cost(uint8_t, uint8_t);

static uint8_t encoded[2 + 6 * 255], selectors[3], values[3][520], dest;
static RsSpan operands[3];
static bool readable[3], writable, valid, operational;
static unsigned reads, writes, calls, width;
static Machine *machine;

bool rs_operand(Machine *m, Reader *r, RsSpan *out)
{
    assert(m == machine && reads < 3);
    uint8_t sel;
    bool ok = rs_byte(r, &sel);
    assert(ok && sel == selectors[reads]);
    *out = operands[reads];
    return readable[reads++];
}

bool rs_write_value(Machine *m, unsigned dst, RsSpan value)
{
    assert(m == machine && dst == dest && writes == 0);
    assert(value.len == (unsigned)valid);
    if (valid) assert(value.data[0] == 1);
    ++writes;
    return writable;
}

static bool schnorr(void *user, const RsCurve *domain, RsSpan pk, RsSpan sig,
                    RsSpan msg, bool *result)
{
    (void)user;
    assert(calls == 0 && domain == &machine->curve);
    assert(pk.data == operands[0].data && pk.len == operands[0].len);
    assert(sig.data == operands[1].data && sig.len == operands[1].len);
    assert(msg.data == operands[2].data && msg.len == operands[2].len);
    *result = valid;
    ++calls;
    return operational;
}

static bool validate(void *user, RsSpan descriptor)
{
    (void)user;
    assert(calls == 0 && descriptor.data == encoded && descriptor.len == 1 + 6 * width);
    ++calls;
    return valid;
}

int main(void)
{
    Machine m = nondet_machine();
    machine = &m;
    const RsVerifier v = {.domain = validate, .schnorr = schnorr};
    m.v = &v;
    uint32_t work = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    valid = nondet_bool();
    size_t watched = nondet_uint();
    __CPROVER_assume(watched < sizeof(m));

#ifdef CHECK_LOADCURVE
    __CPROVER_havoc_object(&encoded);
    width = nondet_byte();
    encoded[0] = (uint8_t)width;
    encoded[1] = nondet_byte();
    if (!width) __CPROVER_assume(encoded[1] <= 1);
    uint8_t before = ((uint8_t *)&m)[watched];
    Reader args = {{encoded, width ? 1 + 6 * width : 2}, 0};
    uint32_t extra = width ? regscript_curve_load_cost((uint8_t)width) : 0;
    bool shape = width <= 66 && (!width || encoded[1] != 0);
    bool ready = shape && work >= extra + 1;
    bool ok = debit(&m, 1) && rs_policy_op(&m, &args, P_LOADCURVE, 0);
    assert(ok == (ready && (!width || valid)));
    assert(calls == (unsigned)(ready && width));
    if (ok) {
        assert(m.result.remaining == work - extra - 1 && m.result.spent == spent + extra + 1);
        assert(args.pos == args.bytes.len);
        if (width) {
            assert(m.curve.id == -1 && m.curve.width == width);
            assert(m.curve.descriptor.data == encoded && m.curve.descriptor.len == args.pos);
        } else {
            assert(m.curve.id == encoded[1] && m.curve.width == (encoded[1] ? 66u : 32u));
        }
        if ((watched < offsetof(Machine, result) || watched >= offsetof(Machine, result) + sizeof(m.result)) &&
            (watched < offsetof(Machine, curve) || watched >= offsetof(Machine, curve) + sizeof(m.curve)))
            assert(((uint8_t *)&m)[watched] == before);
    }
#else
    __CPROVER_havoc_object(&values);
    uint8_t tag = nondet_byte();
    __CPROVER_assume(tag == 0 || tag == 1 || tag == 255);
    width = tag == 0 ? 32 : tag == 1 ? 66 : nondet_byte();
    __CPROVER_assume(width >= 1 && width <= 66);
    m.curve.id = tag == 255 ? -1 : tag;
    m.curve.width = width;
    uint8_t before = ((uint8_t *)&m)[watched];
    operational = nondet_bool();
    writable = nondet_bool();
    dest = nondet_byte();
    __CPROVER_assume(dest <= 15);
    for (unsigned i = 0; i < 3; ++i) {
        selectors[i] = nondet_byte();
        readable[i] = nondet_bool();
        operands[i] = (RsSpan){values[i], nondet_uint()};
        __CPROVER_assume(operands[i].len <= 520);
    }
    Reader args = {{selectors,3},0};
    uint32_t extra = regscript_schnorr_cost(tag, (uint8_t)width);
    bool available = readable[0] && readable[1] && readable[2];
    bool ready = available && work >= 1 + extra && operands[0].len == width &&
                 operands[1].len == 2 * width && operands[2].len == 32;
    bool ok = debit(&m, 1) && rs_policy_op(&m, &args, P_BIP340SCHNORR, dest);
    assert(ok == (ready && operational && writable));
    assert(calls == (unsigned)ready && writes == (unsigned)(ready && operational));
    if (ok) {
        assert(args.pos == 3 && m.result.remaining == work - extra - 1 && m.result.spent == spent + extra + 1);
        if (watched < offsetof(Machine, result) || watched >= offsetof(Machine, result) + sizeof(m.result))
            assert(((uint8_t *)&m)[watched] == before);
    }
#endif
}
