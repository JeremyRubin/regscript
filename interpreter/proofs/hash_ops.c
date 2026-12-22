#include "machine_frame.h"
#include "../policy.h"

#include <assert.h>

/* Resolve the selected operand and observe the destination at the two
 * storage interfaces. Byte transport inside the opcode is production C. */
#define rs_source unused_concrete_source
#define rs_operand unused_concrete_operand
#define rs_write_value unused_concrete_write
#include "../memory.c"
#undef rs_source
#undef rs_operand
#undef rs_write_value

extern uint8_t nondet_byte(void);
extern unsigned nondet_uint(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);
extern uint8_t regscript_hash_pre(uint8_t);
extern uint8_t regscript_hash_last(uint8_t);
extern uint32_t regscript_hash_blocks(uint8_t, uint16_t);
extern uint32_t regscript_hash_cost(uint8_t, uint16_t);
extern uint8_t regscript_sighash_slot(uint8_t);

static MachineFrame frame;
static uint8_t kind, selector, dest, flag;
static RsSpan operand;
static uint8_t input[RS_VALUE_BYTES], inner[32], output[32];
static unsigned watched, writes, calls, expected_len;
static uint32_t site;
static bool operand_ok, write_ok, host_ok, inner_ok;

static void check_write_frame(void)
{
#ifdef CHECK_SIGHASH
    if (!FRAME_FIELD(frame, cached_position) && !FRAME_FIELD(frame, cached_flags) && !FRAME_FIELD(frame, digests))
#else
    if (!FRAME_FIELD(frame, result.hash_calls) && !FRAME_FIELD(frame, result.hash_blocks))
#endif
        check_machine(frame);
}

bool rs_source(Machine *m, uint8_t sel, RsSpan *value)
{
    assert(m == frame.machine && sel == selector);
    check_machine(frame);
    *value = operand;
    return operand_ok;
}

bool rs_operand(Machine *m, Reader *r, RsSpan *value)
{
    assert(m == frame.machine);
    check_machine(frame);
    uint8_t sel;
    bool read = rs_byte(r, &sel);
    assert(read && sel == selector);
    *value = operand;
    return operand_ok;
}

bool rs_write_value(Machine *m, unsigned dst, RsSpan value)
{
    assert(m == frame.machine);
    check_write_frame();
    assert(writes == 0 && dst == dest && value.len == expected_len);
    if (watched < value.len) assert(value.data[watched] == output[watched]);
    ++writes;
    return write_ok;
}

static bool digest(void *user, RsHash alg, const RsSpan *parts, size_t n, uint8_t *out)
{
    (void)user;
    check_machine(frame);
    unsigned pre = regscript_hash_pre(kind);
    bool first = pre != 3 && calls == 0;
    assert(calls < (pre == 3 ? 1u : 2u));
    assert(n == 1 && (unsigned)alg == (first ? pre : regscript_hash_last(kind)));
    if (!calls) {
        assert(parts[0].data == operand.data && parts[0].len == operand.len);
    } else {
        assert(parts[0].len == 32);
        if (watched < 32) assert(parts[0].data[watched] == inner[watched]);
    }
    memcpy(out, first ? inner : output, alg == RS_SHA256 ? 32 : 20);
    ++calls;
    return first ? inner_ok : host_ok;
}

static bool sighash(void *user, uint8_t actual, uint32_t at, uint8_t out[32])
{
    (void)user;
    check_write_frame();
    assert(actual == flag && at == site && calls == 0);
    for (unsigned i = 0; i < 32; ++i) out[i] = output[i];
    ++calls;
    return host_ok;
}

int main(void)
{
    Machine m = nondet_machine();
#ifdef CHECK_SIGHASH
    const unsigned mode = 1;
#else
    const unsigned mode = 0;
#endif
    uint32_t work = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    watched = nondet_uint();
    dest = nondet_byte();
    __CPROVER_assume(dest <= RS_REGISTERS);
    write_ok = nondet_bool();
    host_ok = nondet_bool();
    inner_ok = nondet_bool();
    __CPROVER_havoc_object(&output);
    const RsVerifier verifier = {.digest = digest, .sighash = sighash};
    m.v = &verifier;

    if (mode == 0) {
        kind = nondet_byte();
        __CPROVER_assume(P_RIPEMD160 <= kind && kind <= P_HASH160);
        size_t len = nondet_uint();
        __CPROVER_assume(len <= sizeof(input));
        __CPROVER_havoc_object(&input);
        __CPROVER_havoc_object(&inner);
        operand = (RsSpan){input,len};
        selector = nondet_byte();
        operand_ok = nondet_bool();
        Reader args = {{&selector,1},0};

        unsigned plan_calls = regscript_hash_pre(kind) == 3 ? 1 : 2;
        expected_len = regscript_hash_last(kind) == RS_SHA256 ? 32 : 20;
        uint32_t extra = regscript_hash_cost(kind, (uint16_t)len);
        uint32_t blocks = regscript_hash_blocks(kind, (uint16_t)len);
        uint32_t old_calls = m.result.hash_calls, old_blocks = m.result.hash_blocks;
        __CPROVER_assume(old_calls <= UINT32_MAX - plan_calls && old_blocks <= UINT32_MAX - blocks);
        frame = observe_machine(&m);
        bool funded = work >= 1u + extra && operand_ok;
        bool ok = debit(&m, 1);
        if (ok) {
            switch (kind) {
            case P_RIPEMD160: ok = rs_policy_op(&m, &args, P_RIPEMD160, dest); break;
            case P_SHA1: ok = rs_policy_op(&m, &args, P_SHA1, dest); break;
            case P_HASH256: ok = rs_policy_op(&m, &args, P_HASH256, dest); break;
            default: ok = rs_policy_op(&m, &args, P_HASH160, dest); break;
            }
        }
        bool finished = funded && (plan_calls == 1 || inner_ok) && host_ok;
        assert(ok == (finished && write_ok));
        assert(calls == (funded ? (plan_calls == 2 && !inner_ok ? 1 : plan_calls) : 0));
        assert(writes == (unsigned)finished);
        if (ok) {
            assert(args.pos == 1 && m.result.remaining == work - 1 - extra);
            assert(m.result.spent == spent + 1 + extra);
            assert(m.result.hash_calls == old_calls + plan_calls && m.result.hash_blocks == old_blocks + blocks);
            check_write_frame();
        }
    } else {
#ifdef CACHE_FLAG
        flag = CACHE_FLAG;
#else
        flag = nondet_byte();
        __CPROVER_assume(flag > 3 && (flag < 0x81 || flag > 0x83));
#endif
        uint8_t slot = regscript_sighash_slot(flag);
#ifdef CACHE_FLAG
        const bool indirect = SOURCE_REGISTER < RS_REGISTERS, positioned = POSITIONED;
        selector = SOURCE_REGISTER;
#else
        bool indirect = nondet_bool(), positioned = nondet_bool();
        selector = nondet_byte();
        __CPROVER_assume(selector < RS_REGISTERS);
#endif
        operand_ok = nondet_bool();
        uint8_t type = flag;
        operand = (RsSpan){&type, nondet_byte()};
        uint8_t raw = indirect ? 0x10 + selector : flag;
        __CPROVER_assume(indirect || (!(raw & 0x40) && (raw < 0x10 || raw > 0x1e)));
        uint8_t wire[] = {0, 0, 0xd0, raw | (positioned ? 0x40 : 0)};
        m.program_start = wire;
        site = positioned ? 2 : UINT32_MAX;
        uint8_t mask = m.cached_position == site ? m.cached_flags : 0;
        bool cached = slot < 7 && (mask & (1u << slot));
        /* A populated cache entry represents this site's successful callback. */
        if (cached) {
            __CPROVER_assume(host_ok);
            for (unsigned i = 0; i < 32; ++i) m.digests[slot][i] = output[i];
        }
        uint8_t other = nondet_byte(), off = nondet_byte();
        __CPROVER_assume(other < 7 && off < 32);
        uint8_t old = m.digests[other][off];
        expected_len = 32;
        Reader args = {{wire + 2,2},1};
        frame = observe_machine(&m);
        bool ready = work >= 26 && slot < 7 && (!indirect || (operand_ok && operand.len == 1));
        bool ok = debit(&m, 1) && rs_base_op(&m, &args, OP_SIGHASH, dest);
        assert(ok == (ready && host_ok && write_ok));
        assert(calls == (unsigned)(ready && !cached) && writes == (unsigned)(ready && host_ok));
        if (ok) {
            assert(m.cached_position == site);
            assert(args.pos == 2 && m.result.remaining == work - 26 && m.result.spent == spent + 26);
            assert(m.cached_flags == (mask | (1u << slot)));
            assert(m.digests[other][off] == (other == slot ? output[off] : old));
            check_write_frame();
        }
    }
}
