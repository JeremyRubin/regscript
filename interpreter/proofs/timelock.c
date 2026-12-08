#include "../internal.h"
#include <assert.h>
#include <stddef.h>

/* Capture the encoder in the raw-byte oracle. The measured timelock
   dispatch and its resident operand reader use the production code. */
#define rs_write_value unused_write_value
#include "../memory.c"
#undef rs_write_value
#include "../policy.c"

extern uint8_t regscript_timelock_allowed(uint8_t, uint32_t, uint32_t, uint32_t, uint64_t);
extern uint16_t regscript_operand_size(uint8_t, uint8_t, uint16_t);
extern uint8_t regscript_operand_byte(uint8_t, uint8_t, uint8_t);
extern uint32_t nondet_u32(void);
extern uint16_t nondet_u16(void);
extern size_t nondet_size(void);
extern uint8_t nondet_byte(void);
extern Machine nondet_machine(void);

static uint8_t arg[5];
static uint16_t len;

bool rs_write_value(Machine *m, unsigned dst, RsSpan encoded)
{
    (void)m;
    assert(dst == 0);
    if (encoded.len != len) return false;
    for (size_t i = 0; i < encoded.len; ++i) {
        assert(i < sizeof(arg));
        if (encoded.data[i] != arg[i]) return false;
    }
    return true;
}

int main(void)
{
    uint8_t selector = nondet_byte();
    unsigned slot = selector < RS_REGISTERS ? selector : 0;
    uint16_t reg_len = nondet_u16();
    __CPROVER_assume(reg_len <= RS_VALUE_BYTES);
    RsWorkspace *workspace = rs_workspace_create_memory(0);
    assert(workspace);
    workspace->length[slot] = reg_len;
    RsVerifier verifier = {.version = nondet_u32(), .lock_time = nondet_u32(), .sequence = nondet_u32()};
    Machine m = nondet_machine();
    m.w = workspace;
    m.v = &verifier;
    uint32_t work = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    size_t wi = nondet_size(), mi = nondet_size();
    __CPROVER_assume(wi < sizeof(*workspace) + RS_REGISTERS * RS_VALUE_BYTES && mi < sizeof(m));
    uint8_t old_w = ((uint8_t *)workspace)[wi], old_m = ((uint8_t *)&m)[mi];

    len = regscript_operand_size(selector, m.in_loop, reg_len);
    bool allowed = false;
    if (len <= sizeof(arg)) {
        for (size_t i = 0; i < len; ++i)
            arg[i] = regscript_operand_byte(selector, m.ordinal, workspace->payload[slot * RS_VALUE_BYTES + i]);
        uint64_t w;
        /* Both codec helpers have independent full-domain equivalence proofs.
           Re-encoding tests shortest-width and rejects signed zero. */
        allowed = word((RsSpan){arg, len}, &w) && !(w >> 63) && put_word(&m, 0, w) &&
            regscript_timelock_allowed(CHECK_MODE, verifier.version, verifier.lock_time, verifier.sequence, w);
    }
    Reader args = {{&selector, nondet_byte() & 1u}, 0};
    bool present = args.bytes.len != 0;
    bool ok = debit(&m, 1) && rs_policy_op(&m, &args, CHECK_MODE, 0);
    assert(ok == (work >= 1 && present && allowed));
    assert(args.pos == (work >= 1 && present));
    assert(m.result.remaining == work - (work >= 1) && m.result.spent == spent + (work >= 1));
    assert(((uint8_t *)workspace)[wi] == old_w);
    if (!(offsetof(Machine, result.remaining) <= mi && mi < offsetof(Machine, result.remaining) + sizeof(work)) &&
        !(offsetof(Machine, result.spent) <= mi && mi < offsetof(Machine, result.spent) + sizeof(spent)))
        assert(((uint8_t *)&m)[mi] == old_m);
    rs_workspace_destroy(workspace);
}
