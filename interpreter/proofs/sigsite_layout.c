#include "machine_frame.h"
#include "../verify.c"
#include <assert.h>

extern uint32_t regscript_site_charge(uint32_t);
extern uint8_t nondet_u8(void);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);

static RsSpan leaf;
static uint32_t offset;
static uint64_t site_index;
static uint8_t ordinal[MAX_REPEAT];
static bool called;
static MachineFrame frame;
static Outcome status;

/* The layout contract supplies the result for the complete original leaf,
   target instruction and active ordinals. The nested-program harness runs
   this lookup concretely for symbolic loop counts and both HERE modes. */
Outcome site_layout(Machine *m, RsSpan program, bool scan, Layout *l)
{
    assert(m == frame.machine);
    assert(!called && scan && l->offset == offset && l->ordinals == ordinal);
    assert(program.data == leaf.data && program.len == leaf.len);
    called = true;
    l->result = site_index;
    return status;
}

int main(void)
{
    Machine m = nondet_machine();
    m.w = rs_workspace_create_memory(0);
    assert(m.w);
    uint32_t length = nondet_u32();
    __CPROVER_assume(length > 0 && length <= MAX_WITNESS);
    leaf = (RsSpan){NULL, length};
    offset = nondet_u32();
    __CPROVER_assume(offset < length);
    const uint32_t work = m.result.remaining, spent = m.result.spent, old_site = m.site;
    const uint8_t old_cache = m.cached_flags;
    __CPROVER_assume((uint64_t)spent + work <= UINT32_MAX);
    uint8_t sel[] = {nondet_bool() ? SIGSITE_SAVE : SIGSITE_HERE, nondet_u8()};
    const bool save = sel[0] == SIGSITE_SAVE;
    Reader r = {{sel, nondet_u8() % 3}, 0};
    __CPROVER_havoc_object(&ordinal);
    site_index = nondet_u64();
    status = (Outcome)(nondet_u8() % 3);
    uint32_t charge = regscript_site_charge(length);
    bool ready = r.bytes.len >= 1 && (!save || (r.bytes.len == 2 && sel[1] < RS_REGISTERS)) &&
                 work >= charge;
    size_t wi = nondet_frame_offset();
    __CPROVER_assume(wi < sizeof(*m.w) + RS_REGISTERS * RS_VALUE_BYTES);
    uint8_t old_w = ((uint8_t *)m.w)[wi];
    frame = observe_machine(&m);
    bool ok = signature_site(&m, &r, leaf, offset, ordinal);
    assert(called == ready && ok == (ready && status == COMPLETE && site_index < UINT32_MAX));
    if (ok) {
        if (!FRAME_FIELD(frame, site) && !FRAME_FIELD(frame, cached_flags)) check_machine(frame);
        size_t len_at = offsetof(RsWorkspace, length) + sel[1] * sizeof(m.w->length[0]);
        size_t data_at = offsetof(RsWorkspace, payload) + sel[1] * RS_VALUE_BYTES;
        if (!save || ((wi < len_at || wi >= len_at + sizeof(m.w->length[0])) &&
                      (wi < data_at || wi >= data_at + 4)))
            assert(((uint8_t *)m.w)[wi] == old_w);
        assert(m.site == site_index && m.cached_flags == (m.site == old_site ? old_cache : 0));
        assert(m.result.remaining == work - charge && m.result.spent == spent + charge);
        if (save) {
            assert(m.w->length[sel[1]] == 4);
            uint8_t i = nondet_u8() % 4;
            assert(m.w->payload[sel[1] * RS_VALUE_BYTES + i] == (uint8_t)(site_index >> (8 * (3 - i))));
        }
    }
    rs_workspace_destroy(m.w);
}
