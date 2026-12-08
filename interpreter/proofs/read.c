#include "../internal.h"

#include <assert.h>
#include <stddef.h>
#include <stdlib.h>

extern uint8_t regscript_read_fits(uint32_t work, uint64_t available, uint8_t count);
extern size_t nondet_size(void);
extern uint8_t nondet_byte(void);
extern Machine nondet_machine(void);

int main(void)
{
    size_t len = nondet_size(), pos = nondet_size();
    __CPROVER_assume(pos <= len && len <= 4000000);
    uint8_t *stream = malloc(len);
    if (len) {
        assert(stream != NULL);
        __CPROVER_havoc_object(stream);
    }
    Machine m = nondet_machine();
    uint32_t work = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    RsWorkspace *w = rs_workspace_create_memory(RS_STACK_LIMIT);
    assert(w != NULL);
    m.w = w;
    m.stream = (Reader){{stream, len}, pos};
    uint8_t count = nondet_byte(), dst = nondet_byte();
    __CPROVER_assume(dst < RS_REGISTERS);
    Reader args = {{&count, 1}, 0};

    /* One symbolic byte observes every address outside the two mutable
       counters, stream cursor, destination length and destination bytes. */
    size_t mi = nondet_size(), wi = nondet_size(), si = nondet_size();
    size_t ws = sizeof(*w) + (RS_REGISTERS + RS_STACK_LIMIT) * RS_VALUE_BYTES;
    __CPROVER_assume(mi < sizeof(m) && wi < ws);
    uint8_t old_m = ((uint8_t *)&m)[mi], old_w = ((uint8_t *)w)[wi];
    uint8_t old_stream = si < len ? stream[si] : 0;

    bool ok = debit(&m, 1) && rs_base_op(&m, &args, OP_READ, dst);
    assert(ok == !!regscript_read_fits(work, len - pos, count));
    if (si < len) assert(stream[si] == old_stream);
    if (ok) {
        assert(m.stream.pos == pos + count && args.pos == 1);
        assert(m.result.remaining == work - 1 && m.result.spent == spent + 1);
        assert(w->length[dst] == count);
        size_t slot = offsetof(RsWorkspace, payload) + dst * RS_VALUE_BYTES;
        size_t size_field = offsetof(RsWorkspace, length) + dst * sizeof(w->length[0]);
        if (wi >= slot && wi < slot + count)
            assert(((uint8_t *)w)[wi] == stream[pos + (wi - slot)]);
        else if (wi < size_field || wi >= size_field + sizeof(w->length[0]))
            assert(((uint8_t *)w)[wi] == old_w);
        if ((mi < offsetof(Machine, stream.pos) || mi >= offsetof(Machine, stream.pos) + sizeof(pos)) &&
            (mi < offsetof(Machine, result.remaining) || mi >= offsetof(Machine, result.remaining) + sizeof(work)) &&
            (mi < offsetof(Machine, result.spent) || mi >= offsetof(Machine, result.spent) + sizeof(spent)))
            assert(((uint8_t *)&m)[mi] == old_m);
    }
    rs_workspace_destroy(w);
    free(stream);
}
