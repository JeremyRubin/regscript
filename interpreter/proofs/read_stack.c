#include "../internal.h"

#include <assert.h>
#include <stddef.h>
#include <stdlib.h>

extern uint8_t regscript_read_stack_fits(uint32_t work, uint64_t available,
                                         uint8_t count, uint32_t depth);
extern size_t nondet_size(void);
extern uint8_t nondet_byte(void);
extern Machine nondet_machine(void);

#ifdef READ_STACK_FRAME
static bool within(size_t i, size_t start, size_t width)
{
    return start <= i && i < start + width;
}
#endif

int main(void)
{
    size_t len = nondet_size(), pos = nondet_size();
    __CPROVER_assume(pos <= len && len <= 4000000);
    uint8_t *stream = malloc(len);
    if (len) {
        assert(stream != NULL);
        __CPROVER_havoc_object(stream);
    }
    RsWorkspace *w = rs_workspace_create_memory(RS_STACK_LIMIT);
    assert(w != NULL);
    Machine m = nondet_machine();
    m.deques = NULL;
    m.w = w;
    m.stream = (Reader){{stream, len}, pos};
    uint32_t work = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);

    uint16_t main = m.main_count, alt = m.alt_count, used = m.used, head = m.free_head;
    uint32_t depth = (uint32_t)main + alt;
    /* In a valid workspace live and free cells partition [0, used).
       The push reads only the free head and its successor. */
    __CPROVER_assume(depth <= used && used <= RS_STACK_LIMIT);
    bool fresh = head == UINT16_MAX;
    __CPROVER_assume(fresh ? used == depth : head < used && used > depth);
    uint16_t id = fresh ? used : head;
    uint8_t count = nondet_byte();
    Reader args = {{&count, 1}, 0};

    /* Split the postcondition so each symbolic array query stays small. */
#if defined(READ_STACK_PAYLOAD)
    size_t wi = nondet_size();
    size_t start = (size_t)(RS_REGISTERS + id) * RS_VALUE_BYTES;
    __CPROVER_assume(wi < (RS_REGISTERS + RS_STACK_LIMIT) * RS_VALUE_BYTES);
    __CPROVER_assume(wi < start || wi >= start + count);
    uint8_t old = w->payload[wi];
#elif defined(READ_STACK_FRAME)
    size_t mi = nondet_size(), oi = nondet_size(), li = nondet_size();
    __CPROVER_assume(mi < sizeof(m) && oi < RS_STACK_LIMIT && li < RS_REGISTERS + RS_STACK_LIMIT);
    uint8_t old_m = ((uint8_t *)&m)[mi];
    uint16_t old_order = w->order[oi], old_length = w->length[li];
#else
    uint16_t successor = fresh ? UINT16_MAX : w->length[RS_REGISTERS + head];
    size_t si = nondet_size();
    uint8_t old_stream = si < len ? stream[si] : 0;
#endif
    bool ok = debit(&m, 1) && rs_base_op(&m, &args, OP_READ, RS_REGISTERS);
#if defined(READ_STACK_PAYLOAD)
    if (ok) assert(w->payload[wi] == old);
#elif defined(READ_STACK_FRAME)
    if (ok) {
        assert(oi == main || w->order[oi] == old_order);
        assert(li == RS_REGISTERS + id || w->length[li] == old_length);
        assert(w->resident_slots == RS_REGISTERS + RS_STACK_LIMIT && w->cell_width == RS_VALUE_BYTES);
        assert(w->external == NULL && w->external_state == NULL && w->error == RS_WORKSPACE_OK);
        assert(w->overflow == NULL && w->overflow_capacity == 0);
        if (!within(mi, offsetof(Machine, main_count), sizeof(main)) &&
            !within(mi, offsetof(Machine, used), sizeof(used)) &&
            !within(mi, offsetof(Machine, free_head), sizeof(head)) &&
            !within(mi, offsetof(Machine, result.remaining), sizeof(work)) &&
            !within(mi, offsetof(Machine, result.spent), sizeof(spent)) &&
            !within(mi, offsetof(Machine, stream.pos), sizeof(pos)))
            assert(((uint8_t *)&m)[mi] == old_m);
    }
#else
    assert(ok == !!regscript_read_stack_fits(work, len - pos, count, depth));
    if (si < len) assert(stream[si] == old_stream);
    if (ok) {
        unsigned slot = RS_REGISTERS + id;
        assert(args.pos == 1 && m.stream.pos == pos + count);
        assert(m.result.remaining == work - 1 && m.result.spent == spent + 1);
        assert(m.main_count == main + 1 && m.alt_count == alt);
        assert(m.used == used + (fresh ? 1 : 0) && m.free_head == successor);
        assert(w->order[main] == id && w->length[slot] == count);
        size_t byte = nondet_size();
        if (byte < count) assert(w->payload[slot * RS_VALUE_BYTES + byte] == stream[pos + byte]);
    }
#endif
    rs_workspace_destroy(w);
    free(stream);
}
