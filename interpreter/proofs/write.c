#include "../internal.h"
#include <assert.h>
#include <stdlib.h>
#include <stddef.h>

extern Machine nondet_machine(void);
extern uint16_t nondet_u16(void);
extern uint8_t nondet_u8(void);
extern bool nondet_bool(void);
extern size_t nondet_size(void);
extern uint8_t regscript_write_fits(uint8_t, uint16_t, uint16_t);

int main(void)
{
    const unsigned slots = RS_REGISTERS + RS_STACK_LIMIT;
    Machine m = nondet_machine();
    m.deques = NULL;
    m.w = rs_workspace_create_memory(RS_STACK_LIMIT);
    assert(m.w);
    RsWorkspace *w = m.w;
    const uint16_t main = m.main_count, alt = m.alt_count, used = m.used, head = m.free_head;
    const unsigned depth = (unsigned)main + alt;
    __CPROVER_assume(depth <= used && used <= RS_STACK_LIMIT);
    const bool fresh = head == UINT16_MAX;
    __CPROVER_assume(fresh ? depth == used : (head < used && depth < used));
    const uint8_t dst = nondet_u8();
    const uint16_t len = nondet_u16();
    const uint16_t id = fresh ? used : head;
    const bool push = dst == RS_REGISTERS;
    const unsigned slot = push ? RS_REGISTERS + id : dst;
    const size_t start = (size_t)slot * RS_VALUE_BYTES;
    uint16_t successor = fresh ? UINT16_MAX : w->length[RS_REGISTERS + head];
    bool expected = regscript_write_fits(dst, (uint16_t)depth, len);

    /* A value can refer to a cell, including an overlapping destination,
       or to temporary memory outside the resident workspace. */
    uint8_t *external = malloc(len);
    assert(!len || external);
    const uint8_t *src = external;
    if (nondet_bool()) {
        unsigned from = nondet_u16();
        size_t offset = nondet_u16();
        __CPROVER_assume(from < slots && offset + len <= RS_VALUE_BYTES);
        src = w->payload + (size_t)from * RS_VALUE_BYTES + offset;
    }

#ifdef WRITE_FRAME
    size_t oi = nondet_size(), li = nondet_size(), pi = nondet_size(), mi = nondet_size();
    __CPROVER_assume(oi < RS_STACK_LIMIT && li < slots && pi < slots * RS_VALUE_BYTES && mi < sizeof(m));
    uint16_t old_ord = w->order[oi], old_len = w->length[li];
    uint8_t old_byte = w->payload[pi], old_m = ((uint8_t *)&m)[mi];
#else
    size_t i = nondet_size();
    uint8_t old_src = i < len ? src[i] : 0;
#endif
    bool ok = rs_write_value(&m, dst, (RsSpan){src, len});
    assert(ok == expected);
#ifdef WRITE_FRAME
    if (!ok || !push || oi != main) assert(w->order[oi] == old_ord);
    if (!ok || li != slot) assert(w->length[li] == old_len);
    if (!ok || pi < start || pi >= start + len) assert(w->payload[pi] == old_byte);
    bool changed = (mi >= offsetof(Machine, main_count) && mi < offsetof(Machine, main_count) + sizeof(main))
        || (mi >= offsetof(Machine, used) && mi < offsetof(Machine, used) + sizeof(used))
        || (mi >= offsetof(Machine, free_head) && mi < offsetof(Machine, free_head) + sizeof(head));
    if (!ok || !push || !changed) assert(((uint8_t *)&m)[mi] == old_m);
#else
    if (ok) {
        assert(w->length[slot] == len);
        if (i < len) assert(w->payload[start + i] == old_src);
        assert(m.main_count == main + push && m.alt_count == alt);
        assert(m.used == used + (push && fresh) && m.free_head == (push ? successor : head));
        if (push) assert(w->order[main] == id);
    }
#endif
    free(external);
    rs_workspace_destroy(w);
}
