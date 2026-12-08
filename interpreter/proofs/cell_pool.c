#include "../memory.c"
#include <assert.h>
#include <stddef.h>

extern uint16_t nondet_u16(void);
extern size_t nondet_size(void);
extern bool nondet_bool(void);
extern Machine nondet_machine(void);
extern uint16_t regscript_allocated_id(uint16_t used, uint16_t head);
extern uint16_t regscript_head_after_acquire(uint16_t head, uint16_t link);

int main(void)
{
    Machine m = nondet_machine();
    RsWorkspace w;
    m.w = &w;
    __CPROVER_havoc_object(&w);
    const uint16_t used = m.used, head = m.free_head;
    __CPROVER_assume(used <= RS_STACK_LIMIT && (head == UINT16_MAX || head < used));
    uint16_t watch = nondet_u16();
    __CPROVER_assume(watch < RS_REGISTERS + RS_STACK_LIMIT);
    uint16_t word = w.length[watch];

    size_t field = nondet_size();
    __CPROVER_assume(field < sizeof(m));
    unsigned char before = ((const unsigned char *)&m)[field];
    if (nondet_bool()) {
        __CPROVER_assume(head != UINT16_MAX || used < RS_STACK_LIMIT);
        uint16_t link = head == UINT16_MAX ? 0 : w.length[RS_REGISTERS + head];
        uint16_t id = alloc_cell(&m);
        assert(id == regscript_allocated_id(used, head));
        assert(m.free_head == regscript_head_after_acquire(head, link));
        assert(m.used == used + (head == UINT16_MAX));
        assert(w.length[watch] == word);
    } else {
        uint16_t id = nondet_u16();
        __CPROVER_assume(id < used);
        release_cell(&m, id);
        assert(m.used == used && m.free_head == id);
        assert(w.length[watch] == (watch == RS_REGISTERS + id ? head : word));
    }
    if (!(field >= offsetof(Machine, used) && field < offsetof(Machine, used) + sizeof(m.used)) &&
        !(field >= offsetof(Machine, free_head) && field < offsetof(Machine, free_head) + sizeof(m.free_head)))
        assert(((const unsigned char *)&m)[field] == before);
}
