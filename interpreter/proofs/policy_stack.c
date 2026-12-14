#include "machine_frame.h"
#include "../policy.h"

#include <assert.h>
#include <stdlib.h>

/* Observe the source and destination of the handler while exercising the
   real stack order, allocator, release, debit, and resident cell helpers. */
#ifdef INDEXED_TAKE
static void *order_memmove(void *dst, const void *src, size_t len);
#define memmove order_memmove
#endif
#define rs_operand unused_operand
#define rs_write_value unused_write
#include "../memory.c"
#undef rs_operand
#undef rs_write_value
#ifdef INDEXED_TAKE
#undef memmove
#endif
#include "../policy.c"

extern uint32_t regscript_policy_stack_cost(uint16_t len, uint16_t index, uint8_t remove);
extern uint32_t regscript_policy_stack_old_index(uint16_t i, uint16_t j);
extern Machine nondet_machine(void);
extern size_t nondet_size(void);
extern uint8_t nondet_u8(void);
extern uint64_t nondet_u64(void);
extern bool nondet_bool(void);

static uint8_t input[520], selector;
static size_t input_len;
static bool operand_ok, write_ok, wrote;
static unsigned destination;
static RsSpan expected;

static uint64_t index_bits;
static bool index_valid;

/* Isolate the decoded word from the stack mechanics for PEEK and TAKE. */
bool decoded_index(Machine *m, Reader *r, uint64_t *out)
{
    RsSpan value;
    if (!rs_operand(m, r, &value)) return false;
    *out = index_bits;
    return index_valid;
}

#ifdef INDEXED_TAKE
static uint16_t *order;
static size_t watched, shift_at, shift_cells;

/* The standard memmove contract projected onto an arbitrary order entry.
   Check the exact overlap and byte count requested by the production code. */
static void *order_memmove(void *dst, const void *src, size_t len)
{
    assert(dst == order + shift_at && src == order + shift_at + 1);
    assert(len == shift_cells * sizeof(*order));
    if (shift_at <= watched && watched < shift_at + shift_cells)
        order[watched] = order[watched + 1];
    return dst;
}
#endif

static MachineFrame frame;

bool rs_operand(Machine *m, Reader *r, RsSpan *out)
{
    assert(m == frame.machine);
    assert(r->pos == 0 && r->bytes.len == 1 && r->bytes.data[0] == selector);
    ++r->pos;
    *out = (RsSpan){input, input_len};
    return operand_ok;
}

bool rs_write_value(Machine *m, unsigned dst, RsSpan value)
{
    assert(m == frame.machine);
    assert(!wrote && dst == destination && value.data == expected.data && value.len == expected.len);
    wrote = true;
    return write_ok;
}

int main(void)
{
    bool indexed = CHECK_OP == P_PEEK || CHECK_OP == P_TAKE;
    bool push_alt = CHECK_OP == P_TOALT, pop_alt = CHECK_OP == P_FROMALT;
    input_len = nondet_size();
    __CPROVER_assume(input_len <= sizeof(input));
    __CPROVER_havoc_object(&input);
    selector = nondet_u8();
    operand_ok = pop_alt || nondet_bool();
    write_ok = nondet_bool();
    destination = push_alt ? 0 : nondet_u8();
    __CPROVER_assume(destination < 16);
    wrote = false;
    Machine m = nondet_machine();
    m.deques = NULL;
    RsWorkspace *w = rs_workspace_create_memory(RS_STACK_LIMIT);
    assert(w);
    m.w = w;
    uint16_t main = m.main_count, alt = m.alt_count, used = m.used, head = m.free_head;
    unsigned depth = (unsigned)main + alt;
    __CPROVER_assume(depth <= used && used <= RS_STACK_LIMIT);
    bool fresh = head == UINT16_MAX;
    __CPROVER_assume(fresh ? used == depth : head < used && used > depth);
    uint32_t remaining = m.result.remaining, spent = m.result.spent;
    __CPROVER_assume((uint64_t)remaining + spent <= UINT32_MAX);

    index_bits = nondet_u64();
    index_valid = nondet_bool();
    uint64_t n = indexed ? index_bits : 0;
    bool exists = indexed ? index_valid && n < main
                          : push_alt ? depth < RS_STACK_LIMIT : alt > 0;
    uint16_t id = 0, successor = 0, item_len = 0;
    if (exists) {
        if (push_alt) {
            id = fresh ? used : head;
            successor = fresh ? UINT16_MAX : w->length[RS_REGISTERS + head];
            item_len = (uint16_t)input_len;
        } else {
            size_t pos = pop_alt ? RS_STACK_LIMIT - alt : main - 1 - n;
            id = w->order[pos];
            __CPROVER_assume(id < used);
            item_len = w->length[RS_REGISTERS + id];
            __CPROVER_assume(item_len <= RS_VALUE_BYTES);
            expected = (RsSpan){w->payload + (RS_REGISTERS + id) * RS_VALUE_BYTES, item_len};
        }
    }
    bool remove = CHECK_OP == P_TAKE;
    size_t cost = regscript_policy_stack_cost(item_len, (uint16_t)n, remove);
    bool ready = operand_ok && exists && cost <= remaining;
    size_t j = nondet_size();
    __CPROVER_assume(j < RS_STACK_LIMIT);
#ifdef INDEXED_TAKE
    order = w->order;
    watched = j;
    if (exists) {
        shift_at = main - 1u - n;
        shift_cells = n;
    }
#endif
    uint16_t previous = w->order[j];
    /* Lean counts down from the top. Translate the post-pop position back
       to the pre-pop order array at any chosen surviving main-stack entry. */
    if (remove && exists && j < main - 1u) {
        uint16_t lookup = (uint16_t)(main - 2u - j);
        uint32_t old = regscript_policy_stack_old_index((uint16_t)n, lookup);
        assert(old < main);
        previous = w->order[main - 1u - old];
    }
    size_t li = nondet_size(), pi = nondet_size();
    const size_t slots = RS_REGISTERS + RS_STACK_LIMIT;
    __CPROVER_assume(li < slots && pi < slots * RS_VALUE_BYTES);
    uint16_t old_len = w->length[li];
    uint8_t old_payload = w->payload[pi];
    size_t slot = RS_REGISTERS + id;
    size_t start = slot * RS_VALUE_BYTES;
    Reader args = {{&selector, pop_alt ? 0u : 1u}, 0};
    frame = observe_machine(&m);
    bool ok = rs_policy_op(&m, &args, CHECK_OP, destination);
    assert(wrote == (!push_alt && ready));
    assert(ok == (ready && (push_alt || write_ok)));
    if (ok) {
        /* The handler checks each count and allocator field below, including
           their unchanged values on the non-mutating paths. */
        if (!FRAME_FIELD(frame, main_count) && !FRAME_FIELD(frame, alt_count) &&
            !FRAME_FIELD(frame, used) && !FRAME_FIELD(frame, free_head))
            check_machine(frame);
        assert(args.pos == args.bytes.len);
        assert(m.result.remaining == remaining - cost && m.result.spent == spent + cost);
        assert(m.main_count == main - remove && m.alt_count == alt + push_alt - pop_alt);
        if (li != slot || (!remove && !push_alt && !pop_alt)) assert(w->length[li] == old_len);
        if (!push_alt || pi < start || pi >= start + item_len) assert(w->payload[pi] == old_payload);
        assert(w->resident_slots == slots && w->cell_width == RS_VALUE_BYTES);
        assert(w->external == NULL && w->external_state == NULL && w->error == RS_WORKSPACE_OK);
        assert(w->overflow == NULL && w->overflow_capacity == 0);
        if (push_alt) {
            assert(m.used == used + fresh && m.free_head == successor);
            assert(w->order[RS_STACK_LIMIT - 1 - alt] == id && w->length[RS_REGISTERS + id] == item_len);
            if (j != RS_STACK_LIMIT - 1u - alt) assert(w->order[j] == previous);
            size_t b = nondet_size();
            if (b < item_len) assert(w->payload[(RS_REGISTERS + id) * RS_VALUE_BYTES + b] == input[b]);
        } else {
            assert(m.used == used);
            if (pop_alt || remove) assert(m.free_head == id && w->length[RS_REGISTERS + id] == head);
            else assert(m.free_head == head);
            if (!remove || j < m.main_count || j >= main) assert(w->order[j] == previous);
        }
    }
    rs_workspace_destroy(w);
}
