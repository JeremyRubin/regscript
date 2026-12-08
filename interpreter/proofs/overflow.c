/* Verify rs_overflow_data over every capacity up to the physical stack
   limit. The selected old slot and byte are arbitrary, so preservation of
   one borrowed payload covers every payload previously returned. Other old
   entries are unconstrained unless they are the target of this request. */
#include "../internal.h"
#include <assert.h>
#include <stdlib.h>

extern size_t nondet_size(void);
extern unsigned nondet_unsigned(void);
extern _Bool nondet_bool(void);

static size_t old_capacity, watched;
static uint8_t **old_table;
static uint8_t *old_watched;
static bool extend_in_place;
static unsigned resize_calls, cell_calls;
static size_t resize_bytes, cell_bytes;
static void *resize_result, *cell_result;

void *observe_realloc(void *table, size_t bytes)
{
    assert(table == old_table && resize_calls == 0 && cell_calls == 0);
    ++resize_calls;
    resize_bytes = bytes;
    /* CBMC's realloc copies to a fresh allocation or fails. The reserved
       backing models a successful extension at the original address. */
    if (table && extend_in_place) {
        assert(__CPROVER_rw_ok(table, bytes));
        return resize_result = table;
    }
    return resize_result = realloc(table, bytes);
}

void *observe_malloc(size_t bytes)
{
    assert(cell_calls == 0);
    ++cell_calls;
    cell_bytes = bytes;
    return cell_result = malloc(bytes);
}

int main(void)
{
    resize_calls = cell_calls = 0;
    resize_result = cell_result = NULL;
    RsWorkspace w;
    __CPROVER_havoc_object(&w);
    unsigned width = nondet_unsigned(), index = nondet_unsigned();
    size_t limit = nondet_size();
    __CPROVER_assume(width > 0 && width <= RS_VALUE_BYTES && limit <= RS_STACK_LIMIT);
    w.cell_width = width;
    w.resident_slots = RS_REGISTERS + RS_STACK_LIMIT - limit;
    RsWorkspaceError old_error = nondet_unsigned() % 4;
    w.error = old_error;
    old_capacity = nondet_size();
    __CPROVER_assume(old_capacity <= limit);
    w.overflow_capacity = old_capacity;
    extend_in_place = nondet_bool();
    size_t backing = extend_in_place ? limit : old_capacity;
    w.overflow = old_table = old_capacity ? malloc(backing * sizeof(*old_table)) : NULL;
    __CPROVER_assume(!old_capacity || old_table);
    watched = nondet_size();
    __CPROVER_assume(watched < RS_STACK_LIMIT);
    old_watched = watched < old_capacity && nondet_bool() ? malloc(width) : NULL;
    uint8_t *old_target = index == watched ? old_watched :
        index < old_capacity && nondet_bool() ? malloc(width) : NULL;
    if (watched < old_capacity) old_table[watched] = old_watched;
    if (index < old_capacity) old_table[index] = old_target;
    size_t b = nondet_size();
    __CPROVER_assume(b < width);
    uint8_t prior = nondet_unsigned();
    if (old_watched) old_watched[b] = prior;
    size_t offset = nondet_size();
    __CPROVER_assume(offset < sizeof(w));
    uint8_t prior_workspace_byte = ((uint8_t *)&w)[offset];

    uint8_t *got = rs_overflow_data(&w, index);
    bool grow = index >= old_capacity && index < limit;
    size_t capacity = old_capacity;
    if (grow) {
        capacity = old_capacity ? 2 * old_capacity : 8;
        if (capacity <= index) capacity = index + 1;
        if (capacity > limit) capacity = limit;
    }

    assert(resize_calls == (unsigned)grow);
    if (grow) assert(resize_bytes == capacity * sizeof(*old_table));
    bool resized = grow && resize_result;
    assert(w.overflow_capacity == (resized ? capacity : old_capacity));
    assert(w.overflow == (resized ? resize_result : old_table));

    bool allocate = (resized || index < old_capacity) && !old_target;
    assert(cell_calls == (unsigned)allocate);
    if (allocate) assert(cell_bytes == width);
    assert(got == (allocate ? cell_result : old_target));
    bool failed = (grow && !resized) || (allocate && !cell_result);
    assert(w.error == (failed ? RS_WORKSPACE_ALLOCATION : old_error));
    if (got) {
        assert(__CPROVER_rw_ok(got, width));
        assert(w.overflow[index] == got);
        if (allocate && old_watched) assert(!__CPROVER_same_object(got, old_watched));
    }
    if (watched < w.overflow_capacity) {
        assert(w.overflow[watched] == (index == watched ? got : old_watched));
    }
    if (old_watched) assert(old_watched[b] == prior);
    if (offset < offsetof(RsWorkspace, error) ||
        (offset >= offsetof(RsWorkspace, error) + sizeof(w.error) &&
         offset < offsetof(RsWorkspace, overflow_capacity)) ||
        offset >= offsetof(RsWorkspace, overflow) + sizeof(w.overflow)) {
        assert(((uint8_t *)&w)[offset] == prior_workspace_byte);
    }
}
