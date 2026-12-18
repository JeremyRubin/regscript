#include "internal.h"

#include <stdlib.h>

/* BEGIN Lean: rs_workspace_alloc */
RsWorkspace *rs_workspace_alloc(size_t prealloc, unsigned width, const RsExternalCells *external,
        size_t state_size)
{
    if (prealloc > RS_STACK_LIMIT) return NULL;
    unsigned slots = RS_REGISTERS + (unsigned)prealloc;
    size_t bytes = sizeof(RsWorkspace) + (size_t)slots * width;
    if (state_size) {
        /* The extension follows the byte cells in the same allocation. */
        size_t alignment = _Alignof(max_align_t);
        bytes = units(bytes, alignment) * alignment;
    }
    RsWorkspace *w = malloc(bytes + state_size);
    if (!w) return NULL;
    w->external = external;
    w->external_state = state_size ? (uint8_t *)w + bytes : NULL;
    w->error = RS_WORKSPACE_OK;
    w->resident_slots = slots;
    w->cell_width = width;
    w->overflow_capacity = 0;
    w->overflow = NULL;
    return w;
}
/* END Lean: rs_workspace_alloc */

/* BEGIN Lean: rs_workspace_create_memory */
RsWorkspace *rs_workspace_create_memory(size_t prealloc)
{
    return rs_workspace_alloc(prealloc, RS_VALUE_BYTES, NULL, 0);
}
/* END Lean: rs_workspace_create_memory */

/* BEGIN Lean: rs_overflow_data */
uint8_t *rs_overflow_data(RsWorkspace *w, unsigned index)
{
    if (index >= w->overflow_capacity) {
        size_t limit = RS_STACK_LIMIT + RS_REGISTERS - w->resident_slots;
        if (index >= limit) return NULL;
        size_t capacity = w->overflow_capacity ? 2 * w->overflow_capacity : 8;
        if (capacity <= index) capacity = index + 1;
        if (capacity > limit) capacity = limit;
        uint8_t **cells = realloc(w->overflow, capacity * sizeof(*cells));
        if (!cells) {
            w->error = RS_WORKSPACE_ALLOCATION;
            return NULL;
        }
        /* Only the index moves. Operands may still reference earlier cells. */
        for (size_t i = w->overflow_capacity; i < capacity; ++i) cells[i] = NULL;
        w->overflow = cells;
        w->overflow_capacity = capacity;
    }
    if (!w->overflow[index]) {
        w->overflow[index] = malloc(w->cell_width);
        if (!w->overflow[index]) w->error = RS_WORKSPACE_ALLOCATION;
    }
    return w->overflow[index];
}
/* END Lean: rs_overflow_data */

/* BEGIN Lean: rs_workspace_finish */
bool rs_workspace_finish(RsWorkspace *w)
{
    if (w->overflow) {
        for (size_t i = 0; i < w->overflow_capacity; ++i) free(w->overflow[i]);
        free(w->overflow);
        w->overflow = NULL;
        w->overflow_capacity = 0;
    }
    if (w->external) w->external->finish(w);
    return w->error == RS_WORKSPACE_OK;
}
/* END Lean: rs_workspace_finish */

/* BEGIN Lean: rs_workspace_destroy */
void rs_workspace_destroy(RsWorkspace *w)
{
    free(w);
}
/* END Lean: rs_workspace_destroy */

/* BEGIN Lean: rs_workspace_error */
RsWorkspaceError rs_workspace_error(const RsWorkspace *w)
{
    return w->error;
}
/* END Lean: rs_workspace_error */
