/* SPDX-License-Identifier: BSD-3-Clause */
#ifndef REGISTER_SCRIPT_SCAN_H
#define REGISTER_SCRIPT_SCAN_H

#include "packed.h"

enum { MAX_REPEAT = 4, MAX_IF = 32 };

typedef struct {
    uint32_t parent_end, resume;
    uint8_t outer_ordinal, repeat_len;
    uint16_t visits_left; /* Zero visits_left denotes IF. */
} Frame;

typedef enum { INVALID, COMPLETE, SUCCESS_MARKER, WALK_MORE } Outcome;

typedef struct {
    Reader reader;
    Frame frames[MAX_IF + MAX_REPEAT];
    uint8_t ordinals[MAX_REPEAT];
    unsigned depth, loops;
    bool definition;
} WalkState;

enum { MAX_ROUTINES = 255 };

Outcome rs_walk_step(Machine *m, bool scan, WalkState *s);
Outcome rs_batch_visit(Machine *m, WalkState *s, unsigned header, bool scan, bool more);
bool rs_page_read(Machine *m, Reader *r, bool more);

/* BEGIN Lean: start_walk */
static inline void start_walk(WalkState *s, RsSpan program)
{
    s->reader = (Reader){program, 0};
    s->depth = s->loops = 0;
    s->definition = false;
}
/* END Lean: start_walk */

/* BEGIN Lean: walk */
static Outcome walk(Machine *m, RsSpan program, bool scan)
{
    WalkState s;
    start_walk(&s, program);
    Outcome outcome;
    do {
        outcome = rs_walk_step(m, scan, &s);
    } while (outcome == WALK_MORE);
    return outcome;
}
/* END Lean: walk */

/* BEGIN Lean: scan_deque_routine */
static Outcome scan_deque_routine(Machine *m, DequeRoutine *def)
{
    WalkState s;
    start_walk(&s, def->body);
    s.definition = true;
    def->conditionals = def->repeats = 0;
    while (s.depth || s.reader.pos < s.reader.bytes.len) {
        Outcome status = rs_walk_step(m, true, &s);
        if (status != WALK_MORE) return status;
        if (s.loops > def->repeats) def->repeats = s.loops;
        unsigned conditionals = s.depth - s.loops;
        if (conditionals > def->conditionals) def->conditionals = conditionals;
    }
    return COMPLETE;
}
/* END Lean: scan_deque_routine */

/* BEGIN Lean: deque_layout */
static bool deque_layout(Machine *m, Reader *r, unsigned *size)
{
    Deques *d = m->deques;
    RsDirectoryHeader header;
    if (!rs_directory_header(r, &header) || !debit(m, header.regions + header.routines)) return false;
    d->routine_count = header.routines;
    unsigned count = header.regions;
    if (!count) {
        d->count = 1;
        d->default_lengths = m->w->length + RS_REGISTERS;
        d->banks[0] = (DequeBank){.capacity = RS_STACK_LIMIT, .width = RS_VALUE_BYTES,
                .stride = RS_VALUE_BYTES};
        *size = RS_DEQUE_BYTES;
        return true;
    }
    d->count = count;
    *size = 0;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t code, cap;
        if (!rs_uleb32(r, &code) || !rs_uleb32(r, &cap) || !cap) return false;
        unsigned cursors = code >> 12;
        code &= 0xfff;
        if (cursors > 255 - d->cursor_count) return false;
        memset(d->cursor_banks + d->cursor_count, i, cursors);
        d->cursor_count += cursors;
        bool array = code >= RS_ARRAY_FLAG;
        if (array) code -= RS_ARRAY_FLAG;
        if (!code || code > 2 * RS_VALUE_BYTES) return false;
        bool variable = code > RS_VALUE_BYTES;
        unsigned width = variable ? code - RS_VALUE_BYTES : code;
        unsigned stride = variable ? width + 2 : width;
        if (cap > (RS_DEQUE_BYTES - *size) / stride) return false;
        d->banks[i] = (DequeBank){.offset = *size, .capacity = cap, .count = array ? cap : 0,
                .width = width, .stride = stride};
        if (array) d->has_arrays = true;
        *size += cap * stride;
    }
    return true;
}
/* END Lean: deque_layout */

#endif
