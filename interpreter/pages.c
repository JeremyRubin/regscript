/* SPDX-License-Identifier: BSD-3-Clause */
#include "internal.h"
#include "scan.h"

enum { PAGE_SIZE = 2048, PAGE_SLOTS = 64 };

bool rs_page_reads_init(RsPageReads *reads, RsSpan compact, size_t decoded_len)
{
    if (decoded_len <= PAGE_SIZE * PAGE_SLOTS || decoded_len > RS_MAX_WITNESS ||
            !compact.data || compact.len > RS_MAX_WITNESS) return false;
    Reader r = {compact, 0};
    uint8_t tag;
    uint64_t size;
    if (!rs_byte(&r, &tag) || tag != 4 || !rs_compact(&r, &size) || size != decoded_len) return false;

    /* A choice expires the old slot owner before the incoming page arrives.
     * The decoder has independently checked all match reads on this tape. */
    const unsigned count = (unsigned)units(decoded_len, PAGE_SIZE);
    uint16_t owners[PAGE_SLOTS];
    unsigned bits = 0, buffer = 0;
    reads->frontier = 0;
    for (unsigned page = 0; page < count; ++page) {
        reads->end[page] = count - 1;
        if (page < PAGE_SLOTS) {
            owners[page] = page;
            continue;
        }
        if (bits < 6) {
            uint8_t next;
            if (!rs_byte(&r, &next)) return false;
            buffer |= (unsigned)next << bits;
            bits += 8;
        }
        const unsigned slot = buffer & 63;
        buffer >>= 6;
        bits -= 6;
        reads->end[owners[slot]] = page - 1;
        owners[slot] = page;
    }
    return !buffer && r.pos < r.bytes.len;
}

/* Read the intersected pages in wire order. The end of the span can
 * overwrite its beginning, so moving the frontier first is incorrect. */
static bool page_span(Machine *m, size_t start, size_t length)
{
    if (start > m->program_length || length > m->program_length - start) return false;
    if (!length) return true;
    RsPageReads *reads = m->v->pages;
    for (size_t p = start / PAGE_SIZE; p * PAGE_SIZE < start + length; ++p) {
        if (p > reads->frontier) reads->frontier = (uint16_t)p;
        if (reads->end[p] < reads->frontier) return false;
    }
    return true;
}

bool rs_page_instruction(Machine *m, Reader *r, size_t end, bool continuation)
{
    if (!page_span(m, rs_program_position(m, r, r->pos), end - r->pos)) return false;
    if (continuation) return true;
    /* PROGRAM addresses are absolute, including from a routine. Read
     * the source only after consuming the entire slice instruction. */
    Reader fields = *r;
    uint8_t header = rs_next(&fields), form;
    if ((header >> 4) == OP_SLICE) {
        form = RS_SLICE_SHORT;
    } else if ((header >> 4) == OP_POLICY) {
        if (!rs_byte(&fields, &form)) return false;
        if (form != RS_SLICE_PROGRAM && form != RS_SLICE_INDEXED) return true;
    } else {
        return true;
    }
    RsSlice spec;
    if (!rs_slice_fields(&fields, form, &spec)) return false;
    if (!spec.program) return true;
    if (spec.indexed) spec.start += m->ordinal * spec.length;
    return page_span(m, spec.start, spec.length);
}

/* BEGIN Lean: rs_page_read */
bool rs_page_read(Machine *m, Reader *r, bool more)
{
    if (r->pos == r->bytes.len) return true;
    /* On a nonempty range a successful scan step consumes one header and returns WALK_MORE. */
    WalkState probe;
    start_walk(&probe, r->bytes);
    probe.reader.pos = r->pos;
    if (more || rs_peek(r) == 0x5d) {
        if (!more) ++probe.reader.pos;
        if (more && rs_peek(r) == 0xff) ++probe.reader.pos;
        else if (rs_batch_visit(m, &probe, 0x5c, true, false) != COMPLETE) return false;
    } else if (rs_walk_step(m, true, &probe) != WALK_MORE) return false;
    return rs_page_instruction(m, r, probe.reader.pos, more);
}
/* END Lean: rs_page_read */

/* BEGIN Lean: rs_scan_decoded */
static int rs_scan_decoded(Machine *m, RsSpan program)
{
    Reader reader = {program, 0};
    Deques d = {0};
    DequeRoutine defs[MAX_ROUTINES];
    m->deques = &d;
    RsSpan main;
    if (!deque_layout(m, &reader, &d.bank_bytes) || !rs_directory_ranges(&reader, defs,
            d.routine_count) || !rs_take(&reader, program.len - reader.pos, &main)) return RS_SCAN_INVALID;
    d.routines = defs;
    for (unsigned i = 0; i < d.routine_count; ++i) {
        if (i && defs[i].body.data == defs[i - 1].body.data) {
            defs[i].repeats = defs[i - 1].repeats;
            defs[i].conditionals = defs[i - 1].conditionals;
            continue;
        }
        Outcome routine = scan_deque_routine(m, &defs[i]);
        if (routine != COMPLETE) return routine == SUCCESS_MARKER ? RS_SCAN_SUCCESS : RS_SCAN_INVALID;
    }
    Outcome status = walk(m, main, true);
    if (status != COMPLETE) return status == SUCCESS_MARKER ? RS_SCAN_SUCCESS : RS_SCAN_INVALID;
    return RS_SCAN_COMPLETE;
}
/* END Lean: rs_scan_decoded */

RsScan rs_scan_program(RsWorkspace *w, RsSpan decoded)
{
    if (!w || !decoded.data || decoded.len > RS_MAX_WITNESS) return RS_SCAN_INVALID;
    /* A structural scan needs only the directory debit. It has no spend
     * context and must report markers even in a leaf with BUDGET 0. */
    Machine m = {.w = w, .result.remaining = UINT32_MAX,
                 .program_start = decoded.data, .program_length = decoded.len};
    return (RsScan)rs_scan_decoded(&m, decoded);
}
