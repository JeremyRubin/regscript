#include "internal.h"

/* BEGIN Lean: rs_take */
bool rs_take(Reader *r, size_t n, RsSpan *out)
{
    if (n > r->bytes.len - r->pos) return false;
    if (out) *out = (RsSpan){r->bytes.data ? r->bytes.data + r->pos : NULL, n};
    r->pos += n;
    return true;
}
/* END Lean: rs_take */

/* BEGIN Lean: rs_byte */
bool rs_byte(Reader *r, uint8_t *out)
{
    if (r->pos == r->bytes.len) return false;
    *out = r->bytes.data[r->pos++];
    return true;
}
/* END Lean: rs_byte */

/* BEGIN Lean: rs_uleb32 */
bool rs_uleb32(Reader *r, uint32_t *out)
{
    uint32_t value = 0;
    for (unsigned shift = 0; shift <= 28; shift += 7) {
        uint8_t byte;
        if (!rs_byte(r, &byte)) return false;
        if (shift == 28 && byte > 15) return false;
        value |= (uint32_t)(byte & 127) << shift;
        if (byte < 128) {
            if (shift != 0 && byte == 0) return false;
            *out = value;
            return true;
        }
    }
    return false;
}
/* END Lean: rs_uleb32 */

/* BEGIN Lean: rs_compact */
bool rs_compact(Reader *r, uint64_t *out)
{
    uint8_t marker;
    if (!rs_byte(r, &marker)) return false;
    if (marker < 253) {
        *out = marker;
        return true;
    }
    unsigned width = 2u << (marker - 253);
    RsSpan payload;
    if (!rs_take(r, width, &payload)) return false;
    uint64_t value = 0;
    for (unsigned i = 0; i < width; ++i) value |= (uint64_t)payload.data[i] << (8 * i);
    *out = value;
    return value >= (width == 2 ? 253u : width == 4 ? UINT64_C(65536) : UINT64_C(1) << 32);
}
/* END Lean: rs_compact */

/* The register test lets named-register access skip the stack reserve check.
 * Every live overflow slot was allocated by a previous write. */
/* BEGIN Lean: cell_is_resident */
static bool cell_is_resident(const RsWorkspace *w, unsigned slot)
{
    return slot < RS_REGISTERS || slot < w->resident_slots;
}
/* END Lean: cell_is_resident */

/* BEGIN Lean: read_cell */
static bool read_cell(Machine *m, unsigned slot, RsSpan *out)
{
    RsWorkspace *w = m->w;
    const uint8_t *data = cell_is_resident(w, slot)
        ? w->payload + slot * w->cell_width
        : w->overflow[slot - w->resident_slots];
    size_t len = w->length[slot];
    if (len > w->cell_width) return w->external->fetch(m, data, len, out);
    *out = (RsSpan){data, len};
    return true;
}
/* END Lean: read_cell */

#include "deques.inc"

/* BEGIN Lean: rs_source */
bool rs_source(Machine *m, uint8_t selector, RsSpan *out)
{
    static const uint8_t small[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
    static const uint8_t zeros[15] = {0};
    if (selector < RS_REGISTERS) return read_cell(m, selector, out);
    if (selector >= 0x10 && selector <= 0x1f) *out = (RsSpan){small + (selector - 0x10), 1};
    else if (selector >= 0x20 && selector <= 0x2f) *out = (RsSpan){zeros, selector - 0x20u};
    else if (selector == 0x30 && m->in_loop) *out = (RsSpan){&m->ordinal, 1};
    else if (selector >= 0x40 && selector <= 0x7f && m->deques) return deque_source(m, selector, out);
    else return false;
    return true;
}
/* END Lean: rs_source */

/* BEGIN Lean: rs_operand */
bool rs_operand(Machine *m, Reader *r, RsSpan *out)
{
    uint8_t selector;
    return rs_byte(r, &selector) && rs_source(m, selector, out);
}
/* END Lean: rs_operand */

/* Stack cells have one owner. Live indices occupy opposite ends of order[].
 * A released cell keeps the free-list link in its length entry. Its bytes
 * remain readable by the current instruction until the next value write. */
/* BEGIN Lean: alloc_cell */
static uint16_t alloc_cell(Machine *m)
{
    if (m->free_head == UINT16_MAX) return m->used++;
    uint16_t id = m->free_head;
    m->free_head = m->w->length[RS_REGISTERS + id];
    return id;
}
/* END Lean: alloc_cell */

/* BEGIN Lean: release_cell */
static void release_cell(Machine *m, uint16_t id)
{
    m->w->length[RS_REGISTERS + id] = m->free_head;
    m->free_head = id;
}
/* END Lean: release_cell */

/* BEGIN Lean: write_cell */
static bool write_cell(Machine *m, unsigned slot, RsSpan value)
{
    RsWorkspace *w = m->w;
    uint8_t *data;
    if (cell_is_resident(w, slot)) {
        data = w->payload + slot * w->cell_width;
    } else {
        data = rs_overflow_data(w, slot - w->resident_slots);
        if (!data) return false;
    }
    if (value.len > w->cell_width) {
        if (!w->external->store(m, data, value)) return false;
    } else if (value.len) {
        memmove(data, value.data, value.len);
    }
    w->length[slot] = (uint16_t)value.len;
    return true;
}
/* END Lean: write_cell */

/* BEGIN Lean: push */
static bool push(Machine *m, bool alt, RsSpan value)
{
    if (m->deques) return !alt && deque_push(m->deques, 0, value, false);
    if (value.len > RS_VALUE_BYTES || m->main_count + m->alt_count == RS_STACK_LIMIT) return false;
    uint16_t id = alloc_cell(m);
    size_t pos = alt ? RS_STACK_LIMIT - 1 - m->alt_count++ : m->main_count++;
    m->w->order[pos] = id;
    return write_cell(m, RS_REGISTERS + id, value);
}
/* END Lean: push */

/* BEGIN Lean: rs_write_value */
bool rs_write_value(Machine *m, unsigned dst, RsSpan value)
{
    if (dst == RS_REGISTERS) return push(m, false, value);
    if (dst >= RS_REGISTERS || value.len > RS_VALUE_BYTES) return false;
    return write_cell(m, dst, value);
}
/* END Lean: rs_write_value */

/* BEGIN Lean: rs_alt_push */
bool rs_alt_push(Machine *m, RsSpan value)
{
    return push(m, true, value);
}
/* END Lean: rs_alt_push */

/* BEGIN Lean: rs_alt_pop */
bool rs_alt_pop(Machine *m, RsSpan *out)
{
    if (m->deques) return false;
    if (!m->alt_count) return false;
    uint16_t id = m->w->order[RS_STACK_LIMIT - m->alt_count--];
    if (!read_cell(m, RS_REGISTERS + id, out)) return false;
    release_cell(m, id);
    return true;
}
/* END Lean: rs_alt_pop */

/* BEGIN Lean: rs_stack_at */
bool rs_stack_at(Machine *m, size_t index, bool remove, RsSpan *out)
{
    if (m->deques) return false;
    if (index >= m->main_count) return false;
    size_t pos = m->main_count - 1 - index;
    uint16_t *order = m->w->order;
    uint16_t id = order[pos];
    unsigned slot = RS_REGISTERS + id;
    /* PEEK and TAKE pay for the value and any index shift before fetching. */
    if (!debit(m, units(m->w->length[slot], 8) + (remove ? index : 0)) || !read_cell(m,
            slot, out)) return false;
    if (remove) {
        memmove(order + pos, order + pos + 1, index * sizeof(*order));
        --m->main_count;
        release_cell(m, id);
    }
    return true;
}
/* END Lean: rs_stack_at */

/* BEGIN Lean: append_segment */
static bool append_segment(Machine *m, uint8_t selector, RsSpan parts[64], size_t *used)
{
    if (selector >= 0x80 && selector <= 0xbf) {
        unsigned k = selector - 0x80 + 1;
        if (m->deques) {
            if (!m->deques->count || *used + k > 64) return false;
            DequeBank *bank = &m->deques->banks[0];
            if (k > bank->count) return false;
            bank->count -= k;
            for (unsigned i = 0; i < k; ++i)
                parts[(*used)++] = deque_value(m->deques, bank, bank->count + i);
            return true;
        }
        if (k > m->main_count || *used + k > 64) return false;
        m->main_count -= (uint16_t)k;
        for (unsigned j = 0; j < k; ++j) {
            uint16_t id = m->w->order[m->main_count + j];
            if (!read_cell(m, RS_REGISTERS + id, &parts[(*used)++])) return false;
            release_cell(m, id);
        }
    } else {
        if (*used == 64 || !rs_source(m, selector, &parts[*used])) return false;
        ++*used;
    }
    return true;
}
/* END Lean: append_segment */

/* BEGIN Lean: rs_segments */
bool rs_segments(Machine *m, Reader *r, RsSpan parts[64], size_t *count)
{
    uint8_t n;
    if (!rs_byte(r, &n) || n > 64 || !debit(m, units(n, 8))) return false;
    size_t used = 0;
    for (unsigned i = 0; i < n; ++i) {
        uint8_t selector;
        if (!rs_byte(r, &selector) || !append_segment(m, selector, parts, &used)) return false;
    }
    *count = used;
    return debit(m, units(used, 8));
}
/* END Lean: rs_segments */

/* BEGIN Lean: rs_select_site */
void rs_select_site(Machine *m, uint32_t position)
{
    if (m->site != position) {
        m->site = position;
        m->cached_flags = 0;
    }
}
/* END Lean: rs_select_site */
