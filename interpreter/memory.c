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

/* In a declared layout only registers use this path. The first write
 * to a preserved register makes its shadow readable for this call. */
/* BEGIN Lean: read_cell */
static bool read_cell(Machine *m, unsigned slot, RsSpan *out)
{
    if (m->deques && (m->deques->dirty & (1u << slot))) {
        RegisterShadow *shadow = m->deques->shadow;
        *out = (RsSpan){shadow->data[slot], shadow->length[slot]};
        return true;
    }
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

/* Deque slots are laid out once at entry. Only [first, first+count) modulo
 * capacity is live; removing a value cannot make its old slot readable. */
/* BEGIN Lean: deque_index */
static uint32_t deque_index(const DequeBank *bank, uint32_t forward)
{
    uint32_t index = bank->first + forward;
    return index < bank->capacity ? index : index - bank->capacity;
}
/* END Lean: deque_index */

/* BEGIN Lean: deque_slot */
static uint8_t *deque_slot(const Deques *d, const DequeBank *bank, uint32_t forward)
{
    return d->arena + bank->offset + deque_index(bank, forward) * bank->stride;
}
/* END Lean: deque_slot */

/* BEGIN Lean: deque_value */
static RsSpan deque_value(const Deques *d, const DequeBank *bank, uint32_t forward)
{
    const uint8_t *slot = deque_slot(d, bank, forward);
    if (d->default_lengths)
        return (RsSpan){slot, d->default_lengths[deque_index(bank, forward)]};
    if (bank->stride == bank->width) return (RsSpan){slot, bank->width};
    size_t size = (unsigned)slot[0] | ((unsigned)slot[1] << 8);
    return (RsSpan){slot + 2, size};
}
/* END Lean: deque_value */

/* BEGIN Lean: deque_store */
static bool deque_store(Deques *d, DequeBank *bank, uint32_t forward, RsSpan value)
{
    bool fixed = !d->default_lengths && bank->stride == bank->width;
    if (value.len > bank->width || (fixed && value.len != bank->width)) return false;
    uint8_t *slot = deque_slot(d, bank, forward);
    if (d->default_lengths) {
        d->default_lengths[deque_index(bank, forward)] = (uint16_t)value.len;
    } else if (!fixed) {
        slot[0] = (uint8_t)value.len;
        slot[1] = (uint8_t)(value.len >> 8);
        slot += 2;
    }
    if (value.len) memmove(slot, value.data, value.len);
    return true;
}
/* END Lean: deque_store */

/* BEGIN Lean: deque_push */
static bool deque_push(Deques *d, unsigned id, RsSpan value, bool overwrite)
{
    if (id >= d->count) return false;
    DequeBank *bank = &d->banks[id];
    if ((!overwrite && bank->count == bank->capacity) ||
        !deque_store(d, bank, bank->count, value)) return false;
    if (bank->count < bank->capacity) ++bank->count;
    else bank->first = deque_index(bank, 1);
    return true;
}
/* END Lean: deque_push */

/* BEGIN Lean: deque_pop */
static bool deque_pop(Deques *d, unsigned id, bool oldest, RsSpan *out)
{
    if (id >= d->count || !d->banks[id].count) return false;
    DequeBank *bank = &d->banks[id];
    *out = deque_value(d, bank, oldest ? 0 : bank->count - 1);
    if (oldest) bank->first = deque_index(bank, 1);
    --bank->count;
    return true;
}
/* END Lean: deque_pop */

/* BEGIN Lean: rs_deque_peek */
bool rs_deque_peek(const Deques *d, unsigned id, uint64_t age, RsSpan *out)
{
    if (id >= d->count || age >= d->banks[id].count) return false;
    const DequeBank *bank = &d->banks[id];
    *out = deque_value(d, bank, bank->count - 1 - (uint32_t)age);
    return true;
}
/* END Lean: rs_deque_peek */

/* BEGIN Lean: deque_read */
static bool deque_read(Machine *m, unsigned id, uint64_t age, RsSpan *out)
{
    return rs_deque_peek(m->deques, id, age, out) && debit(m, units(out->len, 8));
}
/* END Lean: deque_read */

/* BEGIN Lean: deque_source */
static bool deque_source(Machine *m, uint8_t selector, RsSpan *out)
{
    unsigned id = (selector - 0x40u) >> 3;
    unsigned mode = selector & 7u;
    if (mode <= 5) return rs_deque_peek(m->deques, id, mode, out);
    if (!m->in_loop || id >= m->deques->count) return false;
    uint32_t count = m->deques->banks[id].count;
    if (m->ordinal >= count) return false;
    return rs_deque_peek(m->deques, id, mode == 6 ? m->ordinal : count - 1 - m->ordinal, out);
}
/* END Lean: deque_source */

/* During the scan the binding exists but the age arena does not. */
/* BEGIN Lean: rs_cursor */
bool rs_cursor(Deques *d, uint32_t selector, uint32_t n, unsigned *bank, uint64_t *age)
{
    if (!selector || selector > 2 * d->cursor_count) return false;
    unsigned slot = (selector - 1) / 2;
    *bank = d->cursor_banks[slot];
    if (!age) return true;
    uint8_t *position = d->ages + sizeof(uint32_t) * slot;
    int64_t next = n;
    if (selector & 1) {
        uint32_t previous;
        memcpy(&previous, position, sizeof(previous));
        int64_t delta = n >> 1;
        if (n & 1) delta = -delta - 1;
        next = previous + delta;
    }
    if (next < 0 || next >= d->banks[*bank].count) return false;
    uint32_t live = (uint32_t)next;
    memcpy(position, &live, sizeof(live));
    *age = live;
    return true;
}
/* END Lean: rs_cursor */

/* BEGIN Lean: deque_age */
static bool deque_age(Machine *m, Reader *r, unsigned bank, uint8_t operand, uint64_t *age)
{
    if (operand < 0x40) {
        *age = operand;
    } else if (operand >= 0xf0 && operand <= 0xf7) {
        uint8_t upper;
        if (!rs_byte(r, &upper)) return false;
        *age = 64u + (operand - 0xf0u) + 8u * upper;
    } else if (operand == 0xf8) {
        uint32_t selector, n;
        unsigned bound;
        return rs_uleb32(r, &selector) && rs_uleb32(r, &n) &&
               rs_cursor(m->deques, selector, n, &bound, age) && bound == bank;
    } else if (operand == 0xff) {
        uint32_t extended;
        if (!rs_uleb32(r, &extended)) return false;
        *age = extended;
    } else if (operand >= 0xc0 && operand < 0xc0 + RS_REGISTERS) {
        RsSpan word;
        if (!read_cell(m, operand - 0xc0, &word) || word.len != 8) return false;
        *age = 0;
        for (unsigned i = 0; i < 8; ++i) *age = (*age << 8) | word.data[i];
    } else if (!m->in_loop) {
        return false;
    } else if (operand < 0x80) {
        *age = operand - 0x40u + m->ordinal;
    } else if (operand < 0xc0) {
        if (operand - 0x80u < m->ordinal) return false;
        *age = operand - 0x80u - m->ordinal;
    } else if (operand >= 0xd0 && operand < 0xf0) {
        *age = operand - 0xd0u + 2u * m->ordinal;
    } else {
        return false;
    }
    return true;
}
/* END Lean: deque_age */

/* BEGIN Lean: rs_deque_op */
bool rs_deque_op(Machine *m, Reader *r, unsigned kind, unsigned reg)
{
    enum { READ, WRITE, PUSH, POP, POPFRONT, COUNT, BWRITE, PUSHFRONT };
    unsigned op, bank;
    if (kind < 0xa0) {
        op = (kind - 0x40) >> 4;
        bank = kind & 15;
    } else {
        uint8_t id;
        if (!rs_byte(r, &id)) return false;
        op = kind - 0xa0;
        if (op == PUSH && (id & 64)) {
            op = PUSHFRONT;
            id &= 0xbf;
        }
        bank = id;
    }
    Deques *d = m->deques;
    if (bank >= d->count) return false;
    RsSpan value;
    switch (op) {
    case READ: case BWRITE: {
        uint8_t operand;
        uint64_t age;
        if (!rs_byte(r, &operand) || !deque_age(m, r, bank, operand, &age)) return false;
        if (op == READ) return deque_read(m, bank, age, &value) && rs_write_value(m, reg, value);
        DequeBank *target = &d->banks[bank];
        return age < target->count && read_cell(m, reg, &value) && debit(m, units(value.len, 8)) &&
               deque_store(d, target, target->count - 1 - (uint32_t)age, value);
    }
    case PUSHFRONT: {
        DequeBank *target = &d->banks[bank];
        if (target->count == target->capacity || !read_cell(m, reg, &value) ||
                !debit(m, units(value.len, 8))) return false;
        target->first = target->first ? target->first - 1 : target->capacity - 1;
        if (!deque_store(d, target, 0, value)) return false;
        ++target->count;
        return true;
    }
    case WRITE: case PUSH:
        return read_cell(m, reg, &value) && debit(m, units(value.len, 8)) &&
               deque_push(d, bank, value, op == WRITE);
    case POP: case POPFRONT:
        return deque_pop(d, bank, op == POPFRONT, &value) && debit(m, units(value.len, 8)) &&
               rs_write_value(m, reg, value);
    case COUNT: {
        uint32_t n = d->banks[bank].count;
        uint8_t word[8] = {0, 0, 0, 0, (uint8_t)(n >> 24), (uint8_t)(n >> 16),
                           (uint8_t)(n >> 8), (uint8_t)n};
        return rs_write_value(m, reg, (RsSpan){word, sizeof(word)});
    }
    default: return false;
    }
}
/* END Lean: rs_deque_op */

/* BEGIN Lean: rs_source */
bool rs_source(Machine *m, uint8_t selector, RsSpan *out)
{
    static const uint8_t small[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
    static const uint8_t zeros[256] = {0};
    static const uint16_t lengths[16] = {0, 256, 2, 3, 4, 5, 6, 7, 8, 12, 16, 24, 32, 48, 64, 128};
    if (selector < RS_REGISTERS) return read_cell(m, selector, out);
    if (selector >= 0x10 && selector <= 0x1f) *out = (RsSpan){small + (selector - 0x10), 1};
    else if (selector >= 0x20 && selector <= 0x2f) *out = (RsSpan){zeros, m->deques ? lengths[selector & 15] : selector - 0x20u};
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
    if (m->deques && (m->deques->preserve & (1u << slot))) {
        RegisterShadow *shadow = m->deques->shadow;
        if (value.len) memmove(shadow->data[slot], value.data, value.len);
        shadow->length[slot] = (uint16_t)value.len;
        m->deques->dirty |= 1u << slot;
        return true;
    }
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
    return rs_byte(r, &n) && rs_segment_list(m, r, parts, count, n);
}
/* END Lean: rs_segments */

/* BEGIN Lean: rs_segment_list */
bool rs_segment_list(Machine *m, Reader *r, RsSpan parts[64], size_t *count, unsigned n)
{
    if (n > 64 || !debit(m, units(n, 8))) return false;
    size_t used = 0;
    for (unsigned i = 0; i < n; ++i) {
        uint8_t selector;
        if (!rs_byte(r, &selector) || !append_segment(m, selector, parts, &used)) return false;
    }
    *count = used;
    return debit(m, units(used, 8));
}
/* END Lean: rs_segment_list */
