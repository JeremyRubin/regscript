/* Deque slots are laid out once at entry. Only [first, first+count) modulo
 * capacity is live; removing a value cannot make its old slot readable. */
static uint32_t deque_index(const DequeBank *bank, uint32_t forward)
{
    uint32_t index = bank->first + forward;
    return index < bank->capacity ? index : index - bank->capacity;
}

static uint8_t *deque_slot(const Deques *d, const DequeBank *bank, uint32_t forward)
{
    return d->arena + bank->offset + deque_index(bank, forward) * bank->stride;
}

static RsSpan deque_value(const Deques *d, const DequeBank *bank, uint32_t forward)
{
    const uint8_t *slot = deque_slot(d, bank, forward);
    if (bank->stride == bank->width) return (RsSpan){slot, bank->width};
    size_t size = (unsigned)slot[0] | ((unsigned)slot[1] << 8);
    return (RsSpan){slot + 2, size};
}

static bool deque_store(Deques *d, DequeBank *bank, uint32_t forward, RsSpan value)
{
    bool fixed = bank->stride == bank->width;
    if (value.len > bank->width || (fixed && value.len != bank->width)) return false;
    uint8_t *slot = deque_slot(d, bank, forward);
    if (!fixed) {
        slot[0] = (uint8_t)value.len;
        slot[1] = (uint8_t)(value.len >> 8);
        slot += 2;
    }
    if (value.len) memmove(slot, value.data, value.len);
    return true;
}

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

static bool deque_pop(Deques *d, unsigned id, bool oldest, RsSpan *out)
{
    if (id >= d->count || !d->banks[id].count) return false;
    DequeBank *bank = &d->banks[id];
    *out = deque_value(d, bank, oldest ? 0 : bank->count - 1);
    if (oldest) bank->first = deque_index(bank, 1);
    --bank->count;
    return true;
}

bool rs_deque_peek(const Deques *d, unsigned id, uint64_t age, RsSpan *out)
{
    if (id >= d->count || age >= d->banks[id].count) return false;
    const DequeBank *bank = &d->banks[id];
    *out = deque_value(d, bank, bank->count - 1 - (uint32_t)age);
    return true;
}

static bool deque_read(Machine *m, unsigned id, uint64_t age, RsSpan *out)
{
    return rs_deque_peek(m->deques, id, age, out) && debit(m, units(out->len, 8));
}

/* Vector inputs retain their borrowed spans until the instruction writes
 * its result. Removing a suffix never moves or clears any of its slots. */
static bool deque_stack_at(Machine *m, size_t age, bool remove, RsSpan *out)
{
    Deques *d = m->deques;
    if (!deque_read(m, 0, age, out)) return false;
    if (!remove) return true;
    DequeBank *bank = &d->banks[0];
    if (age) {
        if (!debit(m, age * units(bank->stride, 8))) return false;
        memcpy(d->removed, out->data, out->len);
        out->data = d->removed;
        uint32_t pos = bank->count - 1 - (uint32_t)age;
        for (; pos + 1 < bank->count; ++pos)
            memcpy(deque_slot(d, bank, pos), deque_slot(d, bank, pos + 1), bank->stride);
    }
    --bank->count;
    return true;
}

static bool deque_source(Machine *m, uint8_t selector, RsSpan *out)
{
    unsigned id = (selector - 0x40u) >> 3;
    unsigned mode = selector & 7u;
    if (mode <= 5) return deque_read(m, id, mode, out);
    if (!m->in_loop || id >= m->deques->count) return false;
    uint32_t count = m->deques->banks[id].count;
    if (m->ordinal >= count) return false;
    return deque_read(m, id, mode == 6 ? m->ordinal : count - 1 - m->ordinal, out);
}

static bool deque_age(Machine *m, Reader *r, uint8_t operand, uint64_t *age)
{
    if (operand < 0x40) {
        *age = operand;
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

bool rs_deque_op(Machine *m, Reader *r, unsigned kind, unsigned reg)
{
    enum { READ, WRITE, PUSH, POP, POPFRONT, COUNT, BWRITE };
    unsigned op, bank;
    if (kind < 0xa0) {
        op = (kind - 0x40) >> 4;
        bank = kind & 15;
    } else {
        uint8_t id;
        if (!rs_byte(r, &id)) return false;
        op = kind - 0xa0;
        bank = id;
    }
    Deques *d = m->deques;
    if (bank >= d->count) return false;
    RsSpan value;
    switch (op) {
    case READ: case BWRITE: {
        uint8_t operand;
        uint64_t age;
        if (!rs_byte(r, &operand) || !deque_age(m, r, operand, &age)) return false;
        if (op == READ) return deque_read(m, bank, age, &value) && rs_write_value(m, reg, value);
        DequeBank *target = &d->banks[bank];
        return age < target->count && read_cell(m, reg, &value) && debit(m, units(value.len, 8)) &&
               deque_store(d, target, target->count - 1 - (uint32_t)age, value);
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
