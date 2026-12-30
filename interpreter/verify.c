/* SPDX-License-Identifier: BSD-3-Clause */
#include "internal.h"
#include "policy.h"
#include "packed.h"
#include <stdlib.h>

enum { MAX_REPEAT = 4, MAX_IF = 32 };

typedef struct {
    uint32_t parent_end, resume;
    uint8_t outer_ordinal, repeat_len;
    uint16_t visits_left; /* Zero visits_left denotes IF. */
} Frame;

typedef enum { INVALID, COMPLETE, SUCCESS_MARKER, WALK_MORE } Outcome;

/* BEGIN Lean: skip_literal */
static bool skip_literal(Reader *r, uint64_t len)
{
    return len <= r->bytes.len - r->pos && rs_take(r, (size_t)len, NULL);
}
/* END Lean: skip_literal */

/* BEGIN Lean: skip_vector */
static bool skip_vector(Reader *r, unsigned prefix)
{
    uint8_t count;
    return rs_take(r, prefix, NULL) && rs_byte(r, &count) && rs_take(r, count, NULL);
}
/* END Lean: skip_vector */

/* BEGIN Lean: scan_base */
static Outcome scan_base(Reader *r, unsigned op)
{
    static const uint8_t fixed[16] = {[OP_READ] = 1, [OP_JOIN_BITS] = 4, [OP_PATH] = 5,
            [OP_SIGHASH] = 1};
    bool ok;
    switch (op) {
    case OP_JOIN:
        ok = skip_vector(r, 0);
        break;
    case OP_CHAIN:
        ok = skip_vector(r, 4);
        break;
    default:
        ok = fixed[op] && rs_take(r, fixed[op], NULL);
        break;
    }
    return ok ? COMPLETE : INVALID;
}
/* END Lean: scan_base */

/* BEGIN Lean: scan_policy */
static Outcome scan_policy(Reader *r, unsigned kind)
{
    uint64_t n;
    uint8_t width;
    unsigned arity;
    switch (kind) {
    case P_LOADCURVE:
        if (!rs_byte(r, &width)) return INVALID;
        if (width) return rs_take(r, 6u * width, NULL) ? COMPLETE : INVALID;
        if (!rs_compact(r, &n)) return INVALID;
        return n <= 1 ? COMPLETE : SUCCESS_MARKER;
    case P_CONST:
        return rs_compact(r, &n) && skip_literal(r, n) ? COMPLETE : INVALID;
    case P_ARG:
    case P_LOAD32:
    case P_LOADCOMPACT:
        arity = 0;
        break;
    case P_NOT:
    case P_SIZE:
    case P_VERIFY:
    case P_MOVE:
    case P_ABS_HEIGHT:
    case P_REL_BLOCKS:
    case P_ABS_TIME:
    case P_REL_TIME512:
    case P_INVERT:
    case P_BYTEREV:
    case P_PACKCOMPACT:
        arity = 1;
        break;
    case P_EQUAL:
    case P_ADD:
    case P_SUB:
    case P_NUMEQUAL:
    case P_LT:
    case P_BOOLAND:
    case P_BOOLOR:
    case P_XOR:
    case P_OR:
    case P_AND:
    case P_PACK:
    case P_UNPACK:
        arity = 2;
        break;
    case P_BIP340SCHNORRVERIFY:
        arity = 3;
        break;
    default:
        return SUCCESS_MARKER;
    }
    return rs_take(r, arity, NULL) ? COMPLETE : INVALID;
}
/* END Lean: scan_policy */

/* BEGIN Lean: charge_repeat */
static bool charge_repeat(Machine *m, uint8_t length)
{
    return length && debit(m, units(length, 8));
}
/* END Lean: charge_repeat */

/* The caller has bounded the body and charged an executing REPEAT. */
/* BEGIN Lean: enter_repeat */
static void enter_repeat(Machine *m, Reader *r, Frame *f, uint8_t *ordinal, uint8_t last_ordinal,
        uint8_t length, bool scan)
{
    uint32_t end = (uint32_t)(r->pos + length);
    *f = (Frame){.parent_end = (uint32_t)r->bytes.len, .resume = end, .outer_ordinal = m->ordinal,
            .repeat_len = length, .visits_left = scan ? 1 : (uint16_t)last_ordinal + 1};
    if (!scan) {
        *ordinal = 0;
        m->in_loop = true;
        m->ordinal = 0;
    }
    r->bytes.len = end;
}
/* END Lean: enter_repeat */

/* A scan starts in the true arm and visits the false arm at its boundary. */
/* BEGIN Lean: enter_branch */
static bool enter_branch(Machine *m, Reader *r, Frame *f, uint8_t selector, uint64_t yes_size,
        uint64_t no_size, bool scan)
{
    if (yes_size > r->bytes.len - r->pos) return false;
    uint32_t split = (uint32_t)(r->pos + yes_size);
    if (no_size > r->bytes.len - split) return false;
    uint32_t resume = (uint32_t)(split + no_size);
    bool enter_true = true;
    if (!scan) {
        RsSpan condition;
        if (!rs_source(m, selector, &condition)) return false;
        if ((selector < 15 || selector >= 0x40) && condition.len != 8) return false;
        enter_true = false;
        if (selector < 0x20 || selector >= 0x30) {
            for (size_t i = 0; i < condition.len; ++i) enter_true |= condition.data[i] != 0;
        }
    }
    *f = (Frame){.parent_end = (uint32_t)r->bytes.len, .resume = resume};
    if (!enter_true) r->pos = split;
    r->bytes.len = enter_true ? split : resume;
    return true;
}
/* END Lean: enter_branch */

/* A nonzero visit count belongs to the active REPEAT frame. */
/* BEGIN Lean: next_repeat */
static bool next_repeat(Frame *f, uint8_t *ordinal, Machine *m, Reader *r)
{
    if (!--f->visits_left) return false;
    m->ordinal = ++*ordinal;
    r->pos = f->resume - f->repeat_len;
    return true;
}
/* END Lean: next_repeat */

typedef struct {
    Reader reader;
    Frame frames[MAX_IF + MAX_REPEAT];
    uint8_t ordinals[MAX_REPEAT];
    unsigned depth, loops;
    bool definition;
} WalkState;

static Outcome batch_visit(Machine *m, WalkState *s, unsigned header, bool scan, bool more);

/* BEGIN Lean: scan_deque_op */
static bool scan_deque_op(Machine *m, Reader *r, unsigned kind)
{
    uint8_t bank = kind & 15;
    if (kind >= 0xa0 && !rs_byte(r, &bank)) return false;
    if ((kind >> 4) != 4 && kind != 0xa0 && kind != 0xa6) return true;
    uint8_t age;
    uint32_t distance;
    if (!rs_byte(r, &age)) return false;
    if (age >= 0xf0 && age <= 0xf7) return rs_take(r, 1, NULL);
    if (age == 0xf8) {
        unsigned bound;
        uint32_t selector;
        return rs_uleb32(r, &selector) && rs_uleb32(r, &distance) && rs_cursor(m->deques,
                selector, distance, &bound, NULL) && bound == bank;
    }
    return age != 0xff || rs_uleb32(r, &distance);
}
/* END Lean: scan_deque_op */

/* SPECSTR hashes TapLeaf, TapBranch, TapSighash, TapTweak, BIP0340/challenge
 * and RegisterScript/BIP340SCHNORR/expand. ID 6 is the raw SLH-DSA prefix. */
/* BEGIN Lean: packed_constant */
static Outcome packed_constant(Machine *m, Reader *r, unsigned dst, bool scan)
{
    if (r->pos == r->bytes.len) return INVALID;
    if (rs_peek(r) != 255) {
        if (scan) return scan_policy(r, P_CONST);
        return rs_policy_op(m, r, P_CONST, dst) ? COMPLETE : INVALID;
    }
    ++r->pos;
    uint64_t id;
    if (!rs_compact(r, &id)) return INVALID;
    if (id > 6) return SUCCESS_MARKER;
    if (scan) return COMPLETE;
    static const uint8_t strings[7][32] = {{0xae, 0xea, 0x8f, 0xdc, 0x42, 0x8, 0x98, 0x31,
            0x5, 0x73, 0x4b, 0x58, 0x8, 0x1d, 0x1e, 0x26, 0x38, 0xd3, 0x5f, 0x1c, 0xb5,
            0x40, 0x8, 0xd4, 0xd3, 0x57, 0xca, 0x3, 0xbe, 0x78, 0xe9, 0xee}, {0x19, 0x41,
            0xa1, 0xf2, 0xe5, 0x6e, 0xb9, 0x5f, 0xa2, 0xa9, 0xf1, 0x94, 0xbe, 0x5c, 0x1,
            0xf7, 0x21, 0x6f, 0x33, 0xed, 0x82, 0xb0, 0x91, 0x46, 0x34, 0x90, 0xd0, 0x5b,
            0xf5, 0x16, 0xa0, 0x15}, {0xf4, 0xa, 0x48, 0xdf, 0x4b, 0x2a, 0x70, 0xc8, 0xb4,
            0x92, 0x4b, 0xf2, 0x65, 0x46, 0x61, 0xed, 0x3d, 0x95, 0xfd, 0x66, 0xa3, 0x13,
            0xeb, 0x87, 0x23, 0x75, 0x97, 0xc6, 0x28, 0xe4, 0xa0, 0x31}, {0xe8, 0xf, 0xe1,
            0x63, 0x9c, 0x9c, 0xa0, 0x50, 0xe3, 0xaf, 0x1b, 0x39, 0xc1, 0x43, 0xc6, 0x3e,
            0x42, 0x9c, 0xbc, 0xeb, 0x15, 0xd9, 0x40, 0xfb, 0xb5, 0xc5, 0xa1, 0xf4, 0xaf,
            0x57, 0xc5, 0xe9}, {0x7b, 0xb5, 0x2d, 0x7a, 0x9f, 0xef, 0x58, 0x32, 0x3e, 0xb1,
            0xbf, 0x7a, 0x40, 0x7d, 0xb3, 0x82, 0xd2, 0xf3, 0xf2, 0xd8, 0x1b, 0xb1, 0x22,
            0x4f, 0x49, 0xfe, 0x51, 0x8f, 0x6d, 0x48, 0xd3, 0x7c}, {0x7a, 0xcd, 0x81, 0xac,
            0x18, 0xe2, 0x23, 0xca, 0x8d, 0x38, 0xb0, 0x29, 0x25, 0x7, 0xa7, 0x37, 0x41,
            0x16, 0x4a, 0x87, 0x7c, 0x25, 0x72, 0xa8, 0xfd, 0x35, 0x8e, 0x77, 0xd0, 0xed,
            0xe, 0x6}, {0x0, 0x1e, 0x42, 0x69, 0x74, 0x63, 0x6f, 0x69, 0x6e, 0x2f, 0x50,
            0x32, 0x4d, 0x52, 0x2f, 0x53, 0x4c, 0x48, 0x2d, 0x44, 0x53, 0x41, 0x2d, 0x53,
            0x48, 0x41, 0x32, 0x2d, 0x31, 0x32, 0x38, 0x73}};
    return debit(m, 4) && rs_write_value(m, dst, (RsSpan){strings[id], 32}) ? COMPLETE : INVALID;
}
/* END Lean: packed_constant */

/* BEGIN Lean: packed_policy */
static Outcome packed_policy(Machine *m, Reader *r, unsigned dst, bool scan)
{
    uint8_t kind;
    if (!rs_byte(r, &kind)) return INVALID;
    if (kind == 0 || kind == 0x16 || kind == 0x17) {
        RsSlice slice;
        return (scan ? rs_slice_fields(r, kind, &slice) : rs_packed_slice(m, r, kind, dst)) ? COMPLETE : INVALID;
    }
    if (kind == 0xc || (kind >= 0xb0 && kind <= 0xbf)) return (scan ? rs_take(r, kind == 0xc ? 5 : 2,
            NULL) : rs_packed_product(m, r, kind, dst)) ? COMPLETE : INVALID;
    if (kind >= 0x40 && kind <= 0xa6) {
        if (dst == RS_REGISTERS) return INVALID;
        return (scan ? scan_deque_op(m, r, kind) : rs_deque_op(m, r, kind, dst)) ? COMPLETE : INVALID;
    }
    if (kind == 3 || (kind >= 0xd && kind <= 0x14) || (kind >= 0x18 && kind <= 0x23) || kind >= 0x2f) return SUCCESS_MARKER;
    if (scan) return scan_policy(r, kind);
    return rs_policy_op(m, r, kind, dst) ? COMPLETE : INVALID;
}
/* END Lean: packed_policy */

/* BEGIN Lean: packed_control */
static Outcome packed_control(Machine *m, WalkState *s, unsigned header, bool scan)
{
    Reader *r = &s->reader;
    if (header == 0x53) {
        uint8_t selector;
        uint64_t yes, no;
        if ((s->depth - s->loops) >= MAX_IF || !rs_byte(r, &selector) || !rs_compact(r,
                &yes) || !rs_compact(r, &no) || !enter_branch(m, r, &s->frames[s->depth],
                selector, yes, no, scan)) return INVALID;
        ++s->depth;
        return COMPLETE;
    }
    if (header >= 0x5c && header <= 0x5e) return batch_visit(m, s, header, scan, false);
    static const uint8_t effects[16] = {[2] = P_VERIFY, [5] = P_LOADCURVE, [6] = P_ABS_HEIGHT,
            [7] = P_REL_BLOCKS, [8] = P_ABS_TIME, [9] = P_REL_TIME512};
    unsigned kind = effects[header & 15];
    if (!kind) return SUCCESS_MARKER;
    if (scan) return scan_policy(r, kind);
    return rs_policy_op(m, r, kind, 0) ? COMPLETE : INVALID;
}
/* END Lean: packed_control */

/* BEGIN Lean: packed_instruction */
static Outcome packed_instruction(Machine *m, WalkState *s, uint8_t header, bool scan)
{
    Reader *r = &s->reader;
    unsigned op = header >> 4, dst = header & 15;
    if (op == 8 || op == 15 || header == 0xcf) return SUCCESS_MARKER;
    if (op == 2) return packed_constant(m, r, dst, scan);
    if (op == OP_REPEAT) return packed_control(m, s, header, scan);
    if (op == OP_POLICY) return packed_policy(m, r, dst, scan);
    if (!scan) return rs_base_op(m, r, op, dst) ? COMPLETE : INVALID;
    uint8_t field, count;
    RsSlice slice;
    switch (op) {
    case OP_HASH:
        return rs_hash_fields(r, &field, &count) && rs_take(r, count, NULL) ? COMPLETE : INVALID;
    case OP_SLICE:
        return rs_slice_fields(r, RS_SLICE_SHORT, &slice) ? COMPLETE : INVALID;
    case OP_DIGITS:
        return rs_take(r, 3, NULL) ? COMPLETE : INVALID;
    case OP_REDUCE:
        if (!rs_take(r, 2, NULL) || !rs_byte(r, &field)) return INVALID;
        return ((field >> 3) & 15) < 6 ? COMPLETE : SUCCESS_MARKER;
    case OP_VERIFY_EQUAL:
        return rs_equality_field(r, &field, NULL) ? COMPLETE : INVALID;
    default:
        return scan_base(r, op);
    }
}
/* END Lean: packed_instruction */

/* The active range has a header. COMPLETE resumes the walk at the updated
 * cursor; INVALID and SUCCESS_MARKER terminate the whole pass. */
/* BEGIN Lean: walk_header */
static inline Outcome walk_header(Machine *m, bool scan, WalkState *s)
{
    Reader *r = &s->reader;
    uint8_t header = rs_next(r);
    if (!scan) {
        if (!debit(m, 1)) return INVALID;
        ++m->result.dispatches;
    }
    if (header != 0x50) return packed_instruction(m, s, header, scan);
    uint8_t last_ordinal, length;
    if (s->loops >= MAX_REPEAT || !rs_byte(r, &last_ordinal) || !rs_byte(r, &length) ||
            length > (r->bytes.len - r->pos)) return INVALID;
    if (!scan && !charge_repeat(m, length)) return INVALID;
    enter_repeat(m, r, &s->frames[s->depth], &s->ordinals[s->loops], last_ordinal, length, scan);
    ++s->depth;
    ++s->loops;
    return COMPLETE;
}
/* END Lean: walk_header */

/* BEGIN Lean: start_walk */
static inline void start_walk(WalkState *s, RsSpan program)
{
    s->reader = (Reader){program, 0};
    s->depth = s->loops = 0;
    s->definition = false;
}
/* END Lean: start_walk */

/* One transition either consumes a header, resumes a saved range, or
 * returns the terminal outcome of the pass. */
/* BEGIN Lean: walk_step */
static inline Outcome walk_step(Machine *m, bool scan, WalkState *s)
{
    Reader *r = &s->reader;
    if (r->pos != r->bytes.len) {
#ifdef RS_STEP_DEBUG
        if (rs_debug_before(m, scan, rs_reader_at(r, r->pos))) return INVALID;
#endif
        Outcome outcome = walk_header(m, scan, s);
        return outcome == COMPLETE ? WALK_MORE : outcome;
    }
    if (!s->depth) {
#ifdef RS_STEP_DEBUG
        if (!scan) rs_debug_exit(m);
#endif
        return COMPLETE;
    }
    Frame *f = &s->frames[s->depth - 1];
    if (f->visits_left) {
        if (next_repeat(f, &s->ordinals[s->loops - 1], m, r)) return WALK_MORE;
        --s->loops;
        if (!scan) {
            m->in_loop = s->loops != 0;
            m->ordinal = f->outer_ordinal;
        }
    } else if (scan && r->pos < f->resume) {
        /* At the true arm's end, scan the adjacent false arm. */
        r->bytes.len = f->resume;
        return WALK_MORE;
    }
    r->pos = f->resume;
    r->bytes.len = f->parent_end;
    --s->depth;
    return WALK_MORE;
}
/* END Lean: walk_step */

/* BEGIN Lean: walk */
static Outcome walk(Machine *m, RsSpan program, bool scan)
{
    WalkState s;
    start_walk(&s, program);
    Outcome outcome;
    do {
        outcome = walk_step(m, scan, &s);
    } while (outcome == WALK_MORE);
    return outcome;
}
/* END Lean: walk */

enum { MAX_ROUTINES = 255 };

/* Store the caller's bounded reader and keep the shared IF and REPEAT
 * frames in place. Each nested target starts strictly earlier. */
/* BEGIN Lean: call_deque_routine */
static bool call_deque_routine(Machine *m, WalkState *s, const DequeRoutine *def, bool batch)
{
    Deques *d = m->deques;
    if (d->call_count >= d->routine_count || def->repeats + s->loops > MAX_REPEAT ||
            def->conditionals + (s->depth - s->loops) > MAX_IF) return false;
    ReturnFrame *saved = &d->frames[d->call_count++];
    saved->start = rs_program_position(m, &s->reader, 0);
    saved->length = (uint32_t)s->reader.bytes.len;
    saved->resume = (uint32_t)s->reader.pos;
    saved->depth = (uint8_t)s->depth;
    saved->batch = batch;
    s->reader = (Reader){def->body, 0};
    return true;
}
/* END Lean: call_deque_routine */

/* Register writes cannot invalidate argument sources. Each cursor
 * movement is visible to subsequent arguments, including in this call. */
/* BEGIN Lean: batch_argument */
static bool batch_argument(Machine *m, Reader *r, unsigned reg, bool scan)
{
    uint32_t source, n;
    if (!rs_uleb32(r, &source) || !rs_uleb32(r, &n)) return false;
    RsSpan value;
    if (source == 0) {
        if (n > RS_VALUE_BYTES || !rs_take(r, n, &value)) return false;
    } else {
        unsigned bank;
        uint64_t age;
        if (!rs_cursor(m->deques, source, n, &bank, scan ? NULL : &age)) return false;
        if (!scan && !rs_deque_peek(m->deques, bank, age, &value)) return false;
    }
    return scan || (debit(m, 1 + units(value.len, 8)) && rs_write_value(m, reg, value));
}
/* END Lean: batch_argument */

/* Scan the whole list or execute one record. A terminator is allowed
 * only after a complete batch record. */
/* BEGIN Lean: batch_visit */
static Outcome batch_visit(Machine *m, WalkState *s, unsigned header, bool scan, bool more)
{
    Deques *d = m->deques;
    Reader *r = &s->reader;
    bool batch = header == 0x5d;
    bool restore = header == 0x5e;
    if (restore && (s->definition || d->call_count)) return INVALID;
    do {
        uint8_t id;
        if (!rs_byte(r, &id)) return INVALID;
        if (more && id == 255) return COMPLETE;
        if (id >= d->routine_count) return INVALID;
        const DequeRoutine *def = &d->routines[id];
        if (!scan && batch) {
#ifdef RS_STEP_DEBUG
            if (rs_debug_before(m, false, rs_reader_at(r, r->pos - 1))) return INVALID;
#endif
            if (!debit(m, 1)) return INVALID;
            ++m->result.dispatches;
        }
        if (!scan && restore) d->preserve = 0x7fff ^ def->return_mask;
        for (unsigned i = 0; i < def->arity; ++i) if (!batch_argument(m, r, i, scan)) return INVALID;
        if (s->definition && def->body.data >= rs_reader_at(r, 0)) return SUCCESS_MARKER;
        if (!scan) return call_deque_routine(m, s, def, batch) ? COMPLETE : INVALID;
        more = true;
    } while (batch);
    return COMPLETE;
}
/* END Lean: batch_visit */

/* BEGIN Lean: page_read */
static bool page_read(Machine *m, Reader *r, bool more)
{
    if (r->pos == r->bytes.len) return true;
    /* On a nonempty range a successful scan step consumes one header and returns WALK_MORE. */
    WalkState probe;
    start_walk(&probe, r->bytes);
    probe.reader.pos = r->pos;
    if (more || rs_peek(r) == 0x5d) {
        if (!more) ++probe.reader.pos;
        if (more && rs_peek(r) == 0xff) ++probe.reader.pos;
        else if (batch_visit(m, &probe, 0x5c, true, false) != COMPLETE) return false;
    } else if (walk_step(m, true, &probe) != WALK_MORE) return false;
    return rs_page_instruction(m, r, probe.reader.pos, more);
}
/* END Lean: page_read */

/* Unwind a call before resuming any enclosing IF or REPEAT. A nested
 * CLOBBER call shares the register mapping until we return to main. */
/* BEGIN Lean: run_deque_main */
static bool run_deque_main(Machine *m, RsSpan main)
{
    ReturnFrame frames[MAX_ROUTINES];
    RegisterShadow shadow;
    Deques *d = m->deques;
    d->frames = frames;
    d->shadow = &shadow;
    WalkState s;
    start_walk(&s, main);
    while (true) {
        if (d->call_count && s.reader.pos == s.reader.bytes.len && s.depth == d->frames[d->call_count - 1].depth) {
            const ReturnFrame *saved = &d->frames[--d->call_count];
            rs_resume(m, &s.reader, saved);
            if (!d->call_count) d->dirty = d->preserve = 0;
            if (saved->batch) {
                if (m->v->pages && !page_read(m, &s.reader, true)) return false;
                if (batch_visit(m, &s, 0x5d, false, true) != COMPLETE) return false;
            }
        } else {
            if (m->v->pages && !page_read(m, &s.reader, false)) return false;
            Outcome status = walk_step(m, false, &s);
            if (status != WALK_MORE) return status == COMPLETE;
        }
    }
}
/* END Lean: run_deque_main */

/* BEGIN Lean: scan_deque_routine */
static Outcome scan_deque_routine(Machine *m, DequeRoutine *def)
{
    WalkState s;
    start_walk(&s, def->body);
    s.definition = true;
    def->conditionals = def->repeats = 0;
    while (s.depth || s.reader.pos < s.reader.bytes.len) {
        Outcome status = walk_step(m, true, &s);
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

/* BEGIN Lean: run_deque_program */
static bool run_deque_program(Machine *m, RsSpan program)
{
    Reader reader = {program, 0};
    Deques d = {0};
    DequeRoutine defs[MAX_ROUTINES];
    m->deques = &d;
    RsSpan main;
    if (!deque_layout(m, &reader, &d.bank_bytes) || !rs_directory_ranges(&reader, defs,
            d.routine_count) || !rs_take(&reader, program.len - reader.pos, &main)) return false;
    d.routines = defs;
    for (unsigned i = 0; i < d.routine_count; ++i) {
        if (i && defs[i].body.data == defs[i - 1].body.data) {
            defs[i].repeats = defs[i - 1].repeats;
            defs[i].conditionals = defs[i - 1].conditionals;
            continue;
        }
        Outcome routine = scan_deque_routine(m, &defs[i]);
        if (routine != COMPLETE) return routine == SUCCESS_MARKER;
    }
    Outcome status = walk(m, main, true);
    if (status != COMPLETE) return status == SUCCESS_MARKER;
    memset(m->w->length, 0, RS_REGISTERS * sizeof(m->w->length[0]));
    /* Reuse the reserved bytes after the registers when the arena fits. */
    size_t cursor_bytes = sizeof(uint32_t) * d.cursor_count;
    size_t size = d.bank_bytes;
    RsWorkspace *w = m->w;
    size_t reserve = (size_t)(w->resident_slots - RS_REGISTERS) * w->cell_width;
    uint8_t *owned = NULL;
    uint8_t *storage = w->payload + RS_REGISTERS * w->cell_width;
    if (d.has_arrays || size > reserve) {
        /* Fresh zero backing makes every initially live slot a valid value. */
        owned = d.has_arrays ? calloc(1, size) : malloc(size);
        if (!owned) {
            w->error = RS_WORKSPACE_ALLOCATION;
            return false;
        }
        storage = owned;
    }
    d.ages = w->ages;
    if (cursor_bytes) memset(d.ages, 0, cursor_bytes);
    d.arena = storage;
    bool ok = run_deque_main(m, main) && m->stream.pos == m->stream.bytes.len;
    free(owned);
    return ok;
}
/* END Lean: run_deque_program */

/* BEGIN Lean: rs_reserve_transaction */
bool rs_reserve_transaction(uint32_t *block_remaining_cu, const RsComputeInput *inputs,
        size_t count, uint32_t *transaction_ticks)
{
    if (!block_remaining_cu || !transaction_ticks || (!inputs && count) ||
            *block_remaining_cu > RS_BLOCK_COMPUTE_LIMIT) return false;
    uint32_t total = 0;
    bool participating = false;
    for (size_t i = 0; i < count; ++i) {
        size_t physical = inputs[i].physical_witness_bytes;
        if (physical > RS_MAX_WITNESS) return false;
        uint32_t contribution = UINT32_MAX;
        if (inputs[i].program) {
            participating = true;
            RsSpan program = *inputs[i].program;
            if (!program.data || program.len > RS_MAX_WITNESS || program.len > 16 * physical) return false;
            Reader r = {program, 0};
            RsDirectoryHeader header;
            if (!rs_directory_header(&r, &header)) return false;
            contribution = header.contribution;
        }
        /* Stop adding at the first excess. With no RegScript inputs the reservation is zero. */
        if (total <= RS_BLOCK_COMPUTE_LIMIT) total += contribution == UINT32_MAX ? 164u + (uint32_t)physical : contribution;
    }
    if (!participating) total = 0;
    if (total > *block_remaining_cu) return false;
    *block_remaining_cu -= total;
    *transaction_ticks = RS_TICKS_PER_CU * total;
    return true;
}
/* END Lean: rs_reserve_transaction */

/* BEGIN Lean: verify_input */
static bool verify_input(RsWorkspace *w, const RsVerifier *v, const RsSpan *items, size_t count,
        size_t physical_program_bytes, const uint32_t *remaining_ticks, RsResult *result)
{
    if (result) *result = (RsResult){0};
    if (w) w->error = RS_WORKSPACE_OK;
    if (!w || !v || !v->authenticate || !items || (count != 3 && count != 4)) return false;
    size_t physical = 1;
    /* The item count fits in one CompactSize byte. */
    for (size_t i = 0; i < count; ++i) {
        size_t n = items[i].len;
        if (n > RS_MAX_WITNESS || (n && !items[i].data)) return false;
        if (i == 1 && remaining_ticks) n = physical_program_bytes;
        if (n > RS_MAX_WITNESS) return false;
        physical += n + (n < 253 ? 1u : n <= UINT16_MAX ? 3u : 5u);
        if (physical > RS_MAX_WITNESS) return false;
    }
    RsSpan program = items[1], control = items[2], annex = {0};
    if (count == 4) {
        annex = items[3];
        if (!annex.len || annex.data[0] != 0x50) return false;
    }
    if (control.len > 1 + 128 * 32 || control.len % 32 != 1 || control.data[0] != (RS_REGISTER_LEAF_VERSION | 1)) return false;
    if (remaining_ticks && (*remaining_ticks > RS_TICKS_PER_CU * RS_BLOCK_COMPUTE_LIMIT ||
            program.len > 16 * physical)) return false;
    if (!v->authenticate(v->user, program, control, annex)) return false;
    Machine m = {.w = w, .v = v, .stream = {items[0], 0}, .program_start = program.data,
            .program_length = program.len, .curve = {.id = 1, .width = 66}};
    bool valid;
    if (remaining_ticks) {
        m.result.remaining = *remaining_ticks;
    } else {
        uint32_t block = RS_BLOCK_COMPUTE_LIMIT;
        RsComputeInput input = {physical, &program};
        if (!rs_reserve_transaction(&block, &input, 1, &m.result.remaining)) return false;
    }
    valid = debit(&m, units(program.len, 8)) && run_deque_program(&m, program);
    if (!rs_workspace_finish(w) || !valid) return false;
    if (result) *result = m.result;
    return true;
}
/* END Lean: verify_input */

/* BEGIN Lean: rs_verify */
bool rs_verify(RsWorkspace *w, const RsVerifier *v, const RsSpan *items, size_t count, RsResult *result)
{
    return verify_input(w, v, items, count, 0, NULL, result);
}
/* END Lean: rs_verify */

/* BEGIN Lean: rs_verify_pooled */
bool rs_verify_pooled(RsWorkspace *w, const RsVerifier *v, const RsSpan *items, size_t count,
        size_t physical_program_bytes, uint32_t *remaining_ticks, RsResult *result)
{
    RsResult receipt;
    if (result) *result = (RsResult){0};
    if (!remaining_ticks) {
        if (w) w->error = RS_WORKSPACE_OK;
        return false;
    }
    bool ok = verify_input(w, v, items, count, physical_program_bytes, remaining_ticks, &receipt);
    *remaining_ticks = ok ? receipt.remaining : 0;
    if (ok && result) *result = receipt;
    return ok;
}
/* END Lean: rs_verify_pooled */

/* BEGIN Lean: rs_scan_decoded */
int rs_scan_decoded(Machine *m, RsSpan program)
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
