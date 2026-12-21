/* SPDX-License-Identifier: BSD-3-Clause */
#include "internal.h"
#include "policy.h"
#include <stdlib.h>

enum { MAX_REPEAT = 4, MAX_IF = 32 };
enum { SIGSITE_SAVE = 0xfe, SIGSITE_HERE = 0xff };

typedef struct {
    uint32_t parent_end, resume;
    uint8_t outer_ordinal, repeat_len;
    uint16_t visits_left; /* Zero visits_left denotes IF. */
} Frame;

typedef enum { INVALID, COMPLETE, SUCCESS_MARKER, WALK_MORE } Outcome;

typedef struct {
    uint32_t offset;
    const uint8_t *ordinals;
    /* The physical byte limit times 256^4 bounds the expanded count. */
    uint64_t next, result, repeat_start[MAX_REPEAT];
    uint8_t last_ordinal[MAX_REPEAT];
} Layout;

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
    static const uint8_t fixed[16] = {[OP_READ] = 1, [OP_SLICE] = 4, [OP_JOIN_BITS] = 4,
            [OP_PATH] = 5, [OP_DIGITS] = 4, [OP_SUM_ABS] = 3, [OP_SIGHASH] = 1};
    uint8_t selector, length;
    bool ok;
    switch (op) {
    case OP_HASH:
        ok = skip_vector(r, 1);
        break;
    case OP_JOIN:
        ok = skip_vector(r, 0);
        break;
    case OP_CHAIN:
        ok = skip_vector(r, 4);
        break;
    case OP_VERIFY_EQUAL:
        ok = rs_byte(r, &selector) && (selector != 255 || (rs_byte(r, &length) && rs_take(r,
                length, NULL)));
        break;
    default:
        ok = fixed[op] && rs_take(r, fixed[op], NULL);
        break;
    }
    return ok ? COMPLETE : INVALID;
}
/* END Lean: scan_base */

/* BEGIN Lean: requires_zero_destination */
static bool requires_zero_destination(unsigned kind)
{
    switch (kind) {
    case P_IF:
    case P_VERIFY:
    case P_SIGSITE:
    case P_TOALT:
    case P_LOADCURVE:
    case P_ABS_HEIGHT:
    case P_REL_BLOCKS:
    case P_ABS_TIME:
    case P_REL_TIME512:
    case P_RES1:
    case P_RES2:
        return true;
    default:
        return false;
    }
}
/* END Lean: requires_zero_destination */

/* BEGIN Lean: is_deque_policy_marker */
static bool is_deque_policy_marker(unsigned kind)
{
    return kind == P_RIPEMD160 || kind == P_SHA1 || kind == P_HASH160 || (kind >= P_DEPTH &&
            kind <= P_FROMALT);
}
/* END Lean: is_deque_policy_marker */

/* BEGIN Lean: scan_policy */
static Outcome scan_policy(Reader *r, unsigned kind)
{
    uint64_t n;
    uint8_t width, selector;
    unsigned arity;
    switch (kind) {
    case P_LOADCURVE:
        if (!rs_byte(r, &width)) return INVALID;
        if (width) return rs_take(r, 6u * width, NULL) ? COMPLETE : INVALID;
        if (!rs_compact(r, &n)) return INVALID;
        return n <= 1 ? COMPLETE : SUCCESS_MARKER;
    case P_CONST:
        return rs_compact(r, &n) && skip_literal(r, n) ? COMPLETE : INVALID;
    case P_SIGSITE:
        return rs_byte(r, &selector) && (selector != SIGSITE_SAVE || rs_take(r, 1, NULL)) ? COMPLETE : INVALID;
    case P_ARG:
    case P_DEPTH:
    case P_FROMALT:
    case P_LOAD32:
    case P_LOADCOMPACT:
        arity = 0;
        break;
    case P_TRUTH:
    case P_NOT:
    case P_SIZE:
    case P_RIPEMD160:
    case P_SHA1:
    case P_HASH256:
    case P_HASH160:
    case P_VERIFY:
    case P_MOVE:
    case P_PEEK:
    case P_TAKE:
    case P_TOALT:
    case P_ABS_HEIGHT:
    case P_REL_BLOCKS:
    case P_ABS_TIME:
    case P_REL_TIME512:
    case P_RES1:
    case P_RES2:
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
    case P_BIP340SCHNORR:
    case P_MUL:
        arity = 3;
        break;
    default:
        return SUCCESS_MARKER;
    }
    return rs_take(r, arity, NULL) ? COMPLETE : INVALID;
}
/* END Lean: scan_policy */

/* pos and bytes.len are absolute offsets: the next byte and the exclusive
 * end of the active body. Each saved frame restores the enclosing range.
 * rs_verify bounds the full program size before either walk. */
static Outcome walk(Machine *m, RsSpan program, bool scan, Layout *layout);

/* BEGIN Lean: signature_site */
static bool signature_site(Machine *m, Reader *r, RsSpan program, uint32_t offset, const uint8_t ordinals[MAX_REPEAT])
{
    uint8_t selector;
    if (!rs_byte(r, &selector)) return false;
    uint32_t site = 0;
    if (selector == SIGSITE_HERE || selector == SIGSITE_SAVE) {
        uint8_t dst = 0;
        bool save = selector == SIGSITE_SAVE;
        if (save && (!rs_byte(r, &dst) || dst >= RS_REGISTERS)) return false;
        if (!debit(m, units(program.len, 8))) return false;
        Layout layout = {.offset = offset, .ordinals = ordinals};
        if (walk(m, program, true, &layout) != COMPLETE || layout.result >= UINT32_MAX) return false;
        site = (uint32_t)layout.result;
        if (save) {
            uint8_t out[] = {(uint8_t)(site >> 24), (uint8_t)(site >> 16), (uint8_t)(site >> 8),
                    (uint8_t)site};
            if (!rs_write_value(m, dst, (RsSpan){out, sizeof(out)})) return false;
        }
    } else {
        RsSpan value;
        if (!rs_source(m, selector, &value) || value.len > 4) return false;
        for (size_t i = 0; i < value.len; ++i) site = (site << 8) | value.data[i];
    }
    rs_select_site(m, site);
    return true;
}
/* END Lean: signature_site */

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
        if (!condition.len) enter_true = false;
        else if (condition.len != 1 || condition.data[0] != 1) return false;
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

static bool call_deque_routine(Machine *m, const DequeRoutine *def, unsigned depth, unsigned loops);
static bool deque_batch(Machine *m, WalkState *s, bool scan);

/* BEGIN Lean: scan_deque_op */
static bool scan_deque_op(Reader *r, unsigned kind)
{
    if (kind >= 0xa0 && !rs_take(r, 1, NULL)) return false;
    /* explicit bank ID */
    if ((kind >> 4) != 4 && kind != 0xa0 && kind != 0xa6) return true;
    uint8_t age;
    uint32_t distance;
    return rs_byte(r, &age) && (age != 0xff || rs_uleb32(r, &distance));
}
/* END Lean: scan_deque_op */

/* The active range has a header. COMPLETE resumes the walk at the updated
 * cursor; INVALID and SUCCESS_MARKER terminate the whole pass. */
/* BEGIN Lean: walk_header */
static inline Outcome walk_header(Machine *m, RsSpan program, bool scan, Layout *layout, WalkState *s)
{
    Reader *r = &s->reader;
    uint8_t header = r->bytes.data[r->pos++];
    unsigned op = header >> 4, dst = header & 15;
    if (op == 2 || op == 8 || op == 15 || (op == OP_REPEAT && dst) || header == 0xcf) return SUCCESS_MARKER;
    uint32_t position = (uint32_t)(r->pos - 1);
    if (layout) {
        if (position == layout->offset) layout->result = layout->next;
        if (op != OP_REPEAT) ++layout->next;
    }
    if (!scan) {
        if (!debit(m, 1)) return INVALID;
        ++m->result.dispatches;
    }
    if (op == OP_REPEAT) {
        uint8_t last_ordinal, length;
        if (s->loops >= MAX_REPEAT || !rs_byte(r, &last_ordinal) || !rs_byte(r, &length) ||
                length > r->bytes.len - r->pos) return INVALID;
        if (!scan && !charge_repeat(m, length)) return INVALID;
        enter_repeat(m, r, &s->frames[s->depth], &s->ordinals[s->loops], last_ordinal, length, scan);
        if (layout) {
            layout->repeat_start[s->loops] = layout->next;
            layout->last_ordinal[s->loops] = last_ordinal;
        }
        ++s->depth;
        ++s->loops;
    } else if (op == OP_POLICY) {
        uint8_t kind;
        if (!rs_byte(r, &kind)) return INVALID;
        if (m->deques) {
            if (is_deque_policy_marker(kind)) return SUCCESS_MARKER;
            if (kind == RS_DEQUE_BATCH) return !dst && !s->definition && s->loops < MAX_REPEAT &&
                    deque_batch(m, s, scan) ? COMPLETE : INVALID;
            if (kind == RS_DEQUE_CALL) {
                uint32_t id;
                if (dst || s->definition || !rs_uleb32(r, &id) || id >= m->deques->routine_count) return INVALID;
                return scan || call_deque_routine(m, &m->deques->routines[id], s->depth,
                        s->loops) ? COMPLETE : INVALID;
            }
            if (kind >= 0x40 && kind <= 0xa6) {
                if (dst == RS_REGISTERS) return INVALID;
                return (scan ? scan_deque_op(r, kind) : rs_deque_op(m, r, kind, dst)) ? COMPLETE : INVALID;
            }
            if (s->definition && kind == P_SIGSITE) return INVALID;
        }
        if (dst && requires_zero_destination(kind)) return SUCCESS_MARKER;
        if (kind == P_IF) {
            uint8_t selector;
            uint64_t yes_size, no_size;
            if (s->depth - s->loops >= MAX_IF || !rs_byte(r, &selector) || !rs_compact(r,
                    &yes_size) || !rs_compact(r, &no_size)) return INVALID;
            if (!enter_branch(m, r, &s->frames[s->depth], selector, yes_size, no_size,
                    scan)) return INVALID;
            ++s->depth;
        } else if (scan) {
            Outcome status = scan_policy(r, kind);
            if (status != COMPLETE) return status;
        } else if (kind == P_SIGSITE) {
            if (!signature_site(m, r, program, position, s->ordinals)) return INVALID;
        } else if (!rs_policy_op(m, r, kind, dst)) return INVALID;
    } else if (scan) {
        if (scan_base(r, op) != COMPLETE) return INVALID;
    } else if (!rs_base_op(m, r, op, dst)) return INVALID;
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
static inline Outcome walk_step(Machine *m, RsSpan program, bool scan, Layout *layout, WalkState *s)
{
    Reader *r = &s->reader;
    if (r->pos != r->bytes.len) {
#ifdef RS_STEP_DEBUG
        if (!layout && rs_debug_before(m, scan, r->bytes.data + r->pos)) return INVALID;
#endif
        Outcome outcome = walk_header(m, program, scan, layout, s);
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
        if (layout) {
            uint64_t start = layout->repeat_start[s->loops];
            uint64_t body = layout->next - start;
            /* The single scan measures the first copy. Add the preceding copies for each
             * loop containing the target. */
            if (layout->offset >= f->resume - f->repeat_len && layout->offset < f->resume) layout->result += body * layout->ordinals[s->loops];
            layout->next = start + body * (layout->last_ordinal[s->loops] + 1);
        } else if (!scan) {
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
static Outcome walk(Machine *m, RsSpan program, bool scan, Layout *layout)
{
    WalkState s;
    start_walk(&s, program);
    Outcome outcome;
    do {
        outcome = walk_step(m, program, scan, layout, &s);
    } while (outcome == WALK_MORE);
    return outcome;
}
/* END Lean: walk */

enum { MAX_ROUTINES = 255 };

typedef struct {
    RsSpan body;
    unsigned arity, returns, first_predictor, repeat_depth;
} Routine;

typedef struct {
    uint8_t *bytes;
    uint32_t capacity, count, used;
} ResultTape;

/* Like the ordinary structural walk, this scans both IF arms and each
 * REPEAT body once. Routine bodies must be fully interpretable and cannot
 * select a signature site from their local instruction layout. */
/* BEGIN Lean: scan_routine */
static bool scan_routine(Machine *m, Routine *def)
{
    WalkState s;
    start_walk(&s, def->body);
    def->repeat_depth = 0;
    while (s.depth || s.reader.pos != s.reader.bytes.len) {
        size_t pos = s.reader.pos;
        if (s.reader.bytes.len - pos >= 2 && def->body.data[pos] == 0xb0 &&
                def->body.data[pos + 1] == P_SIGSITE) return false;
        if (walk_step(m, def->body, true, NULL, &s) != WALK_MORE) return false;
        if (s.loops > def->repeat_depth) def->repeat_depth = s.loops;
    }
    return true;
}
/* END Lean: scan_routine */

/* The size bound leaves room for one uint32 end offset per value.
 * Offsets grow from the start; immutable result bytes grow from the end. */
/* BEGIN Lean: append_result */
static bool append_result(Machine *m, ResultTape *tape, RsSpan value)
{
    size_t occupied = tape->used + sizeof(uint32_t) * tape->count;
    if (sizeof(uint32_t) + value.len > tape->capacity - occupied || !debit(m,
            units(value.len, 8))) return false;
    tape->used += (uint32_t)value.len;
    if (value.len) memcpy(tape->bytes + tape->capacity - tape->used, value.data, value.len);
    memcpy(tape->bytes + sizeof(uint32_t) * tape->count, &tape->used, sizeof(tape->used));
    ++tape->count;
    return true;
}
/* END Lean: append_result */

/* BEGIN Lean: earlier_result */
static RsSpan earlier_result(const ResultTape *tape, uint32_t distance)
{
    uint32_t index = tape->count - distance;
    const uint8_t *offset = tape->bytes + sizeof(uint32_t) * index;
    uint32_t start = 0, end;
    if (index) memcpy(&start, offset - sizeof(start), sizeof(start));
    memcpy(&end, offset, sizeof(end));
    return (RsSpan){tape->bytes + tape->capacity - end, end - start};
}
/* END Lean: earlier_result */

/* BEGIN Lean: invoke_routine */
static bool invoke_routine(Machine *m, const Routine *def, unsigned iteration, uint32_t *predictors,
        ResultTape *tape, Reader *r)
{
    unsigned enclosing = iteration < 256;
    if (enclosing + def->repeat_depth > MAX_REPEAT) return false;
    for (unsigned i = 0; i < def->arity; ++i) {
        uint32_t selector;
        RsSpan value;
        if (!rs_uleb32(r, &selector)) return false;
        if (selector == 0) {
            uint32_t size;
            if (!rs_uleb32(r, &size) || size > RS_VALUE_BYTES || !rs_take(r, size, &value)) return false;
        } else {
            int64_t delta = (int64_t)(selector / 2);
            int64_t distance = predictors[i] + (selector & 1 ? delta : -delta);
            if (distance < 1 || distance > tape->count) return false;
            predictors[i] = (uint32_t)distance;
            value = earlier_result(tape, (uint32_t)distance);
        }
        if (!debit(m, units(value.len, 8)) || !rs_write_value(m, i, value)) return false;
    }
    WalkState s;
    start_walk(&s, def->body);
    /* Reserve the enclosing schedule loop's depth and ordinal. The walk stops before trying
     * to unwind it. Only local frames are accessed. */
    s.depth = s.loops = enclosing;
    m->in_loop = enclosing != 0;
    m->ordinal = (uint8_t)iteration;
    if (enclosing) s.ordinals[0] = (uint8_t)iteration;
    while (s.depth > enclosing || s.reader.pos != s.reader.bytes.len) {
        if (walk_step(m, def->body, false, NULL, &s) != WALK_MORE) return false;
    }
    for (unsigned i = 0; i < def->returns; ++i) {
        RsSpan value;
        /* The body has consumed its borrowed reads. Copy each return to the tape before
         * reusing the external backend's operand buffer. */
        if (m->w->external) m->w->external->release_reads(m->w);
        if (!rs_source(m, (uint8_t)(def->arity + i), &value) || !append_result(m, tape,
                value)) return false;
    }
    return true;
}
/* END Lean: invoke_routine */

/* BEGIN Lean: run_schedule */
static bool run_schedule(Machine *m, Reader r, const Routine *defs, uint32_t count, unsigned slots,
        ResultTape *tape)
{
    uint32_t predictors[MAX_ROUTINES * RS_REGISTERS];
    uint32_t repeat = 0, ordinal = 0, prefix_count = 0, prefix_used = 0;
    size_t loop_start = 0;
    size_t predictor_bytes = slots * sizeof(*predictors);
    if (!debit(m, units(predictor_bytes, 8))) return false;
    memset(predictors, 0, predictor_bytes);
    while (r.pos < r.bytes.len) {
#ifdef RS_STEP_DEBUG
        rs_debug_schedule(m, r.bytes.data + r.pos);
#endif
        uint32_t token;
        if (!debit(m, 1) || !rs_uleb32(&r, &token)) return false;
        if (!token) {
            if (repeat || !rs_uleb32(&r, &repeat) || !repeat || repeat > 256 || r.pos == r.bytes.len) return false;
            loop_start = r.pos;
            prefix_count = tape->count;
            prefix_used = tape->used;
        } else if (token == 1) {
            if (!repeat || !debit(m, repeat)) return false;
            uint32_t selected = 0;
            for (uint32_t i = 0; i < repeat; ++i) {
                uint32_t distance;
                if (!rs_uleb32(&r, &distance) || !distance || distance > tape->count) return false;
                if (i == ordinal) selected = distance;
            }
            if (!append_result(m, tape, earlier_result(tape, selected))) return false;
        } else {
            if (token - 2 >= count) return false;
            const Routine *def = &defs[token - 2];
            if (!invoke_routine(m, def, repeat ? ordinal : 256, predictors + def->first_predictor,
                    tape, &r)) return false;
        }
        if (repeat && r.pos == r.bytes.len && ++ordinal < repeat) {
            r.pos = loop_start;
            tape->used = prefix_used;
            tape->count = prefix_count;
        }
        if (repeat && r.pos == loop_start) {
            if (!debit(m, units(predictor_bytes, 8))) return false;
            memset(predictors, 0, predictor_bytes);
        }
    }
    return true;
}
/* END Lean: run_schedule */

/* BEGIN Lean: run_routines */
static bool run_routines(Machine *m, RsSpan program, size_t physical)
{
    Reader r = {program, 0};
    uint32_t count;
    if (!rs_uleb32(&r, &count) || !count || count > MAX_ROUTINES) return false;
    Routine defs[MAX_ROUTINES];
    unsigned slots = 0;
    for (uint32_t i = 0; i < count; ++i) {
        uint8_t arity, returns;
        uint32_t size;
        Routine *def = &defs[i];
        if (!debit(m, 1) || !rs_byte(&r, &arity) || !rs_byte(&r, &returns) || arity + returns > RS_REGISTERS ||
                !rs_uleb32(&r, &size) || !size || !rs_take(&r, size, &def->body) ||
                !scan_routine(m, def)) return false;
        def->arity = arity;
        def->returns = returns;
        def->first_predictor = slots;
        slots += arity;
    }
    uint32_t capacity = (uint32_t)(physical < RS_MAX_WITNESS / 16 ? 16 * physical : RS_MAX_WITNESS);
    ResultTape tape = {.bytes = malloc(capacity), .capacity = capacity};
    if (!tape.bytes) {
        m->w->error = RS_WORKSPACE_ALLOCATION;
        return false;
    }
    bool ok = run_schedule(m, r, defs, count, slots, &tape);
#ifdef RS_STEP_DEBUG
    if (ok) rs_debug_exit(m);
#endif
    free(tape.bytes);
    return ok;
}
/* END Lean: run_routines */

/* UINT32_MAX denotes the physical-witness default; zero is a valid
 * declaration. Both admission and execution use this grammar. */
/* BEGIN Lean: read_deque_header */
static bool read_deque_header(Reader *r, unsigned *banks, uint32_t *contribution)
{
    uint8_t header;
    if (!rs_byte(r, &header)) return false;
    *banks = header & 127u;
    *contribution = UINT32_MAX;
    if (*banks > RS_DEQUE_BANKS) return false;
    if ((header & 128u) && (!rs_uleb32(r, contribution) || *contribution > RS_BLOCK_COMPUTE_LIMIT)) return false;
    return r->pos < r->bytes.len;
}
/* END Lean: read_deque_header */

/* Definitions share the caller's registers, banks and innermost ordinal.
 * Calls occur only in main. Callee frames start above the enclosing frames
 * and unwind only their own range. */
/* BEGIN Lean: call_deque_routine */
static bool call_deque_routine(Machine *m, const DequeRoutine *def, unsigned depth, unsigned loops)
{
    if (def->repeats + loops > MAX_REPEAT || def->conditionals + (depth - loops) > MAX_IF) return false;
    WalkState s;
    start_walk(&s, def->body);
    s.definition = true;
    s.depth = depth;
    s.loops = loops;
    while (s.depth > depth || s.reader.pos < s.reader.bytes.len) {
        if (walk_step(m, def->body, false, NULL, &s) != WALK_MORE) return false;
    }
    return true;
}
/* END Lean: call_deque_routine */

/* Each operand names immutable program bytes or a previously written bank
 * slot. Loading earlier arguments cannot change a later operand's value. */
/* BEGIN Lean: batch_argument */
static bool batch_argument(Machine *m, Reader *r, RsSpan banks, unsigned reg, bool scan)
{
    uint8_t source;
    uint32_t n;
    if (!rs_byte(r, &source) || source > banks.len || !rs_uleb32(r, &n)) return false;
    RsSpan value;
    if (source == 0) {
        if (n > RS_VALUE_BYTES || !rs_take(r, n, &value)) return false;
    } else if (!scan) {
        unsigned slot = source - 1;
        uint8_t *cursor = m->deques->ages + sizeof(uint32_t) * slot;
        uint32_t previous;
        memcpy(&previous, cursor, sizeof(previous));
        int64_t delta = n >> 1;
        if (n & 1) delta = -delta - 1;
        int64_t age = previous + delta;
        if (age < 0 || !rs_deque_peek(m->deques, banks.data[slot], (uint64_t)age, &value)) return false;
        /* A live slot is always within the 520,000-byte arena. */
        previous = (uint32_t)age;
        memcpy(cursor, &previous, sizeof(previous));
    }
    return scan || (debit(m, 1 + units(value.len, 8)) && rs_write_value(m, reg, value));
}
/* END Lean: batch_argument */

/* BEGIN Lean: batch_visit */
static bool batch_visit(Machine *m, const WalkState *s, RsSpan arities, RsSpan banks, RsSpan payload,
        bool scan)
{
    Reader r = {payload, 0};
    while (r.pos < payload.len) {
        uint32_t id;
#ifdef RS_STEP_DEBUG
        if (!scan && rs_debug_before(m, false, payload.data + r.pos)) return false;
#endif
        if (!rs_uleb32(&r, &id) || id >= arities.len) return false;
        if (!scan) {
            if (!debit(m, 1)) return false;
            ++m->result.dispatches;
        }
        for (unsigned i = 0; i < arities.data[id]; ++i) if (!batch_argument(m, &r, banks, i,
                scan)) return false;
        if (!scan && !call_deque_routine(m, &m->deques->routines[id], s->depth + 1, s->loops + 1)) return false;
    }
    return true;
}
/* END Lean: batch_visit */

/* BEGIN Lean: deque_batch */
static bool deque_batch(Machine *m, WalkState *s, bool scan)
{
    Deques *d = m->deques;
    Reader *r = &s->reader;
    uint32_t length, cursors;
    uint8_t last;
    RsSpan arities, banks, payload;
    if (!rs_byte(r, &last) || !rs_uleb32(r, &length) || !length || !rs_take(r,
            d->routine_count, &arities) || !rs_uleb32(r, &cursors) || cursors > UINT8_MAX ||
            !rs_take(r, cursors, &banks) || !rs_take(r, length, &payload)) return false;
    if (scan) {
        if (cursors > (RS_DEQUE_BYTES - d->bank_bytes) / sizeof(uint32_t)) return false;
        for (size_t i = 0; i < arities.len; ++i) if (arities.data[i] > RS_REGISTERS) return false;
        for (size_t i = 0; i < banks.len; ++i) if (banks.data[i] >= d->count) return false;
        if (cursors > d->max_cursors) d->max_cursors = cursors;
        return batch_visit(m, s, arities, banks, payload, true);
    }
    if (!debit(m, units(arities.len + banks.len, 8))) return false;
    bool in_loop = m->in_loop;
    uint8_t ordinal = m->ordinal;
    size_t cursor_bytes = sizeof(uint32_t) * cursors;
    m->in_loop = true;
    for (unsigned i = 0; i <= last; ++i) {
        m->ordinal = (uint8_t)i;
        if (!debit(m, units(cursor_bytes, 8))) return false;
        if (cursors) memset(d->ages, 0, cursor_bytes);
        if (!batch_visit(m, s, arities, banks, payload, false)) return false;
    }
    m->in_loop = in_loop;
    m->ordinal = ordinal;
    return true;
}
/* END Lean: deque_batch */

/* BEGIN Lean: scan_deque_routine */
static bool scan_deque_routine(Machine *m, DequeRoutine *def)
{
    WalkState s;
    start_walk(&s, def->body);
    s.definition = true;
    def->conditionals = def->repeats = 0;
    while (s.depth || s.reader.pos < s.reader.bytes.len) {
        if (walk_step(m, def->body, true, NULL, &s) != WALK_MORE) return false;
        if (s.loops > def->repeats) def->repeats = s.loops;
        unsigned conditionals = s.depth - s.loops;
        if (conditionals > def->conditionals) def->conditionals = conditionals;
    }
    return true;
}
/* END Lean: scan_deque_routine */

/* BEGIN Lean: deque_layout */
static bool deque_layout(Machine *m, Reader *r, unsigned *size)
{
    Deques *d = m->deques;
    unsigned count;
    uint32_t contribution;
    if (!read_deque_header(r, &count, &contribution) || !debit(m, count)) return false;
    d->count = count;
    *size = 0;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t code, cap;
        if (!rs_uleb32(r, &code) || !rs_uleb32(r, &cap) || !cap) return false;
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

/* BEGIN Lean: deque_definitions */
static bool deque_definitions(Machine *m, Reader *r, DequeRoutine defs[MAX_ROUTINES])
{
    uint32_t count;
    if (!rs_uleb32(r, &count) || count > MAX_ROUTINES || !debit(m, count)) return false;
    m->deques->routines = defs;
    m->deques->routine_count = count;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t size;
        if (!rs_uleb32(r, &size) || (i == 0 && !size)) return false;
        defs[i].body.len = size;
    }
    for (uint32_t i = 0; i < count; ++i) {
        if (!defs[i].body.len) {
            defs[i] = defs[i - 1];
            continue;
        }
        if (!rs_take(r, defs[i].body.len, &defs[i].body) || !scan_deque_routine(m,
                &defs[i])) return false;
    }
    return true;
}
/* END Lean: deque_definitions */

/* BEGIN Lean: run_deque_program */
static bool run_deque_program(Machine *m, RsSpan program)
{
    Reader reader = {program, 0};
    Deques d = {0};
    DequeRoutine defs[MAX_ROUTINES];
    m->deques = &d;
    RsSpan main;
    if (!deque_layout(m, &reader, &d.bank_bytes) || !deque_definitions(m, &reader, defs) ||
            !rs_take(&reader, program.len - reader.pos, &main)) return false;
    Outcome status = walk(m, main, true, NULL);
    if (status != COMPLETE) return status == SUCCESS_MARKER;
    memset(m->w->length, 0, RS_REGISTERS * sizeof(m->w->length[0]));
    /* Banks replace the stacks for this entire leaf. Reuse the resident stack cells after
     * the named registers whenever the arena fits. */
    size_t cursor_bytes = sizeof(uint32_t) * d.max_cursors;
    size_t size = cursor_bytes + d.bank_bytes;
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
    d.ages = storage;
    d.arena = storage + cursor_bytes;
    bool ok = walk(m, main, false, NULL) == COMPLETE && m->stream.pos == m->stream.bytes.len;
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
            unsigned banks;
            if (!read_deque_header(&r, &banks, &contribution)) return false;
        }
        /* Stop adding after the cap is crossed. A transaction with only default-only inputs
         * still has zero reservation. */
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
    if (control.len > 1 + 128 * 32 || control.len % 32 != 1 || (control.data[0] != (RS_FLAT_LEAF_VERSION | 1) &&
            control.data[0] != (RS_ROUTINE_LEAF_VERSION | 1) && control.data[0] != (RS_REGISTER_LEAF_VERSION | 1))) return false;
    bool declared = control.data[0] == (RS_REGISTER_LEAF_VERSION | 1);
    if (remaining_ticks && (!declared || *remaining_ticks > RS_TICKS_PER_CU * RS_BLOCK_COMPUTE_LIMIT ||
            program.len > 16 * physical)) return false;
    if (!v->authenticate(v->user, program, control, annex)) return false;
    Machine m = {.w = w, .v = v, .stream = {items[0], 0}, .free_head = UINT16_MAX, .site = UINT32_MAX,
            .curve = {.id = 1, .width = 66}};
    bool routines = control.data[0] == (RS_ROUTINE_LEAF_VERSION | 1);
    bool valid;
    if (declared) {
        if (remaining_ticks) {
            m.result.remaining = *remaining_ticks;
        } else {
            uint32_t block = RS_BLOCK_COMPUTE_LIMIT;
            RsComputeInput input = {physical, &program};
            if (!rs_reserve_transaction(&block, &input, 1, &m.result.remaining)) return false;
        }
        valid = debit(&m, units(program.len, 8)) && run_deque_program(&m, program);
    } else {
        m.result.remaining = 656u + 4u * (uint32_t)physical;
        Outcome status = routines ? COMPLETE : walk(&m, program, true, NULL);
        valid = status == SUCCESS_MARKER;
        if (status == COMPLETE) {
            memset(w->length, 0, RS_REGISTERS * sizeof(w->length[0]));
            valid = (routines ? run_routines(&m, program, physical) : walk(&m, program,
                    false, NULL) == COMPLETE) && !m.main_count && !m.alt_count &&
                    m.stream.pos == m.stream.bytes.len;
        }
    }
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
