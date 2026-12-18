#include "internal.h"
#include "policy.h"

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

#include "routines.inc"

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

#include "deque_program.inc"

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
