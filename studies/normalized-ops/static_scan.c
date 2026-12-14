/* SPDX-License-Identifier: BSD-3-Clause */
/* Reuse the release's private operand scanners and bank layout in a separate
 * benchmark translation unit. The normal verifier remains the authority for
 * authentication, operand validity and execution. */
#define rs_verify study_reference_verify
#include "../../interpreter/verify.c"
#undef rs_verify

enum { OVER_BUDGET = 4000001 };

typedef struct {
    Deques banks;
    uint32_t routines[MAX_ROUTINES];
} CostDirectory;

static uint32_t capped(uint64_t value)
{
    return value > OVER_BUDGET ? OVER_BUDGET : (uint32_t)value;
}

/* Scalar selectors 10..1f contain an unsigned byte; 20..2f contain zeros. */
static uint32_t selector_bound(uint8_t selector, uint32_t dynamic)
{
    if (selector >= 0x10 && selector < 0x20) return selector - 0x10;
    if (selector >= 0x20 && selector < 0x30) return 0;
    return dynamic;
}

static bool batch_cost(Reader *r, const CostDirectory *directory, uint32_t *extra)
{
    const Deques *d = &directory->banks;
    uint8_t last;
    uint32_t len, cursors;
    RsSpan arities, banks, payload;
    if (!rs_byte(r, &last) || !rs_uleb32(r, &len) || !len ||
        !rs_take(r, d->routine_count, &arities) || !rs_uleb32(r, &cursors) ||
        cursors > UINT8_MAX || cursors > (RS_DEQUE_BYTES - d->bank_bytes) / 4 ||
        !rs_take(r, cursors, &banks) || !rs_take(r, len, &payload)) return false;
    for (size_t i = 0; i < arities.len; ++i) if (arities.data[i] > RS_REGISTERS) return false;
    for (size_t i = 0; i < banks.len; ++i) if (banks.data[i] >= d->count) return false;
    Reader records = {payload, 0};
    uint32_t visit = 0;
    while (records.pos < records.bytes.len) {
        uint32_t id;
        if (!rs_uleb32(&records, &id) || id >= arities.len) return false;
        unsigned arity = arities.data[id];
        for (unsigned i = 0; i < arity; ++i) {
            if (!batch_argument(NULL, &records, banks, i, true)) return false;
        }
        visit = capped(visit + 1 + arity + directory->routines[id]);
    }
    *extra = capped((uint64_t)(last + 1) * visit);
    return true;
}

static Outcome body_cost(RsSpan code, const CostDirectory *directory, bool definition,
                         unsigned loops, unsigned branches, uint32_t *result)
{
    Reader r = {code, 0};
    uint32_t cost = 0;
    while (r.pos < code.len) {
        uint8_t header = code.data[r.pos++];
        unsigned op = header >> 4, dst = header & 15;
        if (op == 2 || op == 8 || op == 15 || (op == OP_REPEAT && dst) || header == 0xcf)
            return SUCCESS_MARKER;
        uint32_t extra = 0;
        if (op == OP_REPEAT) {
            uint8_t last, length;
            RsSpan body;
            if (loops >= MAX_REPEAT || !rs_byte(&r, &last) || !rs_byte(&r, &length) ||
                !rs_take(&r, length, &body)) return INVALID;
            uint32_t inner;
            Outcome status = body_cost(body, directory, definition, loops + 1, branches, &inner);
            if (status != COMPLETE) return status;
            extra = capped((uint64_t)(last + 1) * inner);
        } else if (op == OP_POLICY) {
            uint8_t kind;
            if (!rs_byte(&r, &kind)) return INVALID;
            if (kind == RS_DEQUE_CALL) {
                uint32_t id;
                if (dst || definition || !rs_uleb32(&r, &id) ||
                    id >= directory->banks.routine_count) return INVALID;
                extra = directory->routines[id];
            } else if (kind == RS_DEQUE_BATCH) {
                if (dst || definition || loops >= MAX_REPEAT ||
                    !batch_cost(&r, directory, &extra)) return INVALID;
            } else if (kind >= 0x40 && kind <= 0xa5) {
                if (dst == RS_REGISTERS || !scan_deque_op(&r, kind)) return INVALID;
            } else if (kind == P_SIGSITE && definition) {
                return INVALID;
            } else if (dst && requires_zero_destination(kind)) {
                return SUCCESS_MARKER;
            } else if (kind == P_IF) {
                uint64_t yes_len, no_len;
                RsSpan yes, no;
                if (branches >= MAX_IF || !rs_take(&r, 1, NULL) ||
                    !rs_compact(&r, &yes_len) || !rs_compact(&r, &no_len) ||
                    yes_len > code.len || no_len > code.len ||
                    !rs_take(&r, (size_t)yes_len, &yes) || !rs_take(&r, (size_t)no_len, &no))
                    return INVALID;
                uint32_t yes_cost, no_cost;
                Outcome status = body_cost(yes, directory, definition, loops, branches + 1, &yes_cost);
                if (status != COMPLETE) return status;
                status = body_cost(no, directory, definition, loops, branches + 1, &no_cost);
                if (status != COMPLETE) return status;
                extra = yes_cost > no_cost ? yes_cost : no_cost;
            } else if (kind == P_TAKE) {
                uint8_t selector;
                if (!rs_byte(&r, &selector)) return INVALID;
                uint32_t capacity = directory->banks.banks[0].capacity;
                extra = selector_bound(selector, capacity ? capacity - 1 : 0);
            } else {
                Outcome status = scan_policy(&r, kind);
                if (status != COMPLETE) return status;
            }
        } else {
            size_t operands = r.pos;
            if (scan_base(&r, op) != COMPLETE) return INVALID;
            if (op == OP_CHAIN) {
                unsigned start = selector_bound(code.data[operands + 1], 0);
                unsigned end = code.data[operands + 2];
                extra = end > start ? end - start : 0;
            } else if (op == OP_PATH) {
                uint8_t mode = code.data[operands + 2];
                extra = (mode & 127u) + (mode >> 7);
            }
        }
        cost = capped(cost + 1 + extra);
    }
    *result = cost;
    return COMPLETE;
}

/* Scan authenticated 0xda bytes; never unroll a loop or allocate a VM arena.
 * Over-budget arithmetic saturates without suppressing a later SUCCESS. */
bool study_normalized(const uint8_t *code, size_t size, uint32_t *out)
{
    if (!out || !code || size > RS_MAX_WITNESS) return false;
    Reader r = {{code, size}, 0};
    CostDirectory directory = {0};
    Machine m = {.deques = &directory.banks, .result.remaining = UINT32_MAX};
    uint32_t n;
    if (!deque_layout(&m, &r, &directory.banks.bank_bytes) ||
        !rs_uleb32(&r, &n) || n > MAX_ROUTINES) return false;
    directory.banks.routine_count = n;
    uint32_t sizes[MAX_ROUTINES];
    for (unsigned i = 0; i < n; ++i) {
        if (!rs_uleb32(&r, &sizes[i]) || !sizes[i]) return false;
    }
    for (unsigned i = 0; i < n; ++i) {
        RsSpan body;
        if (!rs_take(&r, sizes[i], &body) ||
            body_cost(body, &directory, true, 0, 0, &directory.routines[i]) != COMPLETE)
            return false;
    }
    RsSpan main = {code + r.pos, size - r.pos};
    Outcome status = body_cost(main, &directory, false, 0, 0, out);
    if (status == SUCCESS_MARKER) *out = 0;
    return status != INVALID;
}
