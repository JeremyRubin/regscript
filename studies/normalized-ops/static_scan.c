/* SPDX-License-Identifier: BSD-3-Clause */
/* Reuse the release's private operand scanners and bank layout in a separate
 * benchmark translation unit. The normal verifier remains the authority for
 * authentication, operand validity and execution. */
#define rs_verify study_reference_verify
#include "verify.c"
#undef rs_verify

enum { OVER_BUDGET = 4000001 };

#include "digest_bounds.inc"
#include "digest_recipe.inc"

/* wide uses arbitrary input widths at back edges. hash can additionally use
 * locally inferred widths once the loop invariant has been checked. */
typedef struct { uint32_t ops, wide, hash; } Cost;

typedef struct {
    Deques banks;
    Cost routines[MAX_ROUTINES];
    uint16_t hash_inputs[MAX_ROUTINES];
} CostDirectory;

static uint32_t capped(uint64_t value)
{
    return value > OVER_BUDGET ? OVER_BUDGET : (uint32_t)value;
}

/* UINT32_MAX means the digest score exceeds the reporting range. */
static uint32_t hash_sum(uint64_t score)
{
    return score < UINT32_MAX ? (uint32_t)score : UINT32_MAX;
}

static Cost add_cost(Cost a, Cost b)
{
    return (Cost){capped(a.ops + b.ops), hash_sum((uint64_t)a.wide + b.wide),
                  hash_sum((uint64_t)a.hash + b.hash)};
}

static Cost visits(Cost body, unsigned count)
{
    return (Cost){capped((uint64_t)count * body.ops), hash_sum((uint64_t)count * body.wide),
                  hash_sum((uint64_t)count * body.hash)};
}

/* Scalar selectors 10..1f contain an unsigned byte; 20..2f contain zeros. */
static uint32_t selector_bound(uint8_t selector, uint32_t dynamic)
{
    if (selector >= 0x10 && selector < 0x20) return selector - 0x10;
    if (selector >= 0x20 && selector < 0x30) return 0;
    return dynamic;
}

static bool batch_cost(Reader *r, const CostDirectory *directory, Cost *extra)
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
    Cost visit = {0};
    while (records.pos < records.bytes.len) {
        uint32_t id;
        if (!rs_uleb32(&records, &id) || id >= arities.len) return false;
        unsigned arity = arities.data[id];
        Lengths args;
        for (unsigned i = 0; i < arity; ++i) {
            uint8_t src;
            uint32_t value;
            if (!rs_byte(&records, &src) || src > banks.len || !rs_uleb32(&records, &value)) return false;
            if (src) {
                args.reg[i] = bank_width(d, banks.data[src - 1]);
            } else {
                if (value > RS_VALUE_BYTES || !rs_take(&records, value, NULL)) return false;
                args.reg[i] = (uint16_t)value;
            }
        }
        Cost callee = directory->routines[id];
        callee.hash = recipe_bound(directory->hash_inputs[id], &args, arity, callee.hash);
        callee.wide = recipe_bound(directory->hash_inputs[id], &args, arity, callee.wide);
        visit = add_cost(visit, add_cost((Cost){.ops = 1 + arity}, callee));
    }
    *extra = visits(visit, last + 1);
    return true;
}

static Outcome body_cost(RsSpan code, const CostDirectory *directory, bool definition,
                         unsigned loops, unsigned branches, RegisterBounds *bounds,
                         DigestRecipe *recipe, Cost *result)
{
    Reader r = {code, 0};
    Cost cost = {0};
    while (r.pos < code.len) {
        uint8_t header = code.data[r.pos++];
        unsigned op = header >> 4, dst = header & 15;
        if (op == 2 || op == 8 || op == 15 || (op == OP_REPEAT && dst) || header == 0xcf)
            return SUCCESS_MARKER;
        Cost extra = {0};
        if (op == OP_REPEAT) {
            uint8_t last, length;
            RsSpan body;
            if (loops >= MAX_REPEAT || !rs_byte(&r, &last) || !rs_byte(&r, &length) ||
                !rs_take(&r, length, &body)) return INVALID;
            Cost inner;
            Lengths entry;
            if (recipe && last) recipe->inputs = RECIPE_UNKNOWN;
            if (bounds && last) {
                entry = bounds->local;
                bounds->local.read = bounds->local.assigned = 0;
                unknown_lengths(&bounds->wide);
            }
            Outcome status = body_cost(body, directory, definition, loops + 1, branches, bounds, recipe, &inner);
            if (status != COMPLETE) return status;
            if (bounds && last) {
                Lengths *exit = &bounds->local;
                if (!loop_invariant(&entry, exit)) {
                    inner.hash = inner.wide;
                    memcpy(exit->reg, bounds->wide.reg, sizeof(exit->reg));
                }
                exit->read = entry.read | (exit->read & ~entry.assigned);
                exit->assigned |= entry.assigned;
            }
            extra = visits(inner, last + 1);
        } else if (op == OP_POLICY) {
            uint8_t kind;
            if (!rs_byte(&r, &kind) || is_legacy_hash(kind)) return INVALID;
            size_t operands = r.pos;
            if (kind == RS_DEQUE_CALL) {
                uint32_t id;
                if (dst || definition || !rs_uleb32(&r, &id) ||
                    id >= directory->banks.routine_count) return INVALID;
                extra = directory->routines[id];
                if (bounds) {
                    uint16_t inputs = directory->hash_inputs[id];
                    if (inputs && inputs != RECIPE_UNKNOWN) {
                        bounds->local.read |= inputs & ~bounds->local.assigned;
                        extra.hash = recipe_bound(inputs, &bounds->local, RS_REGISTERS, extra.hash);
                        extra.wide = recipe_bound(inputs, &bounds->wide, RS_REGISTERS, extra.wide);
                    }
                    unknown_lengths(&bounds->wide);
                    unknown_lengths(&bounds->local);
                }
            } else if (kind == RS_DEQUE_BATCH) {
                if (dst || definition || loops >= MAX_REPEAT ||
                    !batch_cost(&r, directory, &extra)) return INVALID;
                if (bounds) {
                    unknown_lengths(&bounds->wide);
                    unknown_lengths(&bounds->local);
                }
            } else if (kind >= 0x40 && kind <= 0xa5) {
                if (dst == RS_REGISTERS || !scan_deque_op(&r, kind)) return INVALID;
                if (bounds) {
                    bank_lengths(&bounds->wide, &directory->banks, kind, dst, code.data + operands);
                    bank_lengths(&bounds->local, &directory->banks, kind, dst, code.data + operands);
                }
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
                Cost yes_cost, no_cost;
                RegisterBounds other;
                DigestRecipe other_recipe;
                if (recipe) other_recipe = *recipe;
                if (bounds) other = *bounds;
                Outcome status = body_cost(yes, directory, definition, loops, branches + 1, bounds, recipe, &yes_cost);
                if (status != COMPLETE) return status;
                status = body_cost(no, directory, definition, loops, branches + 1,
                                   bounds ? &other : NULL, recipe ? &other_recipe : NULL, &no_cost);
                if (status != COMPLETE) return status;
                if (recipe) recipe_join(recipe, &other_recipe);
                extra.ops = yes_cost.ops > no_cost.ops ? yes_cost.ops : no_cost.ops;
                extra.wide = yes_cost.wide > no_cost.wide ? yes_cost.wide : no_cost.wide;
                extra.hash = yes_cost.hash > no_cost.hash ? yes_cost.hash : no_cost.hash;
                if (bounds) {
                    join_lengths(&bounds->local, &other.local);
                    join_lengths(&bounds->wide, &other.wide);
                }
            } else if (kind == P_TAKE) {
                uint8_t selector;
                if (!rs_byte(&r, &selector)) return INVALID;
                uint32_t capacity = directory->banks.banks[0].capacity;
                extra.ops = selector_bound(selector, capacity ? capacity - 1 : 0);
                if (bounds) {
                    unsigned width = bank_width(&directory->banks, 0);
                    writes_length(&bounds->local, dst, width);
                    writes_length(&bounds->wide, dst, width);
                }
            } else {
                Outcome status = scan_policy(&r, kind);
                if (status != COMPLETE) return status;
                if (bounds) {
                    RsSpan args = {code.data + operands, r.pos - operands};
                    extra.wide = policy_hash_work(&bounds->wide, &directory->banks, kind, dst, args);
                    extra.hash = policy_hash_work(&bounds->local, &directory->banks, kind, dst, args);
                }
            }
            if (kind != P_IF) recipe_step(recipe, op, dst, kind, code.data + operands, extra.wide);
        } else {
            size_t operands = r.pos;
            if (scan_base(&r, op) != COMPLETE) return INVALID;
            if (op == OP_CHAIN) {
                unsigned start = selector_bound(code.data[operands + 1], 0);
                unsigned end = code.data[operands + 2];
                extra.ops = end > start ? end - start : 0;
            } else if (op == OP_PATH) {
                uint8_t mode = code.data[operands + 2];
                extra.ops = (mode & 127u) + (mode >> 7);
            }
            if (bounds) {
                extra.wide = base_hash_work(&bounds->wide, &directory->banks, op, dst, code.data + operands, extra.ops);
                extra.hash = base_hash_work(&bounds->local, &directory->banks, op, dst, code.data + operands, extra.ops);
            }
            recipe_step(recipe, op, dst, 0, code.data + operands, extra.wide);
        }
        ++extra.ops;
        cost = add_cost(cost, extra);
    }
    *result = cost;
    return COMPLETE;
}

/* Scan authenticated 0xda bytes; never unroll a loop or allocate a VM arena.
 * Over-budget arithmetic saturates without suppressing a later SUCCESS. */
static bool scan_cost(const uint8_t *code, size_t size, uint32_t *out, uint32_t *hash)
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
        RegisterBounds entry = {0};
        DigestRecipe recipe = {0};
        if (hash) {
            unknown_lengths(&entry.wide);
            unknown_lengths(&entry.local);
        }
        if (!rs_take(&r, sizes[i], &body) ||
            body_cost(body, &directory, true, 0, 0, hash ? &entry : NULL,
                      hash ? &recipe : NULL, &directory.routines[i]) != COMPLETE) return false;
        directory.hash_inputs[i] = recipe.inputs;
    }
    RsSpan main = {code + r.pos, size - r.pos};
    RegisterBounds initial = {0}; /* Main begins with empty registers. */
    Cost cost;
    Outcome status = body_cost(main, &directory, false, 0, 0, hash ? &initial : NULL, NULL, &cost);
    if (status == INVALID) return false;
    if (status == SUCCESS_MARKER) cost = (Cost){0};
    *out = cost.ops;
    if (hash) *hash = cost.hash;
    return true;
}

bool study_normalized(const uint8_t *code, size_t size, uint32_t *out)
{
    return scan_cost(code, size, out, NULL);
}

bool study_hash_work(const uint8_t *code, size_t size, uint32_t *ops, uint32_t *hash)
{
    return hash && scan_cost(code, size, ops, hash);
}
