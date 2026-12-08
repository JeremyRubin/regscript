/* Exercise the production scan and execution walks at a nonempty VM state. */
#include "../verify.c"

#include <assert.h>
#include <stdio.h>

enum { FIXTURE_CELLS = 4 };
typedef struct { size_t size; RsSpan top_first[FIXTURE_CELLS]; } Stack;
typedef struct {
    RsSpan registers[RS_REGISTERS], unread;
    Stack main, alt;
    uint32_t work, site;
    RsCurve curve;
} State;
typedef struct {
    const char *name;
    RsSpan program;
    uint32_t lock_time, sequence, cost;
    State expected;
} Case;

#include "opcode_cases.h"

static bool same(RsSpan a, RsSpan b)
{
    return a.len == b.len && (!a.len || memcmp(a.data, b.data, a.len) == 0);
}

static bool test_digest(void *user, RsHash kind, const RsSpan *parts, size_t count, uint8_t *out)
{
    (void)user;
    uint8_t seed = (uint8_t)(kind + 1);
    for (size_t i = 0; i < count; ++i)
        for (size_t j = 0; j < parts[i].len; ++j)
            seed = (uint8_t)(17u * seed + parts[i].data[j]);
    for (unsigned i = 0; i < (kind == RS_SHA256 ? 32u : 20u); ++i)
        out[i] = (uint8_t)(seed + i);
    return true;
}

static bool test_sighash(void *user, uint8_t flag, uint32_t site, uint8_t out[32])
{
    (void)user;
    uint8_t seed = flag;
    for (unsigned n = 4; n > 0; --n)
        seed = (uint8_t)(17u * seed + (uint8_t)(site >> (8 * (n - 1))));
    for (unsigned i = 0; i < 32; ++i) out[i] = (uint8_t)(seed + i);
    return true;
}

static bool test_schnorr(void *user, const RsCurve *curve, RsSpan pk, RsSpan sig,
                         RsSpan msg, bool *valid)
{
    (void)user;
    *valid = curve->id == 1 && same(pk, initial.registers[5]) &&
             same(sig, initial.registers[6]) && same(msg, initial.registers[7]);
    return true;
}

static void seed_cell(RsWorkspace *w, unsigned slot, RsSpan v)
{
    assert(slot < w->resident_slots && v.len <= w->cell_width);
    w->length[slot] = (uint16_t)v.len;
    if (v.len) memcpy(w->payload + slot * w->cell_width, v.data, v.len);
}

static void check_cell(const RsWorkspace *w, unsigned slot, RsSpan expected)
{
    assert(slot < w->resident_slots && w->length[slot] <= w->cell_width);
    assert(same((RsSpan){w->payload + slot * w->cell_width, w->length[slot]}, expected));
}

static void check_case(const Case *c, uint32_t budget)
{
    const RsVerifier v = {.version = 2, .lock_time = c->lock_time, .sequence = c->sequence,
                          .digest = test_digest, .sighash = test_sighash, .schnorr = test_schnorr};
    RsWorkspace *w = rs_workspace_create_memory(FIXTURE_CELLS);
    assert(w != NULL);
    Machine m = {.w = w, .v = &v, .result.remaining = budget, .stream = {initial.unread, 0},
                 .site = initial.site, .curve = initial.curve, .free_head = UINT16_MAX,
                 .main_count = (uint16_t)initial.main.size, .alt_count = (uint16_t)initial.alt.size};
    for (unsigned i = 0; i < RS_REGISTERS; ++i) seed_cell(w, i, initial.registers[i]);
    for (unsigned i = 0; i < m.main_count; ++i) {
        w->order[m.main_count - 1 - i] = m.used;
        seed_cell(w, RS_REGISTERS + m.used++, initial.main.top_first[i]);
    }
    for (unsigned i = 0; i < m.alt_count; ++i) {
        w->order[RS_STACK_LIMIT - m.alt_count + i] = m.used;
        seed_cell(w, RS_REGISTERS + m.used++, initial.alt.top_first[i]);
    }

    assert(walk(&m, c->program, true, NULL) == COMPLETE);
    Outcome outcome = walk(&m, c->program, false, NULL);
    assert(rs_workspace_error(w) == RS_WORKSPACE_OK);
    const State *s = &c->expected;
    assert(outcome == (budget >= c->cost ? COMPLETE : INVALID));
    if (outcome == COMPLETE) {
        assert(m.result.remaining == budget - c->cost && m.result.spent == c->cost);
        assert(m.stream.pos <= m.stream.bytes.len);
        assert(same((RsSpan){m.stream.bytes.data + m.stream.pos, m.stream.bytes.len - m.stream.pos}, s->unread));
        assert(m.site == s->site && m.curve.id == s->curve.id && m.curve.width == s->curve.width);
        assert(same(m.curve.descriptor, s->curve.descriptor));
        assert(m.main_count == s->main.size && m.alt_count == s->alt.size);
        for (unsigned i = 0; i < RS_REGISTERS; ++i) check_cell(w, i, s->registers[i]);
        for (size_t i = 0; i < s->main.size; ++i)
            check_cell(w, RS_REGISTERS + w->order[m.main_count - 1 - i], s->main.top_first[i]);
        for (size_t i = 0; i < s->alt.size; ++i)
            check_cell(w, RS_REGISTERS + w->order[RS_STACK_LIMIT - m.alt_count + i], s->alt.top_first[i]);
    }
    rs_workspace_destroy(w);
}

int main(void)
{
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        uint32_t cost = cases[i].cost;
        for (uint32_t b = 0; b < cost; ++b) check_case(&cases[i], b);
        uint32_t budgets[] = {cost, cost + 31, UINT32_MAX};
        for (size_t j = 0; j < sizeof(budgets)/sizeof(budgets[0]); ++j)
            check_case(&cases[i], budgets[j]);
    }
    return 0;
}
