/* SPDX-License-Identifier: BSD-3-Clause */
#include "internal.h"

static bool start_pass(Machine *m, Z16Page visit)
{
    P2Program *p = m->pages;
    p->cursor = p2_open(p->body.data, p->body.len, m->program_length, visit, m->v->user);
    if (!p->cursor) m->w->error = RS_WORKSPACE_ALLOCATION;
    return p->cursor != NULL;
}

/* A success marker still needs the complete authenticated leaf. Ordinary
 * execution gets fresh slots starting at page zero on the same tape. */
static bool authorize(Machine *m, bool execute)
{
    P2Program *p = m->pages;
    bool valid = p2_finish(p->cursor);
    p->cursor = NULL;
    if (!valid || !p->authorize(m->v->user, m->program_length, p->control, p->annex))
        return false;
    return !execute || start_pass(m, NULL);
}

#include "verify.c"

/* Private kernel experiment. The caller has tried raw authentication and
 * supplies this input's ticks. Decoder callbacks feed a tentative leaf
 * hash. Join the decoder before authorization and keep all input bytes
 * immutable through both passes. */
bool rs_p2_verify(RsWorkspace *w, const RsVerifier *v, const RsSpan *items,
                  size_t count, uint32_t *ticks, RsResult *result,
                  Z16Page visit, Authorize accept)
{
    if (result) *result = (RsResult){0};
    if (w) w->error = RS_WORKSPACE_OK;
    if (!ticks) return false;
    uint32_t balance = *ticks;
    *ticks = 0;
    if (!w || !v || !items || !visit || !accept || (count != 3 && count != 4) ||
        balance > RS_TICKS_PER_CU * RS_BLOCK_COMPUTE_LIMIT) return false;

    size_t physical = 1;
    for (size_t i = 0; i < count; ++i) {
        size_t n = items[i].len;
        if (n > RS_MAX_WITNESS || (n && !items[i].data)) return false;
        physical += n + (n < 253 ? 1u : n <= UINT16_MAX ? 3u : 5u);
        if (physical > RS_MAX_WITNESS) return false;
    }
    RsSpan item = items[1], control = items[2], annex = {0};
    if (count == 4) {
        annex = items[3];
        if (!annex.len || annex.data[0] != 0x50) return false;
    }
    if (control.len > 1 + 128 * 32 || control.len % 32 != 1 ||
        control.data[0] != (RS_REGISTER_LEAF_VERSION | 1)) return false;
    if (!item.len || item.data[0] != 4) return false;
    RsSpan body = {item.data + 1, item.len - 1};
    size_t size;
    if (!z16_size(body.data, body.len, &size) || size <= 131072 || size > 16 * physical)
        return false;

    P2Program pages = {.body = body, .control = control, .annex = annex, .authorize = accept};
    Machine m = {.w = w, .v = v, .stream.bytes = items[0], .pages = &pages,
                 .program_length = size, .curve = {.id = 1, .width = 66},
                 .result.remaining = balance};
    bool valid = debit(&m, units(size, 8)) && start_pass(&m, visit) &&
                 run_deque_program(&m, (Code){0, size});
    if (pages.cursor && !p2_finish(pages.cursor)) valid = false;
    if (!rs_workspace_finish(w) || !valid) return false;
    *ticks = m.result.remaining;
    if (result) *result = m.result;
    return true;
}
