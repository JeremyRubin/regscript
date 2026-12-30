/* SPDX-License-Identifier: BSD-3-Clause */
#include "internal.h"
#include <assert.h>

static bool authenticate(void *user, RsSpan code, RsSpan control, RsSpan annex)
{
    (void)user; (void)code; (void)control; (void)annex;
    return true;
}

static bool execute(RsWorkspace *w, RsSpan code, RsSpan item)
{
    static const uint8_t control[] = {0xdb};
    static const uint8_t annex[9001] = {0x50};
    RsPageReads reads;
    assert(rs_page_reads_init(&reads, item, code.len));
    RsVerifier host = {.authenticate = authenticate, .pages = &reads};
    RsSpan items[] = {{0}, code, {control, sizeof(control)}, {annex, sizeof(annex)}};
    uint32_t ticks = 40000;
    return rs_verify_pooled(w, &host, items, 4, item.len, &ticks, NULL);
}

int main(void)
{
    RsWorkspace *w = rs_workspace_create_memory(0);
    assert(w);
    /* A two-byte routine and a long unused body put MAIN on page 68.
     * The decoded bytes are resident. Only the tape changes between runs.
     * The decoder checks payloads independently of this execution test. */
    static uint8_t code[140010] = {0x10, 0x20, 0x80, 0xdc, 0x88, 1};
    for (size_t i = 6; i < sizeof(code); i += 2) {
        code[i] = 0x52;
        code[i + 1] = 0x11;
    }
    uint8_t item[] = {4, 0xfe, 0xea, 0x22, 2, 0, 0, 0, 0, 0, 0};
    RsSpan program = {code, sizeof(code)}, compact = {item, sizeof(item)};
    uint8_t *main = code + sizeof(code) - 2;
    assert(execute(w, program, compact));
    main[0] = 0x5c;
    main[1] = 0;
    assert(!execute(w, program, compact));
    memset(item + 6, 0xff, 3);
    item[9] = 0x3f;
    assert(execute(w, program, compact));
    RsPageReads invalid;
    item[9] |= 0x40;
    assert(!rs_page_reads_init(&invalid, compact, program.len));
    rs_workspace_destroy(w);
}
