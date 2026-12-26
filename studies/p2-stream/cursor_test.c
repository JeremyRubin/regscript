/* SPDX-License-Identifier: BSD-3-Clause */
#include "cursor.h"

#include <assert.h>
#include <string.h>

enum { PAGE = 2048, COUNT = 68, TAIL = 13, SIZE = (COUNT - 1) * PAGE + TAIL };

/* Each page is one RLE block containing its own page number. Slots for
 * pages 64..67 are 63, 1, 2, 63. Page 0 stays accessible throughout. */
static uint8_t body[5 + 3 + COUNT * 4] = {
    0xfe, SIZE & 255, (SIZE >> 8) & 255, SIZE >> 16, 0,
    0x7f, 0x20, 0xfc
};

static void check_page(void *arg, size_t offset, const uint8_t *data, size_t n)
{
    size_t *seen = arg;
    assert(offset == *seen);
    assert(n == (offset / PAGE == COUNT - 1 ? TAIL : PAGE));
    for (size_t i = 0; i < n; ++i) assert(data[i] == offset / PAGE);
    *seen += n;
}

int main(void)
{
    for (unsigned i = 0; i < COUNT; ++i) {
        uint8_t *p = body + 8 + i * 4;
        unsigned header = i == COUNT - 1 ? 8 * TAIL + 3 : 8 * PAGE + 2;
        p[0] = (uint8_t)header;
        p[1] = (uint8_t)(header >> 8);
        p[2] = (uint8_t)(header >> 16);
        p[3] = (uint8_t)i;
    }
    assert(!p2_open(body, 7, SIZE, NULL, NULL));
    assert(!p2_open(body, sizeof(body), SIZE + 1, NULL, NULL));

    size_t seen = 0;
    P2Cursor *c = p2_open(body, sizeof(body), SIZE, check_page, &seen);
    assert(c);
    uint8_t out[4];
    assert(p2_read(c, SIZE, NULL, 0));
    assert(p2_read(c, 64 * PAGE - 2, out, 4));
    assert(memcmp(out, (uint8_t[]){63, 63, 64, 64}, 4) == 0);
    assert(p2_read(c, PAGE, out, 1) && out[0] == 1);
    assert(p2_read(c, SIZE - 1, out, 1) && out[0] == 67);
    assert(p2_read(c, 65 * PAGE, out, 1) && out[0] == 65);
    assert(p2_read(c, 66 * PAGE, out, 1) && out[0] == 66);
    assert(p2_read(c, 0, out, 1) && out[0] == 0);
    assert(p2_finish(c) && seen == SIZE);

    c = p2_open(body, sizeof(body), SIZE, NULL, NULL);
    assert(p2_read(c, SIZE - 1, out, 1));
    assert(!p2_read(c, 64 * PAGE, out, 1)); /* Page 67 replaced it. */
    assert(!p2_read(c, 0, out, 1)); /* Failure sticks even on a live page. */
    assert(!p2_finish(c));

    c = p2_open(body, sizeof(body), SIZE, NULL, NULL);
    assert(c && !p2_read(c, SIZE - 1, out, SIZE_MAX));
    assert(!p2_finish(c));

    /* A truncated tail must reject even when execution reads only
     * the first byte, and also when it asks for the missing byte. */
    c = p2_open(body, sizeof(body) - 1, SIZE, NULL, NULL);
    assert(p2_read(c, 0, out, 1));
    assert(!p2_finish(c));
    c = p2_open(body, sizeof(body) - 1, SIZE, NULL, NULL);
    assert(c && !p2_read(c, SIZE - 1, out, 1));
    assert(!p2_finish(c));

    seen = 0;
    c = p2_open(body, sizeof(body), SIZE, check_page, &seen);
    assert(p2_finish(c) && seen == SIZE);
}
