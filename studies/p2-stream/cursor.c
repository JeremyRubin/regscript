/* SPDX-License-Identifier: BSD-3-Clause */
#include "cursor.h"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>

enum { PAGE_BYTES = 2048, SLOT_COUNT = 64 };

struct P2Cursor {
    const uint8_t *body;
    size_t body_size, size;
    Z16Page visit;
    void *arg;

    pthread_t worker;
    pthread_mutex_t lock;
    pthread_cond_t changed;
    size_t requested, offered;
    bool stopped, decoded;

    /* Only the consumer updates these fields. */
    size_t available;
    bool failed;

    uint16_t owner[SLOT_COUNT];
    Z16Workspace workspace;
    uint8_t slots[SLOT_COUNT * PAGE_BYTES];
};

/* A failed synchronization primitive breaks the exclusive access
 * guarantee. Never proceed with the slots in an unknown state. */
static void check_thread(int status)
{
    if (status) abort();
}

/* The decoder holds the lock until it offers the requested page.
 * While paused, no slot can be reassigned until the sole consumer
 * asks for a later byte. Even a spurious wake leaves the slots alone. */
static void publish(void *arg, size_t offset, const uint8_t *data, size_t n)
{
    P2Cursor *c = arg;
    size_t slot = (size_t)(data - c->slots) / PAGE_BYTES;
    c->owner[slot] = (uint16_t)(offset / PAGE_BYTES);
    if (c->visit) c->visit(c->arg, offset, data, n);

    /* The first 64 arrivals cannot evict a page, so they can share a
     * single handoff even when the reader only requested byte zero. */
    if (offset + n < sizeof(c->slots) || offset + n < c->requested) return;
    c->offered = offset + n;
    check_thread(pthread_cond_signal(&c->changed));
    while (c->offered >= c->requested)
        check_thread(pthread_cond_wait(&c->changed, &c->lock));
}

static void *decode(void *arg)
{
    P2Cursor *c = arg;
    check_thread(pthread_mutex_lock(&c->lock));
    c->decoded = z16_decode_p2(&c->workspace, c->body, c->body_size, c->slots,
                              c->size, publish, c);
    c->stopped = true;
    check_thread(pthread_cond_signal(&c->changed));
    check_thread(pthread_mutex_unlock(&c->lock));
    return NULL;
}

P2Cursor *p2_open(const uint8_t *body, size_t body_size, size_t size,
                  Z16Page visit, void *arg)
{
    size_t actual;
    if (size <= SLOT_COUNT * PAGE_BYTES ||
        !z16_size(body, body_size, &actual) || size != actual) return NULL;

    P2Cursor *c = calloc(1, sizeof(*c));
    if (!c) return NULL;
    c->body = body;
    c->body_size = body_size;
    c->size = size;
    c->visit = visit;
    c->arg = arg;
    if (pthread_mutex_init(&c->lock, NULL)) goto release;
    if (pthread_cond_init(&c->changed, NULL)) goto unlock;
    if (!pthread_create(&c->worker, NULL, decode, c)) return c;
    check_thread(pthread_cond_destroy(&c->changed));
unlock:
    check_thread(pthread_mutex_destroy(&c->lock));
release:
    free(c);
    return NULL;
}

static bool advance_to(P2Cursor *c, size_t off)
{
    check_thread(pthread_mutex_lock(&c->lock));
    c->requested = off + 1;
    check_thread(pthread_cond_signal(&c->changed));
    while (off >= c->offered && !c->stopped)
        check_thread(pthread_cond_wait(&c->changed, &c->lock));
    c->available = c->offered;
    check_thread(pthread_mutex_unlock(&c->lock));
    return off < c->available;
}

/* z16_size checked the complete choice tape. P2 sizes always have a
 * five-byte CompactSize. The tape selects the slot, while the decoder
 * callback establishes which page actually occupies it. */
static size_t slot_for(const P2Cursor *c, size_t page)
{
    if (page < SLOT_COUNT) return page;
    size_t bit = 6 * (page - SLOT_COUNT);
    const uint8_t *p = c->body + 5 + bit / 8;
    unsigned word = p[0];
    if (bit % 8 > 2) word |= (unsigned)p[1] << 8;
    return (word >> (bit % 8)) & 63;
}

bool p2_read(P2Cursor *c, size_t off, uint8_t *dest, size_t n)
{
    if (!c || c->failed) return false;
    if (off > c->size || n > c->size - off || (n && !dest)) goto fail;
    while (n) {
        if (off >= c->available && !advance_to(c, off)) goto fail;
        size_t page = off / PAGE_BYTES;
        size_t slot = slot_for(c, page);
        if (c->owner[slot] != page) goto fail;
        size_t part = PAGE_BYTES - off % PAGE_BYTES;
        if (part > n) part = n;
        memcpy(dest, c->slots + slot * PAGE_BYTES + off % PAGE_BYTES, part);
        off += part;
        dest += part;
        n -= part;
    }
    return true;
fail:
    c->failed = true;
    return false;
}

bool p2_finish(P2Cursor *c)
{
    if (!c) return false;
    check_thread(pthread_mutex_lock(&c->lock));
    c->requested = c->size + 1;
    check_thread(pthread_cond_signal(&c->changed));
    check_thread(pthread_mutex_unlock(&c->lock));
    check_thread(pthread_join(c->worker, NULL));
    bool ok = c->decoded && !c->failed;
    check_thread(pthread_cond_destroy(&c->changed));
    check_thread(pthread_mutex_destroy(&c->lock));
    free(c);
    return ok;
}
