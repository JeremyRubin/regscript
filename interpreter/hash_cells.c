#include "hash_cells.h"
#include "internal.h"

enum { INLINE_BYTES = 32 };

typedef struct {
    RsCellStore store;
    uint32_t dispatch;
    size_t used;
    bool dirty;
#ifdef RS_EXTENSIONS
    /* A full SHA256STREAM vector can accompany a 63-byte pending tail. */
    uint8_t scratch[1024 + 40 + 63];
#else
    uint8_t scratch[2 * RS_VALUE_BYTES];
#endif
} HashCells;

static bool cell_hash(Machine *m, RsSpan value, uint8_t hash[32])
{
    if (m->v->digest && m->v->digest(m->v->user, &value, 1, hash)) return true;
    m->w->error = RS_WORKSPACE_BACKEND;
    return false;
}

/* A remote object is untrusted. Only expose the locally verified copy,
 * and keep it stable until all operands of this instruction are consumed. */
static bool fetch_cell(Machine *m, const uint8_t key[32], size_t len, RsSpan *out)
{
    RsWorkspace *w = m->w;
    HashCells *cells = w->external_state;
    /* Fetched spans from the previous instruction are now dead. */
    if (cells->dispatch != m->result.dispatches) {
        cells->dispatch = m->result.dispatches;
        cells->used = 0;
    }
    /* Valid binary operations need at most two full operands. HASH and
     * CHAIN accept at most 1024 vector bytes, JOIN at most 520. */
    if (len > sizeof(cells->scratch) - cells->used) return false;
    uint8_t *copy = cells->scratch + cells->used;
    size_t size = cells->store.get(cells->store.user, key, copy, len);
    if (size != len) {
        w->error = size ? RS_WORKSPACE_INTEGRITY : RS_WORKSPACE_BACKEND;
        return false;
    }
    uint8_t hash[32];
    if (!cell_hash(m, (RsSpan){copy, len}, hash)) return false;
    if (memcmp(hash, key, sizeof(hash)) != 0) {
        w->error = RS_WORKSPACE_INTEGRITY;
        return false;
    }
    cells->used += len;
    *out = (RsSpan){copy, len};
    return true;
}

static bool store_cell(Machine *m, uint8_t key[32], RsSpan value)
{
    RsWorkspace *w = m->w;
    HashCells *cells = w->external_state;
    if (!cell_hash(m, value, key)) return false;
    cells->dirty = true;
    if (cells->store.put(cells->store.user, key, value)) return true;
    w->error = RS_WORKSPACE_BACKEND;
    return false;
}

static void release_reads(RsWorkspace *w)
{
    HashCells *cells = w->external_state;
    cells->used = 0;
}

static void finish(RsWorkspace *w)
{
    HashCells *cells = w->external_state;
    cells->dispatch = 0;
    if (cells->dirty) {
        if (!cells->store.clear(cells->store.user) && w->error == RS_WORKSPACE_OK)
            w->error = RS_WORKSPACE_BACKEND;
        cells->dirty = false;
    }
}

RsWorkspace *rs_workspace_create_hash_cells(size_t prealloc, const RsCellStore *store)
{
    static const RsExternalCells external = {fetch_cell, store_cell, release_reads, finish};
    if (!store || !store->put || !store->get || !store->clear) return NULL;
    RsWorkspace *w = rs_workspace_alloc(prealloc, INLINE_BYTES, &external, sizeof(HashCells));
    if (w) {
        HashCells *cells = w->external_state;
        cells->store = *store;
        cells->dispatch = 0;
        cells->used = 0;
        cells->dirty = false;
    }
    return w;
}
