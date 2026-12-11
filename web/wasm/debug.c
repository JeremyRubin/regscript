/* Debug snapshots for the playground's full-reserve, in-memory workspace. */
#include "internal.h"

enum { ENTRY, SCAN, EXECUTE, EXIT, PAUSED, SCHEDULE };
enum { STACK_PREVIEW = 3 };
typedef struct {
    uint32_t phase, offset, previous_offset, step;
    RsResult counters;
    uint32_t cursor, main_depth, alt_depth, ordinal;
    RsSpan registers[RS_REGISTERS], main_top[STACK_PREVIEW], alt_top[STACK_PREVIEW];
} Snapshot;

_Static_assert(offsetof(Snapshot, registers) == 13 * sizeof(uint32_t), "snapshot header ABI");
_Static_assert(sizeof(RsSpan) == 2 * sizeof(uint32_t), "wasm32 span ABI");

static Snapshot snapshot;
static int32_t stop_at = -1;

static const uint8_t *program_start;

void play_debug_start(int32_t stop, const uint8_t *program)
{
    program_start = program;
    stop_at = stop;
    if (stop >= 0)
        snapshot = (Snapshot){.phase = ENTRY, .offset = UINT32_MAX,
                              .previous_offset = UINT32_MAX, .ordinal = UINT32_MAX};
}

const Snapshot *play_snapshot(void) { return &snapshot; }

static RsSpan cell(const RsWorkspace *w, unsigned index)
{
    return (RsSpan){w->payload + index * w->cell_width, w->length[index]};
}

/* These spans are borrowed until the next replay. The worker copies them
 * only at a pause or completion, while no instruction can modify a cell. */
static void capture(const Machine *m)
{
    const RsWorkspace *w = m->w;
    snapshot.counters = m->result;
    snapshot.cursor = (uint32_t)m->stream.pos;
    snapshot.main_depth = m->main_count;
    snapshot.alt_depth = m->alt_count;
    snapshot.ordinal = m->in_loop ? m->ordinal : UINT32_MAX;
    for (unsigned i = 0; i < RS_REGISTERS; ++i)
        snapshot.registers[i] = cell(w, i);
    for (unsigned i = 0; i < STACK_PREVIEW && i < m->main_count; ++i)
        snapshot.main_top[i] = cell(w, RS_REGISTERS + w->order[m->main_count - 1u - i]);
    for (unsigned i = 0; i < STACK_PREVIEW && i < m->alt_count; ++i)
        snapshot.alt_top[i] = cell(w, RS_REGISTERS + w->order[RS_STACK_LIMIT - m->alt_count + i]);
}

bool rs_debug_before(const Machine *m, bool scan, const uint8_t *instruction)
{
    if (stop_at < 0) return false;
    if (snapshot.phase == EXECUTE) snapshot.previous_offset = snapshot.offset;
    snapshot.offset = (uint32_t)(instruction - program_start);
    snapshot.step = m->result.dispatches;
    if (scan) {
        snapshot.phase = SCAN;
        snapshot.counters.remaining = m->result.remaining;
        return false;
    }
    snapshot.phase = EXECUTE;
    if (snapshot.step != (uint32_t)stop_at) return false;
    capture(m);
    snapshot.phase = PAUSED;
    return true;
}

void rs_debug_schedule(const Machine *m, const uint8_t *token)
{
    if (stop_at < 0) return;
    if (snapshot.phase == EXECUTE) snapshot.previous_offset = snapshot.offset;
    snapshot.phase = SCHEDULE;
    snapshot.offset = (uint32_t)(token - program_start);
    snapshot.step = m->result.dispatches;
    capture(m);
}

void rs_debug_exit(const Machine *m)
{
    if (stop_at < 0) return;
    if (snapshot.phase == EXECUTE) snapshot.previous_offset = snapshot.offset;
    snapshot.phase = EXIT;
    snapshot.offset = UINT32_MAX;
    snapshot.step = m->result.dispatches;
    capture(m);
}
