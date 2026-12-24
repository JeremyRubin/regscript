/* Debug snapshots for the playground's full-reserve, in-memory workspace. */
#include "internal.h"

enum { ENTRY, SCAN, EXECUTE, EXIT, PAUSED, SCHEDULE };
enum { STACK_PREVIEW = 3 };
typedef struct {
    uint32_t count;
    RsSpan newest[STACK_PREVIEW];
} BankPreview;

typedef struct {
    uint32_t bank, age;
} CursorPreview;

typedef struct {
    uint32_t phase, offset, previous_offset, step;
    RsResult counters;
    uint32_t cursor, main_depth, alt_depth, ordinal, bank_count, cursor_count;
    RsSpan registers[RS_REGISTERS], main_top[STACK_PREVIEW], alt_top[STACK_PREVIEW];
    BankPreview banks[RS_DEQUE_BANKS];
    CursorPreview cursors[255];
} Snapshot;

_Static_assert(offsetof(Snapshot, registers) == 15 * sizeof(uint32_t), "snapshot header ABI");
_Static_assert(sizeof(RsSpan) == 2 * sizeof(uint32_t), "wasm32 span ABI");
_Static_assert(sizeof(BankPreview) == 7 * sizeof(uint32_t), "bank preview ABI");
_Static_assert(RS_DEQUE_BANKS == 64 && sizeof(CursorPreview) == 2 * sizeof(uint32_t), "cursor preview ABI");

static Snapshot snapshot;
static int32_t stop_at = -1;
static bool normal_exit;
static uint8_t shadow_preview[RS_REGISTERS][RS_VALUE_BYTES];
static uint8_t bank_preview[RS_DEQUE_BANKS][STACK_PREVIEW][RS_VALUE_BYTES];

static const uint8_t *program_start;

void play_debug_start(int32_t stop, const uint8_t *program)
{
    program_start = program;
    stop_at = stop;
    normal_exit = false;
    if (stop >= 0)
        snapshot = (Snapshot){.phase = ENTRY, .offset = UINT32_MAX,
                              .previous_offset = UINT32_MAX, .ordinal = UINT32_MAX};
}

const Snapshot *play_snapshot(void) { return &snapshot; }
bool play_normal_exit(void) { return normal_exit; }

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
    for (unsigned i = 0; i < RS_REGISTERS; ++i) {
        if (m->deques && (m->deques->dirty & (1u << i))) {
            const RegisterShadow *shadow = m->deques->shadow;
            /* The temporary bank is released when the replay pauses. */
            memcpy(shadow_preview[i], shadow->data[i], shadow->length[i]);
            snapshot.registers[i] = (RsSpan){shadow_preview[i], shadow->length[i]};
        } else snapshot.registers[i] = cell(w, i);
    }
    if (m->deques) {
        snapshot.cursor_count = m->deques->cursor_count;
        for (unsigned id = 0; id < snapshot.cursor_count; ++id) {
            CursorPreview *cursor = &snapshot.cursors[id];
            cursor->bank = m->deques->cursor_banks[id];
            memcpy(&cursor->age, m->deques->ages + id * sizeof(uint32_t), sizeof(uint32_t));
        }
        snapshot.bank_count = m->deques->count;
        for (unsigned bank = 0; bank < snapshot.bank_count; ++bank) {
            BankPreview *preview = &snapshot.banks[bank];
            preview->count = m->deques->banks[bank].count;
            for (unsigned i = 0; i < STACK_PREVIEW && i < preview->count; ++i) {
                RsSpan value;
                if (!rs_deque_peek(m->deques, bank, i, &value)) break;
                /* The verifier releases the arena before control returns to JS. */
                memcpy(bank_preview[bank][i], value.data, value.len);
                preview->newest[i] = (RsSpan){bank_preview[bank][i], value.len};
            }
        }
        return;
    }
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
    normal_exit = true;
    if (stop_at < 0) return;
    if (snapshot.phase == EXECUTE) snapshot.previous_offset = snapshot.offset;
    snapshot.phase = EXIT;
    snapshot.offset = UINT32_MAX;
    snapshot.step = m->result.dispatches;
    capture(m);
}
