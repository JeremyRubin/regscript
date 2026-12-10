/* Experimental restartable source for the wide RegScript walker. */
#include "lookback.h"

enum { MAX_LOOKBACK_FRAMES = (RS_LZ4_PROGRAM_LIMIT + RS_LZ4_WINDOW - 1) / RS_LZ4_WINDOW };
static const uint32_t LOOKBACK_RAW = UINT32_C(1) << 31;

struct RsCodeSource {
    Machine *machine;
    RsSpan input;
    uint8_t *cache;
    RsLookbackStats stats;
    RsSpan resident;
    uint32_t length, shift, frames, decoded_through, resident_index;
    uint32_t offsets[MAX_LOOKBACK_FRAMES];
    uint8_t spanning[RS_VALUE_BYTES];
    bool preflight;
};

static uint32_t lookback_u32(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static bool lookback_debit(RsCodeSource *code, size_t amount)
{
    if (!debit(code->machine, amount)) return false;
    code->stats.work += (uint32_t)amount;
    return true;
}

static bool lookback_index(RsCodeSource *code, size_t capacity)
{
    if (code->input.len < 5) return false;
    code->length = lookback_u32(code->input.data);
    code->shift = code->input.data[4];
    if (code->length > RS_LZ4_PROGRAM_LIMIT || code->shift < RS_LOOKBACK_MIN_SHIFT ||
        code->shift > RS_LOOKBACK_MAX_SHIFT) return false;
    const uint32_t bytes = 1U << code->shift;
    if (!code->cache || capacity < bytes) return false;
    code->frames = (code->length + bytes - 1) >> code->shift;
    size_t pos = 5;
    for (uint32_t i = 0; i < code->frames; ++i) {
        if (!lookback_debit(code, 1) || code->input.len - pos < 4) return false;
        code->offsets[i] = (uint32_t)pos;
        const uint32_t word = lookback_u32(code->input.data + pos);
        pos += 4;
        const uint32_t payload = word & ~LOOKBACK_RAW;
        const uint32_t left = code->length - (i << code->shift);
        const uint32_t expected = left < bytes ? left : bytes;
        if (!payload || payload > code->input.len - pos ||
            ((word & LOOKBACK_RAW) && payload != expected)) return false;
        pos += payload;
    }
    return pos == code->input.len;
}

static bool lookback_load(RsCodeSource *code, uint32_t index)
{
    if (index == code->resident_index) return true;
    if (index >= code->frames) return false;
    const uint8_t *record = code->input.data + code->offsets[index];
    const uint32_t word = lookback_u32(record);
    const RsSpan payload = {record + 4, word & ~LOOKBACK_RAW};
    if (word & LOOKBACK_RAW) {
        code->resident = payload;
    } else {
        const uint32_t left = code->length - (index << code->shift);
        const uint32_t capacity = 1U << code->shift;
        const uint32_t size = left < capacity ? left : capacity;
        if (!lookback_debit(code, units(payload.len, 8) + units(size, 8))) return false;
        RsLz4Decoder decoder;
        if (!rs_lz4_begin(&decoder, payload, size, code->cache, capacity,
                          code->machine->result.remaining)) return false;
        RsSpan part;
        if (!rs_lz4_pull(&decoder, size, &part) || decoder.phase != RS_LZ4_DONE ||
            !lookback_debit(code, decoder.sequences)) return false;
        code->resident = part;
        ++code->stats.decodes;
        code->stats.decoded_bytes += size;
    }
    code->resident_index = index;
    return true;
}

/* Skipping a literal must still validate the frames it passes. Preflight
 * reads forward and finishes validating even after an upgrade marker. */
static bool lookback_through(RsCodeSource *code, uint32_t end)
{
    while (code->decoded_through < end) {
        if (!lookback_load(code, code->decoded_through)) return false;
        ++code->decoded_through;
    }
    return true;
}

bool rs_code_read(RsCodeSource *code, size_t pos, size_t length, RsSpan *out)
{
    if (pos > code->length || length > code->length - pos) return false;
    if (!length) {
        *out = (RsSpan){0};
        return true;
    }
    const uint32_t index = (uint32_t)pos >> code->shift;
    if ((code->preflight && !lookback_through(code, index + 1)) || !lookback_load(code, index))
        return false;
    const size_t offset = pos - (index << code->shift);
    const size_t first = code->resident.len - offset;
    if (length <= first) {
        *out = (RsSpan){code->resident.data + offset, length};
        return true;
    }
    if (length > sizeof(code->spanning)) return false;
    memcpy(code->spanning, code->resident.data + offset, first);
    if ((code->preflight && !lookback_through(code, index + 2)) ||
        !lookback_load(code, index + 1) || length - first > code->resident.len) return false;
    memcpy(code->spanning + first, code->resident.data, length - first);
    *out = (RsSpan){code->spanning, length};
    return true;
}

static Outcome walk_layout(Machine *m, RsSpan program, Layout *layout)
{
    RsCodeSource *code = m->code_source;
    if (!code) return walk(m, program, true, layout);

    /* Layout runs during execution. Keep the resident slot, but visit the
     * entire frame range in order, including skipped trailing operands. */
    code->decoded_through = 0;
    code->preflight = true;
    Outcome status = walk(m, program, true, layout);
    if (status == COMPLETE && !lookback_through(code, code->frames)) status = INVALID;
    code->decoded_through = code->frames;
    code->preflight = false;
    return status;
}

static bool walk_lookback(Machine *m, RsSpan program, uint8_t *cache, size_t capacity,
                          RsLookbackStats *stats)
{
    RsCodeSource code = {.machine = m, .input = program, .cache = cache,
                         .resident_index = 0xffffffffU, .preflight = true};
    if (!lookback_index(&code, capacity)) return false;
    m->code_source = &code;
    RsSpan decoded = {NULL, code.length};
    Outcome status = walk(m, decoded, true, NULL);
    bool valid = false;
    if (status != INVALID && lookback_through(&code, code.frames)) {
        if (status == SUCCESS_MARKER) {
            valid = true;
        } else {
            code.preflight = false;
            memset(m->w->length, 0, RS_REGISTERS * sizeof(m->w->length[0]));
            valid = walk(m, decoded, false, NULL) == COMPLETE && !m->main_count && !m->alt_count &&
                    m->stream.pos == m->stream.bytes.len;
        }
    }
    if (stats) *stats = code.stats;
    m->code_source = NULL;
    return valid;
}
