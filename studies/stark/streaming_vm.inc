/* Private streaming experiment. Blocks contain whole top-level instructions. */
enum { STREAM_BLOCK_LIMIT = 512 * 1024, STREAM_WORK_RATE = 5 };

typedef struct {
    uint8_t *data;
    size_t capacity;
} BlockBuffer;

static uint32_t stream_u32(const uint8_t *data)
{
    return (uint32_t)data[0] | (uint32_t)data[1] << 8 |
           (uint32_t)data[2] << 16 | (uint32_t)data[3] << 24;
}

static bool next_block(Machine *m, Reader *input, BlockBuffer *buffer,
                       size_t *remaining, RsSpan *block)
{
    RsSpan header, payload;
    if (!debit(m, 1) || !rs_take(input, 4, &header)) return false;
    const uint32_t word = stream_u32(header.data);
    const bool raw = word >> 31;
    if (!rs_take(input, word & UINT32_C(0x7fffffff), &payload) ||
        (!raw && payload.len < 5)) return false;
    size_t size = raw ? payload.len : stream_u32(payload.data);
    if (!size || size > STREAM_BLOCK_LIMIT || size > *remaining) return false;
    *remaining -= size;
    if (raw) {
        *block = payload;
        return true;
    }
    if (!debit(m, units(payload.len, 8) + units(size, 8))) return false;
    if (size > buffer->capacity) {
        free(buffer->data);
        buffer->data = malloc(size);
        if (!buffer->data) return false;
        buffer->capacity = size;
    }
    if (!expand_block(m, payload, buffer->data, size)) return false;
    *block = (RsSpan){buffer->data, size};
    return true;
}

typedef enum { STREAM_SCAN, STREAM_EXECUTE, STREAM_SCAN_AND_EXECUTE } StreamPass;

static Outcome stream_walk(Machine *m, RsSpan program, BlockBuffer *buffer, StreamPass pass)
{
    if (!program.len) return INVALID;
    Reader input = {program, 0};
    size_t remaining = MAX_WITNESS;
    Outcome status = COMPLETE;
    while (input.pos < program.len) {
        RsSpan block;
        if (!next_block(m, &input, buffer, &remaining, &block)) return INVALID;
        if (status == SUCCESS_MARKER) continue; /* Validate the rest of the framing. */
        if (pass == STREAM_SCAN) {
            status = walk(m, block, true, NULL);
            if (status == INVALID) return INVALID;
        } else {
            if (pass == STREAM_SCAN_AND_EXECUTE && walk(m, block, true, NULL) != COMPLETE)
                return INVALID;
            if (walk(m, block, false, NULL) != COMPLETE) return INVALID;
        }
    }
    return status;
}

static bool verify_stream(Machine *m, RsSpan program, bool two_pass)
{
    BlockBuffer buffer = {0};
    Outcome outcome = two_pass ? stream_walk(m, program, &buffer, STREAM_SCAN) : COMPLETE;
    bool valid = outcome == SUCCESS_MARKER;
    if (outcome == COMPLETE) {
        memset(m->w->length, 0, RS_REGISTERS * sizeof(m->w->length[0]));
        StreamPass pass = two_pass ? STREAM_EXECUTE : STREAM_SCAN_AND_EXECUTE;
        valid = stream_walk(m, program, &buffer, pass) == COMPLETE &&
                !m->main_count && !m->alt_count && m->stream.pos == m->stream.bytes.len;
    }
    free(buffer.data);
    return valid;
}
