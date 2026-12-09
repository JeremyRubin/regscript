/* Private compressed-leaf experiment, included by the staged verifier. */

#ifdef RS_COPY_RECORDS
static bool expand_block(Machine *m, RsSpan encoded, uint8_t *output, size_t size)
{
    Reader input = {encoded, 4};
    size_t written = 0;
    while (input.pos < encoded.len) {
        RsSpan bytes;
        if (!debit(m, 1) || !rs_take(&input, 2, &bytes)) return false;
        unsigned word = bytes.data[0] | ((unsigned)bytes.data[1] << 8);
        size_t count = word & 0x7fff;
        if (!count || count > size - written) return false;
        if (word & 0x8000) {
            if (!rs_take(&input, 3, &bytes)) return false;
            size_t distance = bytes.data[0] | ((size_t)bytes.data[1] << 8) |
                ((size_t)bytes.data[2] << 16);
            if (!distance || distance > written) return false;
            for (size_t end = written + count; written < end; ++written)
                output[written] = output[written - distance];
        } else {
            if (!rs_take(&input, count, &bytes)) return false;
            memcpy(output + written, bytes.data, count);
            written += count;
        }
    }
    return written == size;
}
#else
static bool compressed_length(Reader *r, size_t initial, size_t bound, size_t *out)
{
    size_t length = initial;
    if (initial == 15) {
        uint8_t byte;
        do {
            if (!rs_byte(r, &byte)) return false;
            length += byte;
            if (length > bound) return false;
        } while (byte == 255);
    }
    *out = length;
    return true;
}

static bool expand_block(Machine *m, RsSpan encoded, uint8_t *output, size_t size)
{
    Reader input = {encoded, 4};
    size_t written = 0;
    while (input.pos < encoded.len) {
        uint8_t token;
        size_t literal;
        RsSpan bytes;
        if (!debit(m, 1) || !rs_byte(&input, &token) ||
            !compressed_length(&input, token >> 4, size, &literal) ||
            literal > size - written || !rs_take(&input, literal, &bytes)) return false;
        memcpy(output + written, bytes.data, literal);
        written += literal;
        if (input.pos == encoded.len) return !(token & 15) && written == size;

        uint8_t lo, hi;
        if (!rs_byte(&input, &lo) || !rs_byte(&input, &hi)) return false;
        size_t distance = lo | ((size_t)hi << 8);
        if (!distance) {
            uint8_t high;
            if (!rs_byte(&input, &lo) || !rs_byte(&input, &hi) || !rs_byte(&input, &high))
                return false;
            distance = lo | ((size_t)hi << 8) | ((size_t)high << 16);
            if (distance <= UINT16_MAX) return false;
        }
        size_t match;
        if (!compressed_length(&input, token & 15, size, &match)) return false;
        match += 4;
        if (distance > written || match > size - written) return false;
        for (size_t end = written + match; written < end; ++written)
            output[written] = output[written - distance];
    }
    return false;
}
#endif

static uint8_t *expand_program(Machine *m, RsSpan *program)
{
    if (program->len < 5) return NULL;
    uint32_t size = 0;
    for (unsigned i = 0; i < 4; ++i)
        size |= (uint32_t)program->data[i] << (8 * i);
    if (!size || size > MAX_WITNESS ||
        !debit(m, units(program->len, 8) + units(size, 8))) return NULL;

    uint8_t *decoded = malloc(size);
    if (!decoded) return NULL;
    if (!expand_block(m, *program, decoded, size)) {
        free(decoded);
        return NULL;
    }
    *program = (RsSpan){decoded, size};
    return decoded;
}
