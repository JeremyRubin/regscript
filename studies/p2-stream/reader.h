/* SPDX-License-Identifier: BSD-3-Clause */
/* Included by the private internal.h at the resident reader boundary. */
static inline Reader rs_code_reader(Machine *m, Code code)
{
    return (Reader){.bytes.len = code.len, .pages = m->pages, .base = code.start};
}

/* Directory entries describe ranges. Reading a directory never requests
 * the body of a routine or advances the decoder past the directory. */
static inline bool rs_take_code(Reader *r, size_t n, Code *out)
{
    if (n > r->bytes.len - r->pos) return false;
    *out = (Code){r->base + r->pos, n};
    r->pos += n;
    return true;
}

static inline bool rs_peek(Reader *r, uint8_t *out)
{
    if (r->pos == r->bytes.len) return false;
    if (r->pages) return p2_read(r->pages->cursor, r->base + r->pos, out, 1);
    *out = r->bytes.data[r->pos];
    return true;
}

static inline bool rs_byte(Reader *r, uint8_t *out)
{
    if (!rs_peek(r, out)) return false;
    ++r->pos;
    return true;
}

/* Borrowed code spans last until the next nonempty code span read.
 * Single-byte operands do not use scratch. The curve descriptor is
 * copied out separately because it can live across instructions. */
static inline bool rs_take(Reader *r, size_t n, RsSpan *out)
{
    if (n > r->bytes.len - r->pos) return false;
    if (out && r->pages) {
        uint8_t *dst = r->pages->scratch;
        if (n > RS_VALUE_BYTES || !p2_read(r->pages->cursor, r->base + r->pos, dst, n))
            return false;
        *out = (RsSpan){dst, n};
    } else if (out) {
        *out = (RsSpan){r->bytes.data ? r->bytes.data + r->pos : NULL, n};
    }
    r->pos += n;
    return true;
}

static inline uint32_t rs_program_position(Machine *m, Reader *r, size_t offset)
{
    (void)m;
    return (uint32_t)(r->base + offset);
}

static inline void rs_resume(Machine *m, Reader *r, const ReturnFrame *saved)
{
    *r = rs_code_reader(m, (Code){saved->start, saved->length});
    r->pos = saved->resume;
}
