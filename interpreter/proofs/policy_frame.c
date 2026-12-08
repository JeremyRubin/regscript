#include "../verify.c"

#include <assert.h>
#include <stdlib.h>

extern uint8_t regscript_policy_format(uint8_t kind);
extern uint8_t regscript_policy_requires_zero(uint8_t kind);
extern uint8_t regscript_compact_field_width(uint8_t tag);
extern uint8_t regscript_compact_canonical(uint8_t tag, uint64_t value);
extern uint64_t regscript_compact_add_byte(uint8_t b, uint64_t tail);
extern uint8_t nondet_u8(void);
extern uint32_t nondet_u32(void);

#ifdef CHECK_COMPACT
/* Consume the canonical integer using the right fold in VM.littleEndian.
   The production reader instead accumulates left-shifted bytes. */
static bool compact(const uint8_t *bytes, uint32_t end, uint32_t *pos, uint64_t *n)
{
    if (*pos == end) return false;
    uint8_t tag = bytes[(*pos)++];
    unsigned width = regscript_compact_field_width(tag);
    if (width > end - *pos) return false;
    uint64_t value = width ? 0 : tag;
    for (unsigned i = width; i > 0; --i)
        value = regscript_compact_add_byte(bytes[*pos + i - 1], value);
    if (!regscript_compact_canonical(tag, value)) return false;
    *pos += width;
    *n = value;
    return true;
}

int main(void)
{
    uint32_t end = nondet_u32(), pos = nondet_u32();
    __CPROVER_assume(pos <= end && end <= MAX_WITNESS);
    uint8_t *bytes = malloc(end);
    assert(!end || bytes);
    if (end) __CPROVER_havoc_object(bytes);
    Reader r = {{bytes, end}, pos};
    uint64_t value, expected;
    bool ok = rs_compact(&r, &value);
    bool parsed = compact(bytes, end, &pos, &expected);
    assert(ok == parsed);
    if (ok) assert(value == expected && r.pos == pos);
    free(bytes);
}
#else
extern uint64_t nondet_u64(void);
extern bool nondet_bool(void);
static const uint8_t *input_data;
static uint32_t prefix_start, prefix_end;
static uint64_t prefix_value;
static bool prefix_ok;

/* Compose the separately checked CompactSize reader. Any successful cursor
   in range and any decoded uint64_t are legal here, covering all encodings. */
bool frame_compact(Reader *r, uint64_t *n)
{
    assert(r->bytes.data == input_data && r->pos == prefix_start);
    if (prefix_ok) {
        *n = prefix_value;
        r->pos = prefix_end;
    }
    return prefix_ok;
}

int main(void)
{
    uint32_t end = nondet_u32(), start = nondet_u32();
    __CPROVER_assume(start <= end && end <= MAX_WITNESS);
    uint8_t *bytes = malloc(end);
    assert(!end || bytes);
    if (end) __CPROVER_havoc_object(bytes);
    uint8_t kind = nondet_u8(), dst = nondet_u8();
    __CPROVER_assume(dst <= 15);
    assert(requires_zero_destination(kind) == !!regscript_policy_requires_zero(kind));
    uint8_t shape = regscript_policy_format(kind);
    /* IF's control dispatcher handles its two nested ranges before scan_policy. */
    if (shape == 5) { assert(kind == P_IF); free(bytes); return 0; }
    assert(kind != P_IF);
    input_data = bytes;
    prefix_start = start;
    prefix_end = nondet_u32();
    prefix_value = nondet_u64();
    prefix_ok = nondet_bool();
    __CPROVER_assume(prefix_end <= end);
    uint32_t pos = start;
    uint64_t needed = shape;
    Outcome expected = COMPLETE;
    if ((dst && regscript_policy_requires_zero(kind)) || shape == 8) expected = SUCCESS_MARKER;
    else if (shape == 4) {
        if (!prefix_ok) expected = INVALID;
        else { pos = prefix_end; needed = prefix_value; }
    } else if (shape == 6) {
        if (pos == end) expected = INVALID;
        else {
            uint8_t width = bytes[pos++];
            needed = 6u * width;
            if (!width) {
                prefix_start = pos;
                if (!prefix_ok) expected = INVALID;
                else if (prefix_value > 1) expected = SUCCESS_MARKER;
                else pos = prefix_end;
            }
        }
    } else if (shape == 7) needed = pos < end && bytes[pos] == SIGSITE_SAVE ? 2u : 1u;
    if (expected == COMPLETE && needed > end - pos) expected = INVALID;
    Reader r = {{bytes, end}, start};
    Outcome actual = dst && requires_zero_destination(kind) ? SUCCESS_MARKER : scan_policy(&r, kind);
    assert(actual == expected);
    if (actual == COMPLETE) assert(r.pos == pos + needed);
    free(bytes);
}
#endif
