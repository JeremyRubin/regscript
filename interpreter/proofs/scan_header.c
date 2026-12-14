#include "../verify.c"
#include <assert.h>
#include <stdlib.h>

extern uint8_t nondet_u8(void);
extern uint8_t regscript_span_fits(uint64_t length, uint64_t cursor, uint64_t count);
extern uint32_t nondet_u32(void);
extern uint16_t regscript_header_action(uint8_t header, uint8_t kind, uint8_t has_kind);
extern uint16_t regscript_base_operand_width(uint8_t, uint8_t, uint8_t, uint8_t);
extern uint64_t nondet_u64(void);
extern bool nondet_bool(void);

typedef struct {
    uint32_t next, end, resume;
    uint8_t repeat_len, copies;
    bool branch, loop;
} Ranges;

/* The CompactSize proof checks every physical prefix separately. Record
 * the source cursor and supply the same result to the actual reader. A
 * single header consumes at most two canonical integers. On failure its
 * final cursor is unobservable to walk_header's caller. */
static struct { uint32_t pos, next; uint64_t value; bool ok; } prefix[2];
static unsigned predicted_reads, actual_reads;
static const uint8_t *input_data;
static uint32_t input_end;

static bool compact_value(uint32_t end, uint32_t *pos, uint64_t *value)
{
    assert(predicted_reads < 2);
    unsigned i = predicted_reads++;
    prefix[i].pos = *pos;
    prefix[i].ok = nondet_bool();
    if (!prefix[i].ok) return false;
    prefix[i].next = nondet_u32();
    __CPROVER_assume(*pos < prefix[i].next && prefix[i].next <= end);
    *pos = prefix[i].next;
    prefix[i].value = *value = nondet_u64();
    return true;
}

bool scan_compact_checked(Reader *r, uint64_t *value)
{
    assert(actual_reads < predicted_reads);
    unsigned i = actual_reads++;
    assert(r->bytes.data == input_data && r->bytes.len == input_end && r->pos == prefix[i].pos);
    if (!prefix[i].ok) return false;
    r->pos = prefix[i].next;
    *value = prefix[i].value;
    return true;
}

/* Interpret the exported action from CHeader.fromAction_eq on byte spans.
   Entry pos is the first operand. COMPLETE records its exact continuation. */
static Outcome expected(const uint8_t *data, uint32_t pos, uint32_t end, uint8_t header,
                        uint16_t action, unsigned ifs, unsigned loops, Ranges *out)
{
    uint32_t available = end - pos;
    uint64_t needed = 0, yes, no;
    if (action == 0) return INVALID;
    if (action == 1) return SUCCESS_MARKER;
    if (action == 2) {
        needed = regscript_base_operand_width(header >> 4, available ? data[pos] : 0,
            available > 1 ? data[pos + 1] : 0, available > 4 ? data[pos + 4] : 0);
    } else if (action == 3) {
        if (loops == MAX_REPEAT || available < 2) return INVALID;
        uint8_t len = data[pos + 1];
        pos += 2;
        if (!regscript_span_fits(end, pos, len)) return INVALID;
        *out = (Ranges){.next = pos, .end = pos + len, .resume = pos + len,
                        .loop = true, .repeat_len = len, .copies = data[pos - 2]};
        return COMPLETE;
    } else {
        assert(pos < end);
        ++pos;  /* policy kind */
        switch (action - 4) {
        case 4:
            if (!compact_value(end, &pos, &needed)) return INVALID;
            break;
        case 5:
            if (ifs == MAX_IF || pos == end) return INVALID;
            ++pos; /* condition selector */
            if (!compact_value(end, &pos, &yes) || !compact_value(end, &pos, &no))
                return INVALID;
            if (!regscript_span_fits(end, pos, yes) ||
                !regscript_span_fits(end, pos + yes, no)) return INVALID;
            *out = (Ranges){.next = pos, .end = pos + yes, .resume = pos + yes + no, .branch = true};
            return COMPLETE;
        case 6:
            if (pos == end) return INVALID;
            needed = 6u * data[pos++];
            if (!needed) {
                uint64_t id;
                if (!compact_value(end, &pos, &id)) return INVALID;
                if (id > 1) return SUCCESS_MARKER;
            }
            break;
        case 7: needed = pos < end && data[pos] == 0xfe ? 2 : 1; break;
        case 8: return SUCCESS_MARKER;
        default: assert(action <= 7); needed = action - 4; break;
        }
    }
    if (!regscript_span_fits(end, pos, needed)) return INVALID;
    *out = (Ranges){.next = pos + needed, .end = end};
    return COMPLETE;
}

int main(void)
{
    uint32_t end = nondet_u32(), start = nondet_u32();
    __CPROVER_assume(start < end && end <= RS_MAX_WITNESS);
    uint8_t *data = malloc(end);
    assert(data);
    __CPROVER_havoc_object(data);
    unsigned ifs = nondet_u8(), loops = nondet_u8();
    __CPROVER_assume(ifs <= MAX_IF && loops <= MAX_REPEAT);
    unsigned depth = ifs + loops;
    WalkState s;
    s.reader = (Reader){{data, end}, start};
    s.loops = loops;
    s.depth = depth;
    unsigned watched = nondet_u8();
    __CPROVER_assume(watched < MAX_IF + MAX_REPEAT);
    Frame prior;
    __CPROVER_havoc_object(&prior);
    s.frames[watched] = prior;
    uint8_t header = data[start];
    uint16_t action = regscript_header_action(header, start + 1 < end ? data[start + 1] : 0,
                                              start + 1 < end);
    input_data = data;
    input_end = end;
    Machine m;
    __CPROVER_havoc_object(&m);
    m.deques = NULL;
    unsigned field = nondet_u32();
    __CPROVER_assume(field < sizeof(m));
    uint8_t saved = ((const uint8_t *)&m)[field];
    Ranges ranges;
    Outcome spec = expected(data, start + 1, end, header, action, ifs, loops, &ranges);
    /* Compare layout and ordinary preflight on the same action and cursor.
       Any previous slot must survive, except the slot of a new REPEAT. */
    Layout layout;
    __CPROVER_havoc_object(&layout);
    uint8_t ordinals[MAX_REPEAT];
    __CPROVER_havoc_object(&ordinals);
    layout.ordinals = ordinals;
    bool track = nondet_bool();
    uint64_t next = layout.next, selected = layout.result;
    uint32_t target = layout.offset;
    unsigned slot = nondet_u8();
    __CPROVER_assume(slot < MAX_REPEAT);
    uint64_t base = layout.repeat_start[slot];
    uint8_t copies = layout.last_ordinal[slot], ordinal = ordinals[slot];
    Outcome actual = walk_header(&m, (RsSpan){data, end}, true, track ? &layout : NULL, &s);
    assert(actual == spec && actual_reads == predicted_reads);
    assert(((const uint8_t *)&m)[field] == saved);
    if (actual == COMPLETE) {
        if (track) {
            assert(layout.offset == target && layout.ordinals == ordinals && ordinals[slot] == ordinal);
            assert(layout.next == next + !ranges.loop);
            assert(layout.result == (start == target ? next : selected));
            bool pushed = ranges.loop && slot == loops;
            assert(layout.repeat_start[slot] == (pushed ? next : base));
            assert(layout.last_ordinal[slot] == (pushed ? ranges.copies : copies));
        }
        assert(start < s.reader.pos && s.reader.pos <= s.reader.bytes.len && s.reader.bytes.len <= end);
        if (watched < depth) {
            Frame *kept = &s.frames[watched];
            assert(kept->parent_end == prior.parent_end && kept->resume == prior.resume);
            assert(kept->outer_ordinal == prior.outer_ordinal && kept->repeat_len == prior.repeat_len &&
                   kept->visits_left == prior.visits_left);
        }
        assert(s.reader.bytes.data == data && s.reader.pos == ranges.next && s.reader.bytes.len == ranges.end);
        assert(s.depth == depth + (ranges.branch || ranges.loop));
        assert(s.loops == loops + ranges.loop);
        if (ranges.branch || ranges.loop) {
            Frame *f = &s.frames[depth];
            assert(f->parent_end == end && f->resume == ranges.resume && f->visits_left == ranges.loop);
            assert(f->repeat_len == ranges.repeat_len);
            if (ranges.loop) assert(f->outer_ordinal == m.ordinal);
        }
    }
    free(data);
}
