#include "../verify.c"
#include <assert.h>

enum { FRAME_LIMIT = MAX_IF + MAX_REPEAT };
extern uint32_t nondet_u32(void);
extern size_t nondet_size(void);
extern uint8_t regscript_scan_advanced(uint64_t, uint64_t, uint32_t, uint32_t, uint8_t, uint8_t);

static bool bounds(const WalkState *s, RsSpan program, const uint8_t *prefix)
{
    if (s->depth > FRAME_LIMIT || s->loops > MAX_REPEAT || s->loops > s->depth ||
        s->depth - s->loops > MAX_IF || prefix[0] || prefix[s->depth] != s->loops)
        return false;
    const Reader *r = &s->reader;
    if (r->bytes.data != program.data || r->pos > r->bytes.len || r->bytes.len > program.len)
        return false;
    return s->depth ? r->bytes.len <= s->frames[s->depth - 1].resume : r->bytes.len == program.len;
}

/* prefix[i] counts the REPEAT frames strictly below frame i. A push
 * extends this ghost sequence. A pop needs no write to its live prefix. */
static bool frame_ok(const WalkState *s, RsSpan program, const uint8_t *prefix, unsigned i)
{
    if (i >= s->depth) return true;
    const Frame *f = &s->frames[i];
    return prefix[i] <= MAX_REPEAT && prefix[i] <= i && i - prefix[i] <= MAX_IF &&
           f->visits_left <= 1 && prefix[i + 1] == prefix[i] + f->visits_left &&
           f->resume <= f->parent_end && f->parent_end <= program.len &&
           (i ? f->parent_end <= s->frames[i - 1].resume : f->parent_end == program.len);
}

extern bool nondet_bool(void);
extern uint8_t *nondet_pointer(void);

/* scan_header.c checks these effects on the actual decoder, including
 * preservation of every older frame. The induction allows all bounded
 * subdivisions and terminal results, independently of the byte values. */
Outcome bounded_header(Machine *m, RsSpan program, bool scan, Layout *layout, WalkState *s)
{
    (void)m; (void)program;
    Reader *r = &s->reader;
    assert(scan && !layout && r->pos < r->bytes.len);
    if (nondet_bool()) return nondet_bool() ? INVALID : SUCCESS_MARKER;
    uint32_t cursor = nondet_u32();
    __CPROVER_assume(r->pos < cursor && cursor <= r->bytes.len);
    r->pos = cursor;
    if (nondet_bool()) {
        bool repeat = nondet_bool();
        if (repeat ? s->loops >= MAX_REPEAT : s->depth - s->loops >= MAX_IF) return INVALID;
        uint32_t end = nondet_u32(), resume = nondet_u32();
        __CPROVER_assume(cursor <= end && end <= resume && resume <= r->bytes.len);
        Frame *f = &s->frames[s->depth++];
        f->parent_end = (uint32_t)r->bytes.len;
        f->resume = resume;
        f->visits_left = repeat;
        s->loops += repeat;
        r->bytes.len = end;
    }
    return COMPLETE;
}

int main(void)
{
    size_t n = nondet_size();
    __CPROVER_assume(n <= MAX_WITNESS);
    uint8_t *bytes = nondet_pointer();
    RsSpan program = {bytes, n};
    WalkState s;
    uint8_t prefix[FRAME_LIMIT + 1];
    __CPROVER_havoc_object(&prefix);
    prefix[0] = 0;
    unsigned i = nondet_u32();
    __CPROVER_assume(i < FRAME_LIMIT);

    start_walk(&s, program);
    assert(s.depth == 0 && s.loops == 0 && s.reader.pos == 0 && s.reader.bytes.len == n);
    assert(bounds(&s, program, prefix) && frame_ok(&s, program, prefix, i));

    __CPROVER_havoc_object(&s);
    s.reader.bytes.data = program.data;
    __CPROVER_assume(bounds(&s, program, prefix));
    /* Any universally valid stack satisfies these particular instances. */
    __CPROVER_assume(frame_ok(&s, program, prefix, i));
    if (s.depth) __CPROVER_assume(frame_ok(&s, program, prefix, s.depth - 1));

    size_t old_pos = s.reader.pos;
    bool was_end = old_pos == s.reader.bytes.len;
    unsigned depth = s.depth;
    Machine m;
    __CPROVER_havoc_object(&m);
    size_t watched = nondet_size();
    __CPROVER_assume(watched < sizeof(m));
    unsigned char original = ((const unsigned char *)&m)[watched];
    Outcome status = walk_step(&m, program, true, NULL, &s);
    assert(((const unsigned char *)&m)[watched] == original);
    if (status == WALK_MORE) {
        assert(s.depth <= FRAME_LIMIT);
        if (s.depth > depth) prefix[s.depth] = (uint8_t)s.loops;
        assert(bounds(&s, program, prefix));
        assert(frame_ok(&s, program, prefix, i));
        assert(regscript_scan_advanced(old_pos, s.reader.pos, depth, s.depth,
                                      was_end, s.reader.pos == s.reader.bytes.len));
    } else {
        assert(status == COMPLETE || status == INVALID || status == SUCCESS_MARKER);
    }
}
