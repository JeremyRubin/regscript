#include "../verify.c"
#include <assert.h>
#include <stddef.h>

/* Scalar subobjects used by the Lean semantics of next_repeat. */
_Static_assert(_Generic(((Frame *)0)->visits_left, uint16_t: 1, default: 0) &&
               _Generic(((Frame *)0)->repeat_len, uint8_t: 1, default: 0) &&
               _Generic(((Frame *)0)->resume, uint32_t: 1, default: 0) &&
               _Generic(((Machine *)0)->ordinal, uint8_t: 1, default: 0) &&
               _Generic(((Reader *)0)->pos, size_t: 1, default: 0) && SIZE_MAX == UINT64_MAX,
               "next_repeat scalar ABI");

#ifdef LAYOUT_LEVEL
_Static_assert(MAX_REPEAT == 4, "all supported layout levels must run in check_walk_resume.sh");
#endif

extern uint8_t nondet_byte(void);
extern uint32_t nondet_u32(void);
extern uint64_t regscript_add_layout_copies(uint64_t prefix, uint64_t body, uint16_t copies);
extern size_t nondet_size(void);
extern WalkState nondet_state(void);
extern Machine nondet_machine(void);
extern Layout nondet_layout(void);
extern uint16_t regscript_next_ordinal(uint8_t count, uint8_t current);
extern uint8_t regscript_resume_again(uint16_t visits);
extern uint32_t regscript_resume_pc(uint32_t stop, uint8_t len, uint16_t visits);
extern uint32_t regscript_resume_limit(uint32_t parent, uint32_t stop, uint16_t visits);
extern uint8_t regscript_resume_ordinal(uint16_t visits, uint8_t active, uint8_t outer);

/* A closed range must resume from the stack without fetching a header. */
Outcome unexpected_header(Machine *m, RsSpan program, bool scan, Layout *layout, WalkState *s)
{
    (void)m; (void)program; (void)scan; (void)layout; (void)s;
    assert(0 && "header decoded at the end of a range");
    return INVALID;
}

int main(void)
{
    WalkState s = nondet_state();
    Machine m = nondet_machine();
    Layout layout = nondet_layout();
    uint8_t selected[MAX_REPEAT];
    __CPROVER_havoc_object(&selected);
    layout.ordinals = selected;
    const bool scan = CHECK_PASS != 0, sites = CHECK_PASS == 2;
    uint32_t end = nondet_u32(), n = nondet_u32();
    __CPROVER_assume(end <= n && n <= MAX_WITNESS);
    RsSpan program = {s.reader.bytes.data, n};
    s.reader.bytes.len = s.reader.pos = end;
#ifdef LAYOUT_LEVEL
    s.loops = LAYOUT_LEVEL;
#endif
    unsigned depth = s.depth, loops = s.loops;
    __CPROVER_assume(depth <= MAX_IF + MAX_REPEAT &&
                     loops <= MAX_REPEAT && loops <= depth && depth - loops <= MAX_IF);
    if (!depth) {
        size_t sf = nondet_size(), mf = nondet_size();
        __CPROVER_assume(sf < sizeof(s) && mf < sizeof(m));
        uint8_t before_s = ((uint8_t *)&s)[sf], before_m = ((uint8_t *)&m)[mf];
        assert(walk_step(&m, program, scan, sites ? &layout : NULL, &s) == COMPLETE);
        assert(((uint8_t *)&s)[sf] == before_s && ((uint8_t *)&m)[mf] == before_m);
        return 0;
    }
    Frame f = s.frames[depth - 1];
    __CPROVER_assume(end <= f.resume && f.resume <= f.parent_end && f.parent_end <= n);
    bool repeat = f.visits_left != 0;
    __CPROVER_assume(repeat ? loops != 0 : depth > loops);
    unsigned j = loops ? loops - 1 : 0;
    uint8_t ordinal = s.ordinals[j];
    if (repeat) {
        __CPROVER_assume(end == f.resume && f.repeat_len <= end);
        if (scan) __CPROVER_assume(f.visits_left == 1);
        else __CPROVER_assume(f.repeat_len && (unsigned)ordinal + f.visits_left <= (unsigned)UINT8_MAX + 1);
    }

    uint64_t next = layout.next, index = layout.result;
    uint64_t start = layout.repeat_start[j], body = next - start;
    uint8_t copies = layout.last_ordinal[j], selected_copy = selected[j];
    uint32_t target = layout.offset;
    unsigned watched_level = nondet_byte();
    __CPROVER_assume(watched_level < MAX_REPEAT);
    uint8_t saved_count = layout.last_ordinal[watched_level], saved_selection = selected[watched_level];
    uint64_t saved_start = layout.repeat_start[watched_level];
    unsigned frame_watch = nondet_byte(), ordinal_watch = nondet_byte();
    __CPROVER_assume(frame_watch < depth && ordinal_watch < MAX_REPEAT);
    Frame old_frame = s.frames[frame_watch];
    uint8_t old_active = s.ordinals[ordinal_watch];
    size_t field = nondet_size();
    __CPROVER_assume(field < sizeof(m));
    unsigned char observed = ((const unsigned char *)&m)[field];
    bool in_loop = m.in_loop;
    uint8_t active = m.ordinal;

    Outcome result = walk_step(&m, program, scan, sites ? &layout : NULL, &s);
    assert(result == WALK_MORE && s.reader.bytes.data == program.data);
    uint16_t following = !scan && repeat ?
        regscript_next_ordinal((uint8_t)(ordinal + f.visits_left - 1), ordinal) : 256;
    bool revisit = following != 256;
    bool second_arm = !repeat && scan && end < f.resume;
    bool pop = !revisit && !second_arm;
    if (!scan) {
        assert(revisit == regscript_resume_again(f.visits_left));
        assert(s.reader.pos == regscript_resume_pc(f.resume, f.repeat_len, f.visits_left));
        assert(s.reader.bytes.len == regscript_resume_limit(f.parent_end, f.resume, f.visits_left));
        assert(m.ordinal == regscript_resume_ordinal(f.visits_left, repeat ? ordinal : active,
                                                     f.outer_ordinal));
    }
    assert(s.depth == depth - pop && s.loops == loops - (pop && repeat));
    assert(s.reader.pos == (revisit ? f.resume - f.repeat_len : second_arm ? end : f.resume));
    assert(s.reader.bytes.len == (revisit ? end : second_arm ? f.resume : f.parent_end));
    assert(s.ordinals[ordinal_watch] == (revisit && ordinal_watch == j ? following : old_active));
    assert(m.in_loop == (!scan && repeat && pop ? loops > 1 : in_loop));
    assert(m.ordinal == (revisit ? following : !scan && repeat && pop ? f.outer_ordinal : active));
    if (field != offsetof(Machine, ordinal) && field != offsetof(Machine, in_loop))
        assert(((const unsigned char *)&m)[field] == observed);

    Frame after = s.frames[frame_watch];
    assert(after.resume == old_frame.resume && after.parent_end == old_frame.parent_end &&
           after.outer_ordinal == old_frame.outer_ordinal && after.repeat_len == old_frame.repeat_len);
    assert(after.visits_left == old_frame.visits_left - (repeat && frame_watch == depth - 1));

    assert(layout.offset == target && layout.ordinals == selected);
    assert(layout.last_ordinal[watched_level] == saved_count && selected[watched_level] == saved_selection &&
           layout.repeat_start[watched_level] == saved_start);
    if (sites && repeat) {
        bool contains = target >= f.resume - f.repeat_len && target < f.resume;
        assert(layout.next == regscript_add_layout_copies(start, body, (uint16_t)copies + 1));
        assert(layout.result == (contains ? regscript_add_layout_copies(index, body, selected_copy) : index));
    } else {
        assert(layout.next == next && layout.result == index);
    }
}
