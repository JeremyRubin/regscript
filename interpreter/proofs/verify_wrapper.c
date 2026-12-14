#include "../verify.c"
#include <assert.h>

extern bool nondet_bool(void);
extern size_t nondet_size(void);
extern uint8_t nondet_u8(void);
extern uint16_t nondet_u16(void);
extern RsResult nondet_result(void);
extern uint32_t regscript_envelope_budget(uint64_t, uint64_t, uint64_t, uint64_t, uint8_t);
extern uint8_t regscript_verify_publication(uint8_t, uint8_t, uint8_t, uint8_t,
                                           uint8_t, uint8_t, uint8_t);

static RsSpan witness[4];
static RsWorkspace workspace;
static RsVerifier verifier;
static size_t count, final_cursor;
static uint32_t initial_work;
static uint16_t final_main, final_alt;
static unsigned watched_register;
static Outcome scan_out, execute_out;
static RsResult execution_receipt;
static bool auth_ok, finish_ok, authenticated, scanned, executed, finished;

static bool same_span(RsSpan a, RsSpan b)
{
    return a.data == b.data && a.len == b.len;
}

static bool same_result(RsResult a, RsResult b)
{
    return a.remaining == b.remaining && a.spent == b.spent && a.dispatches == b.dispatches &&
           a.hash_calls == b.hash_calls && a.hash_blocks == b.hash_blocks;
}

static bool authenticate(void *user, RsSpan program, RsSpan control, RsSpan annex)
{
    assert(!authenticated && !scanned && !finished);
    assert(user == verifier.user && same_span(program, witness[1]) && same_span(control, witness[2]));
    assert(same_span(annex, count == 4 ? witness[3] : (RsSpan){0}));
    assert(workspace.error == RS_WORKSPACE_OK);
    authenticated = true;
    return auth_ok;
}

/* A pure scan and an arbitrary execution outcome isolate the public wrapper
   from the obligations of the byte walker. Both calls observe its actual
   machine initialization. */
Outcome observe_walk(Machine *m, RsSpan program, bool scan, Layout *layout)
{
    assert(authenticated && auth_ok && !finished && !executed);
    assert(m->w == &workspace && m->v == &verifier && same_span(program, witness[1]) && !layout);
    assert(same_span(m->stream.bytes, witness[0]) && m->stream.pos == 0);
    assert(m->main_count == 0 && m->alt_count == 0 && m->used == 0 && m->free_head == UINT16_MAX);
    assert(!m->in_loop && m->ordinal == 0 && m->site == UINT32_MAX && m->cached_flags == 0);
    assert(m->curve.id == 1 && m->curve.width == 66 && same_span(m->curve.descriptor, (RsSpan){0}));
    assert(same_result(m->result, (RsResult){.remaining = initial_work}));
    if (scan) {
        assert(!scanned);
        scanned = true;
        return scan_out;
    }
    assert(scanned && scan_out == COMPLETE);
    assert(workspace.length[watched_register] == 0);
    executed = true;
    m->main_count = final_main;
    m->alt_count = final_alt;
    m->stream.pos = final_cursor;
    m->result = execution_receipt;
    return execute_out;
}

/* The two other leaf runners are unreachable for this theorem's control
   bytes. Check the dispatch boundary without expanding their interpreters. */
bool unexpected_register_profile(Machine *m, RsSpan program)
{
    (void)m; (void)program;
    assert(false);
    return false;
}

bool unexpected_routine_profile(Machine *m, RsSpan program, size_t physical)
{
    (void)physical;
    return unexpected_register_profile(m, program);
}

bool rs_workspace_finish(RsWorkspace *w)
{
    assert(w == &workspace && scanned && !finished);
    assert(executed == (scan_out == COMPLETE));
    finished = true;
    return finish_ok;
}

int main(void)
{
    count = nondet_size();
    bool has_workspace = nondet_bool(), has_verifier = nondet_bool();
    bool has_auth = nondet_bool(), has_items = nondet_bool(), has_result = nondet_bool();
    uint8_t first[4];
    __CPROVER_havoc_object(&first);
    bool valid_pointers = true;
    for (size_t i = 0; i < 4; ++i) {
        /* The wrapper only reads byte zero of the control and annex. The
           walker and host contracts receive the unchanged borrowed spans. */
        witness[i] = (RsSpan){nondet_bool() ? &first[nondet_u8() % 4] : NULL, nondet_size()};
        if (i < count && witness[i].len && !witness[i].data) valid_pointers = false;
    }
    const bool has_annex = count == 4;
    initial_work = regscript_envelope_budget(witness[0].len, witness[1].len, witness[2].len,
                                             witness[3].len, has_annex);
    RsSpan path = witness[2], annex = witness[3];
    /* This oracle models the flat leaf and invalid paths. The other
       assigned leaf versions have their own admission and exit rules. */
    if (path.len && path.data) {
        __CPROVER_assume(path.data[0] != (RS_REGISTER_LEAF_VERSION | 1));
        __CPROVER_assume(path.data[0] != (RS_ROUTINE_LEAF_VERSION | 1));
    }
    const bool eligible = has_workspace && has_verifier && has_auth && has_items &&
        (count == 3 || count == 4) && initial_work && valid_pointers &&
        (!has_annex || (annex.len && annex.data[0] == 0x50)) &&
        path.len && path.len <= 4097 && (path.len - 1) % 32 == 0 && path.data[0] == (RS_FLAT_LEAF_VERSION | 1);

    __CPROVER_havoc_object(&workspace);
    verifier.user = &witness;
    verifier.authenticate = has_auth ? authenticate : NULL;
    watched_register = nondet_u8() % RS_REGISTERS;
    scan_out = (Outcome)(nondet_u8() % 3);
    execute_out = (Outcome)(nondet_u8() % 3);
    auth_ok = nondet_bool();
    finish_ok = nondet_bool();
    final_cursor = nondet_size();
    final_main = nondet_u16();
    final_alt = nondet_u16();
    execution_receipt = nondet_result();
    RsResult result = nondet_result();

    bool accepted = rs_verify(has_workspace ? &workspace : NULL, has_verifier ? &verifier : NULL,
                              has_items ? witness : NULL, count, has_result ? &result : NULL);
    bool admitted = eligible && auth_ok;
    assert(authenticated == eligible && scanned == admitted && finished == admitted);
    assert(executed == (admitted && scan_out == COMPLETE));
    uint8_t publication = regscript_verify_publication(admitted, finish_ok, scan_out, execute_out,
        !final_main, !final_alt, final_cursor == witness[0].len);
    assert(accepted == (publication != 0));
    if (has_workspace && !admitted) assert(workspace.error == RS_WORKSPACE_OK);
    if (has_result) {
        RsResult expected = {0};
        if (publication == 1) expected.remaining = initial_work;
        if (publication == 2) expected = execution_receipt;
        assert(same_result(result, expected));
    }
}
