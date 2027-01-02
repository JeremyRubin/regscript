#ifndef REGISTER_SCRIPT_INTERNAL_H
#define REGISTER_SCRIPT_INTERNAL_H

#include "register_script.h"
#include <string.h>

/* Generated kernels use a boolean stop signal. The public host adapter
 * classifies failures and derives the per-input meter before entry. */
typedef struct RsPageReads RsPageReads;

typedef struct {
    void *user;
    uint32_t version, lock_time, sequence;

    /* Required. Authenticate this exact program/control against the spent
     * P2MR output and bind the sighash context to this leaf and annex. */
    bool (*authenticate)(void *, RsSpan program, RsSpan control, RsSpan annex);
    bool (*sighash)(void *, uint8_t flag, uint32_t site, uint8_t out[32]);

    /* SHA256 of the concatenated segments. Write all 32 bytes. */
    bool (*digest)(void *, const RsSpan *, size_t count, uint8_t *out);
    /* Optional acceleration for [start,end). Write state.len result bytes.
     * With no callback, CHAIN uses digest for each round. */
    bool (*chain)(void *, const RsSpan *prefix, size_t count, RsSpan state,
                  unsigned start, unsigned end, unsigned counter_width, uint8_t *out);

    /* Validate the explicit descriptor under LOADCURVE's rules. */
    bool (*domain)(void *, RsSpan descriptor);
    /* Return true and set *valid for either mathematical result. */
    bool (*schnorr)(void *, const RsCurve *, RsSpan pk, RsSpan sig, RsSpan msg, bool *valid);
    RsPageReads *pages;
    bool (*transaction)(void *, unsigned field, uint64_t index, RsSpan *value);
} RsVerifier;

typedef struct {
    size_t physical_witness_bytes;
    const RsSpan *program;
} RsComputeInput;

bool rs_reserve_transaction(uint32_t *block_remaining_cu, const RsComputeInput *inputs,
                            size_t count, uint32_t *transaction_ticks);

bool rs_verify(RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, RsResult *);
bool rs_verify_pooled(RsWorkspace *, const RsVerifier *, const RsSpan *, size_t,
                      size_t, uint32_t *, RsResult *);

typedef struct RsExternalCells RsExternalCells;

struct RsWorkspace {
    const RsExternalCells *external;
    void *external_state;
    uint32_t ages[255];
    uint16_t length[RS_REGISTERS + RS_STACK_LIMIT];
    RsWorkspaceError error;
    unsigned resident_slots, cell_width;
    uint8_t payload[];
};

RsWorkspace *rs_workspace_alloc(size_t prealloc, unsigned width,
                                const RsExternalCells *external, size_t state_size);
bool rs_workspace_finish(RsWorkspace *w);

enum {
    OP_READ = 0, OP_HASH = 1, OP_SLICE = 3, OP_JOIN_BITS = 4, OP_REPEAT = 5,
    OP_JOIN = 6, OP_PATH = 7, OP_ALU = 8, OP_DIGITS = 9, OP_REDUCE = 10, OP_POLICY = 11,
    OP_VERIFY_EQUAL = 12, OP_SIGHASH = 13, OP_CHAIN = 14
};

typedef struct { RsSpan bytes; size_t pos; } Reader;
enum { RS_DEQUE_BANKS = 64, RS_ARRAY_FLAG = 2048, RS_DEQUE_BYTES = 520000 };
typedef struct {
    uint32_t offset, capacity, first, count;
    unsigned width, stride;
} DequeBank;
typedef struct {
    RsSpan body;
    unsigned repeats, conditionals;
    uint16_t return_mask;
    uint8_t arity;
} DequeRoutine;
typedef struct {
    uint32_t start, length, resume;
    uint8_t depth;
    bool batch;
} ReturnFrame;
typedef struct {
    uint16_t length[RS_REGISTERS];
    uint8_t data[RS_REGISTERS][RS_VALUE_BYTES];
} RegisterShadow;
typedef struct {
    DequeBank banks[RS_DEQUE_BANKS];
    bool has_arrays;
    unsigned count, routine_count, bank_bytes, cursor_count;
    uint16_t *default_lengths;
    uint32_t *ages;
    const DequeRoutine *routines;
    uint8_t *arena;
    uint8_t cursor_banks[255];
    unsigned call_count;
    ReturnFrame *frames;
    RegisterShadow *shadow;
    uint16_t preserve, dirty;
} Deques;
typedef struct {
    RsWorkspace *w;
    const RsVerifier *v;
    RsResult result;
    Reader stream;
    uint8_t ordinal;
    bool in_loop;
    const uint8_t *program_start;
    size_t program_length;
    uint32_t cached_position;
    uint8_t cached_flags, digests[7][32];
    RsCurve curve;
    Deques *deques;
} Machine;

struct RsPageReads {
    uint16_t end[(RS_MAX_WITNESS + 2047) / 2048];
    uint16_t frontier;
};
bool rs_page_reads_init(RsPageReads *reads, RsSpan compact, size_t decoded_len);
bool rs_page_instruction(Machine *m, Reader *r, size_t end, bool continuation);

#ifdef RS_STEP_DEBUG
/* The playground can stop immediately before an instruction. Returning true
 * interrupts this replay; rs_verify still performs its ordinary cleanup. */
bool rs_debug_before(const Machine *m, bool scan, const uint8_t *instruction);
void rs_debug_exit(const Machine *m);
#endif

/* Called for values larger than the workspace's inline cell width. */
struct RsExternalCells {
    bool (*fetch)(Machine *, const uint8_t *handle, size_t length, RsSpan *out);
    bool (*store)(Machine *, uint8_t *handle, RsSpan value);
    /* All temporary reads have been consumed by the current instruction. */
    void (*release_reads)(RsWorkspace *);
    void (*finish)(RsWorkspace *);
};

/* BEGIN Lean: units */
static inline size_t units(size_t n, size_t width) { return (n + width - 1) / width; }
/* END Lean: units */
/* BEGIN Lean: debit */
static inline bool debit(Machine *m, size_t n) {
    if (n > m->result.remaining) return false;
    m->result.remaining -= (uint32_t)n;
    m->result.spent += (uint32_t)n;
    return true;
}
/* END Lean: debit */

/* Resident program reader. Use rs_byte or rs_take for checked reads.
 * Peek and next require pos < bytes.len. Positions are relative to the
 * current routine unless converted to absolute program offsets. */
/* BEGIN Lean: rs_peek */
static inline uint8_t rs_peek(Reader *r)
{
    return r->bytes.data[r->pos];
}
/* END Lean: rs_peek */
/* BEGIN Lean: rs_next */
static inline uint8_t rs_next(Reader *r)
{
    return r->bytes.data[r->pos++];
}
/* END Lean: rs_next */
/* BEGIN Lean: rs_reader_at */
static inline const uint8_t *rs_reader_at(Reader *r, size_t offset)
{
    return r->bytes.data + offset;
}
/* END Lean: rs_reader_at */
/* BEGIN Lean: rs_program_position */
static inline uint32_t rs_program_position(Machine *m, Reader *r, size_t offset)
{
    return (uint32_t)(rs_reader_at(r, offset) - m->program_start);
}
/* END Lean: rs_program_position */

/* Borrow a range already checked against program_length. Only resume
 * a frame saved by call_deque_routine for this same program. */
/* BEGIN Lean: rs_program_range */
static inline RsSpan rs_program_range(Machine *m, size_t start, size_t length)
{
    return (RsSpan){m->program_start + start, length};
}
/* END Lean: rs_program_range */
/* BEGIN Lean: rs_resume */
static inline void rs_resume(Machine *m, Reader *r, const ReturnFrame *saved)
{
    r->bytes.data = m->program_start + saved->start;
    r->bytes.len = saved->length;
    r->pos = saved->resume;
}
/* END Lean: rs_resume */

typedef enum { INVALID, COMPLETE, SUCCESS_MARKER, WALK_MORE } Outcome;

bool rs_stream_segments(Machine *, Reader *, unsigned n, RsSpan parts[64], size_t *count,
                        uint8_t deferred[64]);
bool rs_extension_word(Machine *, Reader *, uint64_t *);
Outcome rs_extension(Machine *, Reader *, uint8_t op, unsigned dst, bool scan);
Outcome rs_initial_state(Machine *, unsigned dst, uint64_t id, bool scan);

bool rs_take(Reader *r, size_t n, RsSpan *out);
bool rs_byte(Reader *r, uint8_t *out);
bool rs_uleb32(Reader *r, uint32_t *out);
bool rs_compact(Reader *r, uint64_t *out);
bool rs_source(Machine *m, uint8_t selector, RsSpan *out);
bool rs_operand(Machine *m, Reader *r, RsSpan *out);
bool rs_write_value(Machine *m, unsigned dst, RsSpan value);
bool rs_segment_list(Machine *m, Reader *r, RsSpan parts[64], size_t *count, unsigned n);
bool rs_segments(Machine *m, Reader *r, RsSpan parts[64], size_t *count);
bool rs_deque_op(Machine *m, Reader *r, unsigned kind, unsigned reg);
/* With no age output, validate the binding without accessing live state. */
bool rs_cursor(Deques *d, uint32_t selector, uint32_t n, unsigned *bank, uint64_t *age);
/* The returned span is borrowed until the next deque mutation or VM exit. */
bool rs_deque_peek(const Deques *d, unsigned id, uint64_t age, RsSpan *out);
bool rs_base_op(Machine *m, Reader *r, unsigned op, unsigned dst);
bool rs_hash_op(Machine *m, Reader *r, unsigned op, unsigned dst);
Outcome rs_packed_alu(Machine *, Reader *, unsigned, bool);
bool rs_packed_product(Machine *m, Reader *r, unsigned op, unsigned dst);
bool rs_packed_slice(Machine *m, Reader *r, unsigned form, unsigned dst);
bool rs_policy_op(Machine *m, Reader *r, unsigned kind, unsigned dst);
#endif
