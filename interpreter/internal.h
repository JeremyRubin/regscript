#ifndef REGISTER_SCRIPT_INTERNAL_H
#define REGISTER_SCRIPT_INTERNAL_H

#include "register_script.h"
#include <string.h>

typedef struct RsExternalCells RsExternalCells;

struct RsWorkspace {
    const RsExternalCells *external;
    void *external_state;
    uint16_t order[RS_STACK_LIMIT], length[RS_REGISTERS + RS_STACK_LIMIT];
    RsWorkspaceError error;
    unsigned resident_slots, cell_width;
    size_t overflow_capacity;
    uint8_t **overflow;
    uint8_t payload[];
};

RsWorkspace *rs_workspace_alloc(size_t prealloc, unsigned width,
                                const RsExternalCells *external, size_t state_size);
uint8_t *rs_overflow_data(RsWorkspace *w, unsigned index);
bool rs_workspace_finish(RsWorkspace *w);

enum {
    OP_READ = 0, OP_HASH = 1, OP_SLICE = 3, OP_JOIN_BITS = 4, OP_REPEAT = 5,
    OP_JOIN = 6, OP_PATH = 7, OP_DIGITS = 9, OP_SUM_ABS = 10, OP_POLICY = 11,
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
    uint16_t returns;
    uint8_t arity;
} DequeRoutine;
typedef struct {
    uint32_t start, end, resume;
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
    uint8_t *ages;
    const DequeRoutine *routines;
    uint8_t *arena;
    uint8_t cursor_banks[255];
    unsigned call_count;
    ReturnFrame *returns;
    RegisterShadow *shadow;
    uint16_t preserve, dirty;
} Deques;
typedef struct {
    RsWorkspace *w;
    const RsVerifier *v;
    RsResult result;
    Reader stream;
    uint16_t main_count, alt_count, used, free_head;
    uint8_t ordinal;
    bool in_loop;
    const uint8_t *program_start;
    size_t program_length;
    uint32_t cached_position;
    uint8_t cached_flags, digests[7][32];
    RsCurve curve;
    Deques *deques;
} Machine;

#ifdef RS_STEP_DEBUG
/* The playground can stop immediately before an instruction. Returning true
 * interrupts this replay; rs_verify still performs its ordinary cleanup. */
bool rs_debug_before(const Machine *m, bool scan, const uint8_t *instruction);
void rs_debug_schedule(const Machine *m, const uint8_t *token);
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
bool rs_take(Reader *r, size_t n, RsSpan *out);
bool rs_byte(Reader *r, uint8_t *out);
bool rs_uleb32(Reader *r, uint32_t *out);
bool rs_compact(Reader *r, uint64_t *out);
bool rs_source(Machine *m, uint8_t selector, RsSpan *out);
bool rs_operand(Machine *m, Reader *r, RsSpan *out);
bool rs_write_value(Machine *m, unsigned dst, RsSpan value);
bool rs_segment_list(Machine *m, Reader *r, RsSpan parts[64], size_t *count, unsigned n);
bool rs_segments(Machine *m, Reader *r, RsSpan parts[64], size_t *count);
bool rs_stack_at(Machine *m, size_t index, bool remove, RsSpan *out);
bool rs_alt_push(Machine *m, RsSpan value);
bool rs_alt_pop(Machine *m, RsSpan *out);
bool rs_deque_op(Machine *m, Reader *r, unsigned kind, unsigned reg);
/* With no age output, validate the binding without accessing live state. */
bool rs_cursor(Deques *d, uint32_t selector, uint32_t n, unsigned *bank, uint64_t *age);
/* The returned span is borrowed until the next deque mutation or VM exit. */
bool rs_deque_peek(const Deques *d, unsigned id, uint64_t age, RsSpan *out);
bool rs_base_op(Machine *m, Reader *r, unsigned op, unsigned dst);
bool rs_hash_op(Machine *m, Reader *r, unsigned op, unsigned dst);
bool rs_policy_hash(Machine *m, unsigned kind, RsSpan value, unsigned dst);
bool rs_packed_product(Machine *m, Reader *r, unsigned op, unsigned dst);
bool rs_packed_slice(Machine *m, Reader *r, unsigned form, unsigned dst);
bool rs_policy_op(Machine *m, Reader *r, unsigned kind, unsigned dst);
#endif
