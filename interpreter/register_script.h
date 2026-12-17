#ifndef REGISTER_SCRIPT_H
#define REGISTER_SCRIPT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    const uint8_t *data;
    size_t len;
} RsSpan;

typedef enum { RS_SHA256, RS_SHA1, RS_RIPEMD160 } RsHash;

typedef struct {
    int id;                 /* 0 = secp256k1, 1 = P-521, -1 = explicit */
    unsigned width;         /* bytes per field element */
    RsSpan descriptor;      /* authenticated inline bytes for an explicit curve */
} RsCurve;

/* Services for one transaction input. A callback returning false aborts the
 * execution. Callbacks must set a host-side error for operational failures.
 * All spans are borrowed. Empty spans may have a null data pointer. */
typedef struct {
    void *user;
    uint32_t version, lock_time, sequence;

    /* Required. Authenticate this exact program/control against the spent
     * P2MR output and bind the sighash context to this leaf and annex. */
    bool (*authenticate)(void *, RsSpan program, RsSpan control, RsSpan annex);
    bool (*sighash)(void *, uint8_t flag, uint32_t site, uint8_t out[32]);

    /* Hash concatenated segments. The declared-bank leaf requests only
     * SHA256 (32 bytes). Historical leaves can also request 20-byte hashes. */
    bool (*digest)(void *, RsHash, const RsSpan *, size_t count, uint8_t *out);
    /* Optional acceleration for [start,end). Write state.len result bytes.
     * With no callback, CHAIN uses digest for each round. */
    bool (*chain)(void *, const RsSpan *prefix, size_t count, RsSpan state,
                  unsigned start, unsigned end, unsigned counter_width, uint8_t *out);

    /* Validate the explicit descriptor under LOADCURVE's rules. */
    bool (*domain)(void *, RsSpan descriptor);
    /* Return true and set *valid for either mathematical result. */
    bool (*schnorr)(void *, const RsCurve *, RsSpan pk, RsSpan sig, RsSpan msg, bool *valid);
    /* DEFAULT transaction digest bound to the depth-th ancestor of the
     * authenticated leaf. The control span remains valid through verification. */
    bool (*ancestor_sighash)(void *, uint8_t depth, uint32_t site, uint8_t out[32]);
} RsVerifier;

typedef struct {
    uint32_t spent, remaining, dispatches, hash_calls, hash_blocks;
} RsResult;

/* Private leaf versions used by the draft vectors. */
enum { RS_REGISTER_LEAF_VERSION = 0xda, RS_FLAT_LEAF_VERSION = 0xe8, RS_ROUTINE_LEAF_VERSION = 0xf6 };
enum { RS_VALUE_BYTES = 520, RS_REGISTERS = 15, RS_STACK_LIMIT = 1000, RS_MAX_WITNESS = 4000000 };
enum { RS_BLOCK_COMPUTE_LIMIT = 4000000, RS_TICKS_PER_CU = 4 };

/* Exactly one entry per transaction input, in any order. For a 0xda leaf
 * provide its authenticated decoded program. Use NULL for all other inputs.
 * Physical size includes witness item count and length prefixes, or zero
 * when the input has no serialized witness field. */
typedef struct {
    size_t physical_witness_bytes;
    const RsSpan *program;
} RsComputeInput;

/* Initialize block_remaining_cu to RS_BLOCK_COMPUTE_LIMIT at block entry.
 * Reserve once per transaction, before executing its scripts. Both outputs
 * are disjoint and change only on success. A transaction with no 0xda input
 * consumes no block reservation and returns zero transaction ticks. */
bool rs_reserve_transaction(uint32_t *block_remaining_cu, const RsComputeInput *inputs,
                            size_t count, uint32_t *transaction_ticks);

typedef struct RsWorkspace RsWorkspace;
typedef enum {
    RS_WORKSPACE_OK, RS_WORKSPACE_ALLOCATION, RS_WORKSPACE_BACKEND, RS_WORKSPACE_INTEGRITY
} RsWorkspaceError;

/* Reserve space for the registers and prealloc stack cells (0..1000).
 * Additional cells are allocated on demand and freed when rs_verify returns.
 * A full reserve covers ordinary VM execution. Routine schedules also
 * allocate a result tape of at most 4,000,000 bytes. Deque leaves
 * reuse the reserved stack cells for their declared bank/cursor arena,
 * or allocate the arena once if it exceeds the reserve (520,000 B max).
 * Returns NULL for invalid arguments or allocation failure. Allocate one
 * workspace per concurrent or nested verification. */
RsWorkspace *rs_workspace_create_memory(size_t prealloc);
void rs_workspace_destroy(RsWorkspace *); /* Accepts NULL. */

/* Workspace/storage status of the most recent verification. Other host
 * callbacks report operational failures through their own context. */
RsWorkspaceError rs_workspace_error(const RsWorkspace *);

/* Execute the selected Register Script leaf on a parsed input witness in wire
 * order. Its bytes must stay immutable throughout this call. Workspace and
 * result must be disjoint from each other, the verifier, and all input storage.
 * Pass NULL result to omit counters. A failed execution leaves zero counters. */
bool rs_verify(RsWorkspace *, const RsVerifier *, const RsSpan *items, size_t count, RsResult *);

/* Run one 0xda input using the balance from rs_reserve_transaction. The
 * host must supply the very same inputs used in admission. The transport
 * must validate/decode the transmitted item before substituting its decoded
 * span at items[1]. Supply the transmitted item's payload length (without
 * its CompactSize prefix). Authentication receives the decoded span.
 * Serialize updates to remaining_ticks. On failure the balance becomes zero
 * and the transaction is invalid. All rules on rs_verify's arguments apply. */
bool rs_verify_pooled(RsWorkspace *, const RsVerifier *, const RsSpan *items, size_t count,
                      size_t physical_program_bytes, uint32_t *remaining_ticks, RsResult *);

#ifdef __cplusplus
}
#endif
#endif
