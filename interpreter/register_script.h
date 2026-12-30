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

typedef struct {
    int id;                 /* 0 = secp256k1, 1 = P-521, -1 = explicit */
    unsigned width;         /* bytes per field element */
    RsSpan descriptor;      /* authenticated inline bytes for an explicit curve */
} RsCurve;

typedef struct RsPageReads RsPageReads;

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
} RsVerifier;

typedef struct {
    uint32_t spent, remaining, dispatches, hash_calls, hash_blocks;
} RsResult;

/* Provisional version of the Register Script leaf. */
enum { RS_REGISTER_LEAF_VERSION = 0xda };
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

typedef enum { RS_SCAN_INVALID, RS_SCAN_COMPLETE, RS_SCAN_SUCCESS } RsScan;
/* Inspect all definitions and MAIN without running the program. */
RsScan rs_scan_program(RsWorkspace *, RsSpan decoded);
typedef enum {
    RS_WORKSPACE_OK, RS_WORKSPACE_ALLOCATION, RS_WORKSPACE_BACKEND, RS_WORKSPACE_INTEGRITY
} RsWorkspaceError;

/* Reserve the registers and prealloc cells (0..1000) for the bank arena.
 * A larger arena uses a temporary allocation. Initially filled banks
 * always use fresh zeroed backing. Cursor ages live in the workspace.
 * Returns NULL for invalid arguments or allocation failure. Allocate one
 * workspace per concurrent or nested verification. */
RsWorkspace *rs_workspace_create_memory(size_t prealloc);
void rs_workspace_destroy(RsWorkspace *); /* Accepts NULL. */

/* Workspace/storage status of the most recent verification. Other host
 * callbacks report operational failures through their own context. */
RsWorkspaceError rs_workspace_error(const RsWorkspace *);

/* Execute a single 0xda leaf on a parsed input witness in wire
 * order. Its bytes must stay immutable throughout this call. Workspace and
 * result must be disjoint from each other, the verifier, and all input storage.
 * Pass NULL result to omit counters. A failed execution leaves zero counters. */
bool rs_verify(RsWorkspace *, const RsVerifier *, const RsSpan *items, size_t count, RsResult *);

/* Run one 0xda input using the balance from rs_reserve_transaction. The
 * host must supply the very same inputs used in admission. The transport
 * must validate/decode the transmitted item before substituting its decoded
 * span at items[1]. Supply the transmitted item's payload length (without
 * its CompactSize prefix). Authentication receives the decoded span.
 * Serialize updates to remaining_ticks. A false return zeros the balance.
 * Check workspace and host errors before treating it as a consensus
 * rejection. All rules on rs_verify's arguments apply. */
bool rs_verify_pooled(RsWorkspace *, const RsVerifier *, const RsSpan *items, size_t count,
                      size_t physical_program_bytes, uint32_t *remaining_ticks, RsResult *);

#ifdef __cplusplus
}
#endif
#endif
