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

typedef enum { RS_INVALID, RS_VALID, RS_HOST_ERROR } RsStatus;

#ifdef RS_EXTENSIONS
/* Prevent a caller built for the extended grammar from linking the
 * base verifier, where the same instructions can signal SUCCESS. */
#define rs_scan_program rs_scan_program_extensions
#define rs_verify_spend rs_verify_spend_extensions

enum {
    RS_TX_VERSION, RS_TX_LOCKTIME, RS_TX_INPUT_COUNT, RS_TX_OUTPUT_COUNT,
    RS_TX_INPUT_INDEX, RS_TX_HAS_ANNEX, RS_TX_INPUT_LEAFHASH, RS_TX_INPUT_PREVOUT,
    RS_TX_INPUT_SEQUENCE, RS_TX_INPUT_AMOUNT, RS_TX_INPUT_SCRIPT,
    RS_TX_OUTPUT_AMOUNT, RS_TX_OUTPUT_SCRIPT, RS_TX_INPUT_PATH
};
#endif

/* One input's deterministic services. Only chain is optional. Borrowed
 * spans remain valid during the callback. Empty spans may have NULL data.
 * Report invalid consensus data as RS_INVALID. An unavailable service or
 * operational failure must return RS_HOST_ERROR, never a negative verdict. */
typedef struct {
    void *user;
    uint32_t version, lock_time, sequence;
    RsStatus (*authenticate)(void *, RsSpan program, RsSpan control, RsSpan annex);
    RsStatus (*sighash)(void *, uint8_t flag, uint32_t site, uint8_t out[32]);
    RsStatus (*domain)(void *, RsSpan descriptor);

    /* False always means host error. digest writes all 32 SHA256 bytes.
     * A framed digest may contain 128 spans (64 lengths and values).
     * chain writes state.len bytes for [start,end), or omit it to use digest.
     * schnorr writes the mathematical verdict, including a valid false result. */
    bool (*digest)(void *, const RsSpan *, size_t count, uint8_t *out);
    bool (*chain)(void *, const RsSpan *prefix, size_t count, RsSpan state,
                  unsigned start, unsigned end, unsigned counter_width, uint8_t *out);
    bool (*schnorr)(void *, const RsCurve *, RsSpan pk, RsSpan sig, RsSpan msg, bool *valid);
#ifdef RS_EXTENSIONS
    /* Required on TXGET and LOADPATH. Return a borrowed span valid until
     * the next callback. The host supplies authenticated paths and fields
     * from the same transaction as sighash. Missing index/path is invalid. */
    RsStatus (*transaction)(void *, unsigned field, uint64_t index, RsSpan *value);
#endif
} RsHost;

typedef struct {
    uint32_t spent, remaining, dispatches, hash_calls, hash_blocks;
} RsResult;

/* Provisional version of the Register Script leaf. */
enum { RS_REGISTER_LEAF_VERSION = 0xda };
enum { RS_VALUE_BYTES = 520, RS_REGISTERS = 15, RS_STACK_LIMIT = 1000, RS_MAX_WITNESS = 4000000 };
enum { RS_BLOCK_COMPUTE_LIMIT = 4000000, RS_TICKS_PER_CU = 4 };

/* Charge the physical block weight first, then add extra_weight for
 * every authenticated 0xda input before executing any scripts. No other
 * input contributes. Include the item count, prefixes and annex in W. */
typedef struct {
    uint32_t ticks;
    uint32_t extra_weight;
} RsInputCost;

RsStatus rs_input_cost(size_t physical_witness_bytes, RsSpan decoded, RsInputCost *);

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

RsWorkspaceError rs_workspace_error(const RsWorkspace *);

/* Verify one 0xda input under its own absolute allowance. Pass the
 * physical witness in wire order. Set decoded to NULL for raw programs.
 * For compact items first check the raw miss, decode and verify all match
 * reads, then pass the decoded span separately. The VM checks execution
 * reads against the original tape. The host authenticates decoded bytes.
 * Inputs must remain immutable. Workspace and optional result are disjoint
 * from all inputs and each other. Failure clears counters. Always compare
 * the return value explicitly with RS_VALID or RS_INVALID. */
RsStatus rs_verify_spend(RsWorkspace *, const RsHost *, const RsSpan *items, size_t count,
                         const RsSpan *decoded, RsResult *);

#ifdef __cplusplus
}
#endif
#endif
