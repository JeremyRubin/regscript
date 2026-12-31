#ifndef REGISTER_SCRIPT_HASH_CELLS_H
#define REGISTER_SCRIPT_HASH_CELLS_H

#include "register_script.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Temporary, content-addressed storage private to one active verification.
 * put must retain a copy, or an existing identical value, until clear.
 * get copies at most capacity bytes into out and returns the stored length
 * on success, or zero on failure. Values passed here are 33..520 bytes.
 * The VM authenticates fetched bytes against the locally held length and
 * SHA256 key using the trusted verifier.digest. Callbacks must respect
 * buffer bounds. They may not retain pointers into the VM or its witness.
 * clear discards the verification's objects. It runs once after a put was
 * attempted, including when execution or the put itself fails. */
typedef struct {
    void *user;
    bool (*put)(void *, const uint8_t key[32], RsSpan value);
    size_t (*get)(void *, const uint8_t key[32], uint8_t *out, size_t capacity);
    bool (*clear)(void *);
} RsCellStore;

/* Reserve the registers and prealloc units of 32 bytes (0..1000) for
 * the bank arena. Only register values can use external storage.
 * All three callbacks are required. Their table is copied. The user
 * context must remain valid for the life of the workspace.
 * Returns NULL on failure.
 * Use rs_verify_spend and rs_workspace_destroy as for a resident workspace. */
RsWorkspace *rs_workspace_create_hash_cells(size_t prealloc, const RsCellStore *store);

#ifdef __cplusplus
}
#endif
#endif
