/* The pinned verifier's challenge computation is file-local. Include it
 * here so we can compare its projective result at every checkpoint. */
#include <stdio.h>
#include "verify.c"
#include "../../ancestor_challenge.inc"

int main(void)
{
    uint8_t key[PUBLICKEY_BYTES], signature[SIGNATURE_BYTES];
    if (fread(key, 1, sizeof key, stdin) != sizeof key ||
        fread(signature, 1, sizeof signature, stdin) != sizeof signature) return 1;
    public_key_t pk;
    signature_t sig;
    public_key_from_bytes(&pk, key);
    signature_from_bytes(&sig, signature);
    for (unsigned i = 0; i < 256; ++i) {
        uint8_t checkpoint[1 + 4 * FP2_ENCODED_BYTES];
        if (fread(checkpoint, 1, sizeof checkpoint, stdin) != sizeof checkpoint ||
            checkpoint[0] != i) return 1;
        sig.chall_coeff[0] = (sig.chall_coeff[0] & ~(digit_t)255) | i;
        ec_curve_t full, pruned;
        if (!compute_challenge_verify(&full, &sig, &pk.curve, pk.hint_pk) ||
            !resume_challenge(&pruned, &sig, checkpoint)) return 1;
        fp2_t lhs, rhs;
        fp2_mul(&lhs, &full.A, &pruned.C);
        fp2_mul(&rhs, &pruned.A, &full.C);
        if (!fp2_is_equal(&lhs, &rhs)) {
            fprintf(stderr, "challenge curve mismatch at prefix %02x\n", i);
            return 1;
        }
    }
    if (getchar() != EOF || ferror(stdin)) return 1;
    puts("All 256 checkpoint curves match the pinned challenge computation.");
    return 0;
}
