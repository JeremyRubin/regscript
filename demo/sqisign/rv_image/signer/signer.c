#include <api.h>
#include <rng.h>
#include <stdio.h>

int main(void)
{
    unsigned char sk[CRYPTO_SECRETKEYBYTES], pk[CRYPTO_PUBLICKEYBYTES];
    unsigned char seed[48] = {0}, sig[CRYPTO_BYTES];
    unsigned long long n = 0;
    if (fread(sk, 1, sizeof sk, stdin) != sizeof sk ||
        fread(pk, 1, sizeof pk, stdin) != sizeof pk ||
        fread(seed, 1, 32, stdin) != 32 || getchar() != EOF) return 1;
    /* Reproducible entropy for the published KAT key only. */
    randombytes_init(seed, NULL, 256);
    if (crypto_sign_signature(sig, &n, seed, 32, sk) || n != sizeof sig ||
        crypto_sign_verify(sig, n, seed, 32, pk)) return 1;
    return fwrite(sig, 1, n, stdout) == n ? 0 : 1;
}
