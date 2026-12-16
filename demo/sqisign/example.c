#include <api.h>
#include <stdio.h>

int main(void)
{
    unsigned char digest[32], pk[CRYPTO_PUBLICKEYBYTES], sk[CRYPTO_SECRETKEYBYTES];
    unsigned char signature[CRYPTO_BYTES];
    unsigned long long size = 0;

    if (fread(digest, 1, sizeof digest, stdin) != sizeof digest || getchar() != EOF || ferror(stdin)) {
        fputs("Expected exactly 32 binary digest bytes on stdin\n", stderr);
        return 1;
    }
    if (crypto_sign_keypair(pk, sk) ||
        crypto_sign_signature(signature, &size, digest, sizeof digest, sk) ||
        size != sizeof signature ||
        crypto_sign_verify(signature, size, digest, sizeof digest, pk)) {
        fputs("SQIsign signing or verification failed\n", stderr);
        return 1;
    }
    digest[0] ^= 1;
    if (crypto_sign_verify(signature, size, digest, sizeof digest, pk) == 0) {
        fputs("Accepted a changed digest\n", stderr);
        return 1;
    }
    printf("Verified %llu-byte SQIsign signature with %zu-byte public key; rejected changed digest\n",
           size, sizeof pk);
    return 0;
}
