#include <sig.h>
#include <stddef.h>
#include <stdint.h>

/* The VM initializes the input aperture and enters _start. */
__asm__(".section .text.start,\"ax\"\n.globl _start\n_start:\n"
        "li sp, 0x70000\ncall check_input\nebreak\n");

int check_input(void)
{
    const unsigned char *key = (const unsigned char *)(uintptr_t)0x100;
    const unsigned char *signature = key + 83;
    return sqisign_verify(signature, 200, signature + 200, 32, key) == 0;
}

void *memcpy(void *dst, const void *src, size_t n)
{
    unsigned char *out = dst;
    const unsigned char *in = src;
    for (size_t i = 0; i < n; ++i) out[i] = in[i];
    return dst;
}

void *memset(void *dst, int value, size_t n)
{
    unsigned char *out = dst;
    for (size_t i = 0; i < n; ++i) out[i] = (unsigned char)value;
    return dst;
}

void *memmove(void *dst, const void *src, size_t n)
{
    if ((uintptr_t)dst <= (uintptr_t)src) return memcpy(dst, src, n);
    unsigned char *out = dst;
    const unsigned char *in = src;
    while (n) {
        --n;
        out[n] = in[n];
    }
    return dst;
}
