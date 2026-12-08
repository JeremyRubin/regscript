/* The browser always reserves the entire stack. workspace.c makes one
 * allocation per instance and never takes its overflow allocation path. */
#include "internal.h"
#include <stdlib.h>

_Alignas(max_align_t) static uint8_t workspace[sizeof(RsWorkspace)
    + (RS_REGISTERS + RS_STACK_LIMIT) * RS_VALUE_BYTES];
static bool in_use;

void *malloc(size_t n)
{
    if (in_use || n > sizeof(workspace)) return NULL;
    in_use = true;
    return workspace;
}

void *realloc(void *p, size_t n)
{
    (void)p; (void)n;
    return NULL;
}

void free(void *p)
{
    if (p == workspace) in_use = false;
}

void *memmove(void *dst, const void *src, size_t n)
{
    if (!n) return dst;
    unsigned char *d = dst;
    const unsigned char *s = src;
    if ((uintptr_t)d > (uintptr_t)s && (uintptr_t)d - (uintptr_t)s < n) {
        while (n) { --n; d[n] = s[n]; }
    } else {
        for (size_t i = 0; i < n; ++i) d[i] = s[i];
    }
    return dst;
}

void *memcpy(void *dst, const void *src, size_t n) { return memmove(dst, src, n); }

void *memset(void *dst, int value, size_t n)
{
    unsigned char *d = dst;
    for (size_t i = 0; i < n; ++i) d[i] = (unsigned char)value;
    return dst;
}

int memcmp(const void *left, const void *right, size_t n)
{
    const unsigned char *a = left, *b = right;
    for (size_t i = 0; i < n; ++i)
        if (a[i] != b[i]) return (int)a[i] - b[i];
    return 0;
}
