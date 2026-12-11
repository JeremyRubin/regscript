/* The browser keeps its fully resident VM workspace and reuses a separate
 * bounded result tape for each routine verification. */
#include "internal.h"
#include <stdlib.h>

_Alignas(max_align_t) static uint8_t workspace[sizeof(RsWorkspace)
    + (RS_REGISTERS + RS_STACK_LIMIT) * RS_VALUE_BYTES];
_Alignas(max_align_t) static uint8_t tape[RS_MAX_WITNESS];
static bool workspace_in_use, tape_in_use;

void *malloc(size_t n)
{
    if (!workspace_in_use && n == sizeof(workspace)) {
        workspace_in_use = true;
        return workspace;
    }
    if (tape_in_use || n > sizeof(tape)) return NULL;
    tape_in_use = true;
    return tape;
}

void *realloc(void *p, size_t n)
{
    (void)p; (void)n;
    return NULL;
}

void free(void *p)
{
    if (p == workspace) workspace_in_use = false;
    if (p == tape) tape_in_use = false;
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
