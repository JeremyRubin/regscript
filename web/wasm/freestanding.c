/* The browser keeps its fully resident VM workspace and reuses one auxiliary arena
 * for the active leaf (declared banks or the historical result tape). */
#include "internal.h"
#include <stdlib.h>
#include <string.h>

_Alignas(max_align_t) static uint8_t workspace[sizeof(RsWorkspace)
    + (RS_REGISTERS + RS_STACK_LIMIT) * RS_VALUE_BYTES];
_Alignas(max_align_t) static uint8_t arena[RS_MAX_WITNESS];
static bool workspace_in_use, arena_in_use;

void *malloc(size_t n)
{
    if (!workspace_in_use && n == sizeof(workspace)) {
        workspace_in_use = true;
        return workspace;
    }
    if (arena_in_use || n > sizeof(arena)) return NULL;
    arena_in_use = true;
    return arena;
}

void *calloc(size_t count, size_t width)
{
    if (width && count > SIZE_MAX / width) return NULL;
    size_t n = count * width;
    void *p = malloc(n);
    if (p) memset(p, 0, n);
    return p;
}

void *realloc(void *p, size_t n)
{
    (void)p; (void)n;
    return NULL;
}

void free(void *p)
{
    if (p == workspace) workspace_in_use = false;
    if (p == arena) arena_in_use = false;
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
