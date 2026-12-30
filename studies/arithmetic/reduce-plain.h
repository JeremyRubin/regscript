/* Study replacement for the reduction section of interpreter/packed.h.
 * The reader bounds lhs to 520 bytes and checks the length of a vector
 * rhs. Broadcasts use a zero step so each iteration reads the same data. */
#include <stdlib.h>
#include <string.h>

static inline uint8_t byte_distance(uint8_t a, uint8_t b)
{
    return a < b ? b - a : a - b;
}

static inline uint8_t byte_popcount(uint8_t x)
{
    x -= (x >> 1) & 0x55;
    x = (x & 0x33) + ((x >> 2) & 0x33);
    return (x + (x >> 4)) & 15;
}

static inline uint32_t reduce_l1(const uint8_t *x, const uint8_t *y, size_t n, uint8_t pivot)
{
    /* Both inputs of the fixed-size loop must look like byte arrays
     * for Clang to select full-width PSADBW on a broadcast. */
    enum { width = 16 };
    uint8_t repeated[width];
    const size_t step = y ? width : 0;
    if (!y) {
        memset(repeated, pivot, width);
        y = repeated;
    }
    uint32_t sum = 0;
    while (n >= width) {
        for (size_t i = 0; i < width; ++i) sum += (uint32_t)abs(x[i] - y[i]);
        x += width;
        y += step;
        n -= width;
    }
    for (size_t i = 0; i < n; ++i) sum += (uint32_t)abs(x[i] - y[i]);
    return sum;
}

static inline uint32_t reduce_l0(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint16_t count = 0; /* At most 520. */
    for (size_t i = 0; i < n; ++i) count += x[i] != y[i * step];
    return count;
}

static inline uint32_t reduce_l2sq(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint32_t sum = 0;
    for (size_t i = 0; i < n; ++i) {
        uint32_t d = byte_distance(x[i], y[i * step]);
        sum += d * d;
    }
    return sum;
}

static inline uint32_t reduce_linf(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint8_t peak = 0;
    for (size_t i = 0; i < n; ++i) {
        uint8_t d = byte_distance(x[i], y[i * step]);
        if (d > peak) peak = d;
    }
    return peak;
}

static inline uint32_t reduce_dot(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint32_t sum = 0;
    for (size_t i = 0; i < n; ++i) sum += (uint32_t)x[i] * y[i * step];
    return sum;
}

static inline uint32_t reduce_hamming(const uint8_t *x, const uint8_t *y, size_t n, size_t step)
{
    uint16_t bits = 0; /* At most 520 * 8. */
    for (size_t i = 0; i < n; ++i) bits += byte_popcount(x[i] ^ y[i * step]);
    return bits;
}

static inline uint32_t rs_reduce(unsigned mode, RsSpan lhs, const uint8_t *rhs, uint8_t pivot)
{
    const uint8_t *x = lhs.data;
    size_t n = lhs.len;
    switch (mode) {
    case 0: return reduce_l1(x, rhs, n, pivot);
    case 1: return rhs ? reduce_l0(x, rhs, n, 1) : reduce_l0(x, &pivot, n, 0);
    case 2: return rhs ? reduce_l2sq(x, rhs, n, 1) : reduce_l2sq(x, &pivot, n, 0);
    case 3: return rhs ? reduce_linf(x, rhs, n, 1) : reduce_linf(x, &pivot, n, 0);
    case 4: return rhs ? reduce_dot(x, rhs, n, 1) : reduce_dot(x, &pivot, n, 0);
    case 5: return rhs ? reduce_hamming(x, rhs, n, 1) : reduce_hamming(x, &pivot, n, 0);
    default: return 0;
    }
}
