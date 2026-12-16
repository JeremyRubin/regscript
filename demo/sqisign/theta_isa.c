/* Experimental p324_3 arithmetic for the isolated theta benchmark. */
#include <stdint.h>
#include <string.h>

enum { N = 11, BITS = 30 };
#define MASK ((1u << BITS) - 1)
#define TOP (3u << 24) /* p + 1 = TOP * 2^300 */

static uint32_t prime_digit(int i) { return i == N - 1 ? TOP - 1 : MASK; }

static int unpack(uint32_t d[N], const uint8_t in[4 * N])
{
    int different = 0;
    for (int i = N - 1; i >= 0; i--, in += 4) {
        d[i] = (uint32_t)in[0] << 24 | (uint32_t)in[1] << 16 |
               (uint32_t)in[2] << 8 | in[3];
        if (d[i] > MASK) return 0;
        if (!different && d[i] != prime_digit(i)) {
            if (d[i] > prime_digit(i)) return 0;
            different = 1;
        }
    }
    return different;
}

static uint32_t subtract(uint32_t d[N], const uint32_t a[N], const uint32_t *b)
{
    uint32_t borrow = 0;
    for (int i = 0; i < N; ++i) {
        uint32_t diff = a[i] - (b ? b[i] : prime_digit(i)) - borrow;
        borrow = diff >> 31;
        d[i] = diff & MASK;
    }
    return borrow;
}

static void add(uint32_t d[N], const uint32_t a[N], const uint32_t *b)
{
    uint32_t carry = 0;
    for (int i = 0; i < N; ++i) {
        uint32_t t = a[i] + (b ? b[i] : prime_digit(i)) + carry;
        d[i] = t & MASK;
        carry = t >> BITS;
    }
}

int theta_field(unsigned operation, const uint8_t left[4*N],
                const uint8_t right[4*N], uint8_t out[4*N])
{
    uint32_t a[N], b[N], d[N], reduced[N];
    if (!unpack(a, left) || !unpack(b, right)) return 0;
    if (operation == 0) {
        uint64_t t[2*N] = {0};
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                t[i+j] += (uint64_t)a[i] * b[j];
        for (int i = 0; i < N; ++i) {
            /* Add (t[i] mod B) * p * B^i, cancelling the low digit. */
            t[i+1] += t[i] >> BITS;
            t[i+N-1] += (t[i] & MASK) * TOP;
        }
        uint64_t carry = 0;
        for (int i = 0; i < N; ++i) {
            uint64_t t2 = t[i+N] + carry;
            d[i] = (uint32_t)t2 & MASK;
            carry = t2 >> BITS;
        }
    } else if (operation == 1) {
        add(d, a, b);
    } else if (operation == 2) {
        if (subtract(d, a, b)) add(d, d, NULL);
    } else {
        return 0;
    }
    if (operation != 2 && !subtract(reduced, d, NULL))
        memcpy(d, reduced, sizeof d);
    for (int i = N - 1; i >= 0; i--, out += 4) {
        out[0] = d[i] >> 24; out[1] = d[i] >> 16;
        out[2] = d[i] >> 8;  out[3] = d[i];
    }
    return 1;
}
