/* Experimental p324_3 arithmetic for the isolated theta benchmark. */
#include <stdint.h>
#include <string.h>

#ifdef SIX_LIMBS
enum { N = 6, BITS = 55 };
typedef uint64_t digit_t;
typedef __uint128_t accum_t;
#else
enum { N = 11, BITS = 30 };
typedef uint32_t digit_t;
typedef uint64_t accum_t;
#endif
enum { WIDTH = sizeof(digit_t), TOTAL = N * WIDTH };
#define MASK (((digit_t)1 << BITS) - 1)
/* p + 1 = TOP * (2^BITS)^(N-1) for either representation. */
#define TOP ((digit_t)3 << (324 - BITS * (N - 1)))

static digit_t prime_digit(int i) { return i == N - 1 ? TOP - 1 : MASK; }

static int unpack(digit_t d[N], const uint8_t in[TOTAL])
{
    int different = 0;
    for (int i = N - 1; i >= 0; i--, in += WIDTH) {
        d[i] = 0;
        for (int j = 0; j < WIDTH; ++j)
            d[i] = (d[i] << 8) | in[j];
        if (d[i] > MASK) return 0;
        if (!different && d[i] != prime_digit(i)) {
            if (d[i] > prime_digit(i)) return 0;
            different = 1;
        }
    }
    return different;
}

static digit_t subtract(digit_t d[N], const digit_t a[N], const digit_t *b)
{
    digit_t borrow = 0;
    for (int i = 0; i < N; ++i) {
        digit_t diff = a[i] - (b ? b[i] : prime_digit(i)) - borrow;
        borrow = diff >> (8 * WIDTH - 1);
        d[i] = diff & MASK;
    }
    return borrow;
}

static void add(digit_t d[N], const digit_t a[N], const digit_t *b)
{
    digit_t carry = 0;
    for (int i = 0; i < N; ++i) {
        digit_t t = a[i] + (b ? b[i] : prime_digit(i)) + carry;
        d[i] = t & MASK;
        carry = t >> BITS;
    }
}

int theta_field(unsigned operation, const uint8_t left[TOTAL],
                const uint8_t right[TOTAL], uint8_t out[TOTAL])
{
    digit_t a[N], b[N], d[N], reduced[N];
    if (!unpack(a, left) || !unpack(b, right)) return 0;
    if (operation == 0) {
        accum_t t[2*N] = {0};
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                t[i+j] += (accum_t)a[i] * b[j];
        for (int i = 0; i < N; ++i) {
            /* Add (t[i] mod B) * p * B^i, cancelling the low digit. */
            t[i+1] += t[i] >> BITS;
            t[i+N-1] += (t[i] & MASK) * TOP;
        }
        accum_t carry = 0;
        for (int i = 0; i < N; ++i) {
            accum_t t2 = t[i+N] + carry;
            d[i] = (digit_t)t2 & MASK;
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
    for (int i = N - 1; i >= 0; i--, out += WIDTH) {
        for (int j = WIDTH - 1; j >= 0; --j) {
            out[j] = (uint8_t)d[i];
            d[i] >>= 8;
        }
    }
    return 1;
}
