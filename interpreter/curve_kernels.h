#ifndef REGISTER_SCRIPT_CURVE_KERNELS_H
#define REGISTER_SCRIPT_CURVE_KERNELS_H
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* y^2 == x^3 + a*x + b (mod p). A zero modulus returns false. */
uint8_t regscript_word_on_curve(uint32_t p, uint32_t a, uint32_t b,
                                uint32_t x, uint32_t y);

/* LOADCURVE's six unsigned big-endian fields, decoded at width 1..4.
 * Rejects noncanonical widths and field values outside that encoding. */
uint8_t regscript_word_valid_domain(uint8_t width, uint32_t p, uint32_t a,
                                    uint32_t b, uint32_t x, uint32_t y,
                                    uint32_t n);

/* P-521 field membership. Arguments are in most-significant-first order. */
uint8_t regscript_p521_limbs_canonical(uint64_t hi, uint64_t w7, uint64_t w6,
                                       uint64_t w5, uint64_t w4, uint64_t w3,
                                       uint64_t w2, uint64_t w1, uint64_t lo);

/* Return digit index of the even representative of a canonical P-521 y.
 * Index 0 is least significant, index 8 contains nine bits. Pass the
 * original low word at every index, including when updating in place. */
uint64_t regscript_p521_even_y_limb(uint64_t low, uint64_t limb, uint8_t index);

#ifdef __cplusplus
}
#endif
#endif
