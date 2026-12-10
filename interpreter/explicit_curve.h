#ifndef REGSCRIPT_EXPLICIT_CURVE_H
#define REGSCRIPT_EXPLICIT_CURVE_H

#include "register_script.h"

enum { RS_CURVE_MAX_BYTES = 66, RS_CURVE_LIMBS = (RS_CURVE_MAX_BYTES + 3) / 4 };

typedef struct { uint32_t limb[RS_CURVE_LIMBS]; } RsCurveWord;
typedef struct { RsCurveWord x, y, z; } RsCurvePoint;

typedef struct {
    size_t limbs;
    RsCurveWord p, one, r2;
    uint32_t factor;
} RsCurveField;

typedef struct {
    unsigned width;
    RsCurveField field;
    RsCurveWord a, b, order;
    RsCurvePoint generator;
} RsExplicitCurve;

bool rs_explicit_domain(RsSpan descriptor);
bool rs_explicit_prepare(RsExplicitCurve *curve, RsSpan descriptor);
bool rs_explicit_check(const RsExplicitCurve *curve, RsSpan key, RsSpan sig, RsSpan msg,
                       bool *valid);

/* The named and explicit backends share the challenge transcript. */
bool rs_schnorr_challenge(unsigned width, const uint8_t *r, const uint8_t *key,
                          const uint8_t *msg, uint8_t *out);

#endif
