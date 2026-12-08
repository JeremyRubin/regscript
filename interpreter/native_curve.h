#ifndef REGISTER_SCRIPT_NATIVE_CURVE_H
#define REGISTER_SCRIPT_NATIVE_CURVE_H

#include "register_script.h"

#ifdef __cplusplus
extern "C" {
#endif

/* OpenSSL and libsecp256k1 callbacks. user is ignored. */
bool rs_native_domain(void *user, RsSpan descriptor);
bool rs_native_schnorr(void *user, const RsCurve *, RsSpan key, RsSpan signature,
                       RsSpan message, bool *valid);

/* Reuse arithmetic scratch and a validated domain for multiple checks on one
 * worker. A prepared curve owns its parameters and may outlive the input. */
typedef struct RsNativeCurve RsNativeCurve;
RsNativeCurve *rs_native_curve_open(const RsCurve *curve);
void rs_native_curve_close(RsNativeCurve *curve);
bool rs_native_curve_check(RsNativeCurve *curve, RsSpan key, RsSpan signature,
                           RsSpan message, bool *valid);

#ifdef __cplusplus
}
#endif
#endif
