/* Committed input at 0x100: pk[83], sig[200], msg[32], prefix[1],
 * then the affine A coefficient and three affine x coordinates.
 * The complete leaf fixes both the public key and this checkpoint. */
static int
resume_challenge(ec_curve_t *E_chall, const signature_t *sig, const uint8_t *data)
{
    if ((uint8_t)sig->chall_coeff[0] != *data++)
        return 0;
    fp2_t A;
    ec_isog_even_t phi;
    if (!fp2_decode(&A, data) || !ec_curve_init_from_A(&phi.curve, &A))
        return 0;
    ec_curve_normalize_A24(&phi.curve);
    ec_point_t basis[3];
    for (int j = 0; j < 3; ++j) {
        data += FP2_ENCODED_BYTES;
        if (!fp2_decode(&basis[j].x, data))
            return 0;
        fp2_set_one(&basis[j].z);
    }
    scalar_t high;
    for (int i = 0; i < NWORDS_ORDER; ++i) {
        high[i] = sig->chall_coeff[i] >> 8;
        if (i + 1 < NWORDS_ORDER)
            high[i] |= sig->chall_coeff[i + 1] << (RADIX - 8);
    }
    if (!ec_ladder3pt(&phi.kernel, high, &basis[0], &basis[1], &basis[2], &phi.curve))
        return 0;
    phi.length = CHALLENGE_BITS + EC_EXTRA_TORSION - 8;
    return iso_isogeny_2chain(E_chall, &phi) == 0;
}
