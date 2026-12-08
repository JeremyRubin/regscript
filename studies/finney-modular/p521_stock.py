"""Stock Register Script P-521 chord verifier using a binary Mersenne fold."""

from finney_mul import _add, _be_word, _constant, _mul, _product_words, _sub
from p521 import P, WIDTH
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, byte, emit, static_repeat, zeros
from register_vm import Op, PolicyOp, STACK_DEST, policy_const, policy_op

B = 1 << 32
LIMBS = 9
H = 4096


def _verify_canonical(src):
    return b"".join((
        emit(Op.SLICE, 9, src, 0, 7, 1), emit(Op.VERIFY_EQUAL, 9, byte(0)),
        policy_op(PolicyOp.EQUAL, 9, src, 14), policy_op(PolicyOp.NOT, 9, 9),
        policy_op(PolicyOp.VERIFY, 0, 9),
    ))


def _slope_words():
    """Nine 64-bit words, least significant on top."""
    return b"".join((
        _constant(8, B), _be_word(STACK_DEST, 6, 0, 2),
        static_repeat(8, emit(Op.SLICE, 14, BYTE_UNITS | INDEX_BY_ITERATION | 6, 2, 8, 8),
                      _be_word(9, 14, 0, 4), _mul(9, 9, 9, 8),
                      _be_word(10, 14, 4, 4), _add(STACK_DEST, 9, 10)),
    ))


def _difference(a, b):
    """Push unsigned a-b+p in nine words, most significant word on top."""
    temp, diff, low, high, adjustment, radix, borrow = range(7, 14)

    def normalize(dst):
        return b"".join((
            policy_op(PolicyOp.FROMALT, diff), _sub(diff, diff, borrow),
            policy_op(PolicyOp.LT, borrow, diff, zeros(0)),
            _mul(adjustment, adjustment, borrow, radix), _add(dst, diff, adjustment),
        ))

    return b"".join((
        static_repeat(16, _be_word(temp, a, 2, 4, indexed=True), _be_word(diff, b, 2, 4, indexed=True),
                      _sub(diff, temp, diff), policy_op(PolicyOp.TOALT, 0, diff)),
        _constant(radix, B), _constant(borrow, 1),  # Incorporate p=512*B^16-1.
        static_repeat(8, normalize(low), normalize(high), _mul(high, high, high, radix),
                      _add(STACK_DEST, low, high)),
        _be_word(temp, a, 0, 2), _be_word(diff, b, 0, 2), _sub(diff, temp, diff),
        _sub(diff, diff, borrow), _constant(adjustment, 512), _add(STACK_DEST, diff, adjustment),
    ))


def _linear_terms(terms):
    """Save the 17 coefficients of L, most significant first."""
    def coefficient(offset, width, indexed):
        parts = [_constant(7, 0)]
        for sign, src in terms:
            parts.extend((_be_word(8, src, offset, width, indexed=indexed),
                          (_add if sign == 1 else _sub)(7, 7, 8)))
        return b"".join(parts + [policy_op(PolicyOp.TOALT, 0, 7)])
    return coefficient(0, 2, False) + static_repeat(16, coefficient(2, 4, True))


def _fold():
    """Check C=512*(Zlo-L)+Zhi=q*p, splitting the exact Z at 512 bits.

    With S=2^512, 512*S=p+1. Multiplication by 512 is invertible mod p,
    so this fold checks exactly Z=L mod p. The factors are below p and
    2p, giving 0<=Zhi<1024p and 0<=512*Zlo<=p. Since |L|<=3(p-1),
    any exact quotient satisfies |q|<2561. Its signed low 13 bits
    determine it uniquely because p=-1 mod 2^13.
    """
    radix, factor, carry, q, word, lo0, lo1, hi0, hi1, lin, total, tmp, scale, bias, sign = range(15)

    def split(lo, hi):
        # The high half of two word multiplies extracts each 32-bit digit.
        return (_add(word, word, sign) + _mul(lo, hi, word, radix) + _mul(word, lo, lo, radix))

    read_pair = (policy_op(PolicyOp.PEEK, word, byte(8)) + split(hi0, hi1)
                 + policy_op(PolicyOp.TAKE, word, byte(0)) + split(lo0, lo1))

    def term(lo, hi):
        return (policy_op(PolicyOp.FROMALT, lin) + _sub(total, lo, lin)
                + _mul(total, total, total, factor) + _add(total, total, hi))

    # Each signed column of C has magnitude <2049*B. With 0<=carry<=2H
    # and bias H * (B - 1), every checked total lies in (0, 2^45) and its
    # quotient lies in [0,2H]. ADD and SUB therefore compute exact sums.
    # The first carry is H+q; the final top digit must equal 512*q after
    # removing H, i.e. C+q=512*B^16*q.
    def next_digit():
        return (_add(total, total, carry) + _add(total, total, bias)
                + _mul(total, carry, total, radix) + emit(Op.VERIFY_EQUAL, total, zeros(0)))

    # q=-C0 mod 8192, chosen in [-4095,4096]. All valid relations have |q|<4096.
    get_q = (_constant(tmp, H) + _add(q, total, tmp) + _constant(scale, 1 << 51)
             + _mul(q, q, q, scale) + _constant(scale, 8192) + _mul(scale, q, q, scale)
             + _sub(q, tmp, q) + _add(carry, tmp, q))
    return b"".join((
        _constant(radix, B), _constant(factor, 512), _constant(sign, -(1 << 63)), _constant(bias, H * (B - 1)),
        read_pair, term(lo0, hi0), get_q, next_digit(), term(lo1, hi1), next_digit(),
        static_repeat(7, read_pair, term(lo0, hi0), next_digit(), term(lo1, hi1), next_digit()),
        # Z < 2^1043, so Zhi's last digit fits entirely in product word 16.
        policy_op(PolicyOp.PEEK, word, byte(8)), _add(word, word, sign), term(zeros(0), word),
        _add(total, total, carry), _constant(tmp, H), _sub(total, total, tmp),
        _mul(q, q, q, factor), emit(Op.VERIFY_EQUAL, total, q),
        static_repeat(10, policy_op(PolicyOp.TAKE, word, byte(0))),
    ))


def relation(difference, terms):
    square = difference is None
    save = b"".join(policy_op(PolicyOp.TOALT, 0, reg) for reg in range(7))
    restore = b"".join(policy_op(PolicyOp.FROMALT, reg) for reg in reversed(range(7)))
    return b"".join((
        save, b"" if square else _difference(*difference), _linear_terms(terms), _product_words(square, LIMBS), _fold(),
        b"" if square else static_repeat(9, policy_op(PolicyOp.TAKE, 9, byte(0))), restore,
    ))


def chord_program():
    """Verify a nonvertical chord on two authenticated canonical P-521 points."""
    return b"".join((
        policy_const(14, P.to_bytes(WIDTH, "big")), _verify_canonical(4), _verify_canonical(5),
        policy_op(PolicyOp.EQUAL, 8, 0, 2), policy_op(PolicyOp.NOT, 8, 8), policy_op(PolicyOp.VERIFY, 0, 8),
        emit(Op.READ, 6, WIDTH), _verify_canonical(6), _slope_words(),
        relation((2, 0), [(1, 3), (-1, 1)]), relation(None, [(1, 0), (1, 2), (1, 4)]),
        relation((0, 4), [(1, 1), (1, 5)]), static_repeat(9, policy_op(PolicyOp.TAKE, 9, byte(0))),
    ))
