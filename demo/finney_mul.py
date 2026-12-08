"""Six-word Finney field products with row-wise carry propagation."""

from finney384 import P, WIDTH
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, byte, emit, static_repeat, zeros
from register_vm import Op, PolicyOp, STACK_DEST, policy_const, policy_op, stack_items
from script_vm import encode_script_num


LIMBS = 6
RADIX = 1 << 32
FIELD_BOUND = 1 << 384
C = FIELD_BOUND - P
CARRY_BIAS = 1 << 28


def _constant(dst, value):
    return policy_const(dst, encode_script_num(value))


def _mul(lo, hi, left, right):
    return policy_op(PolicyOp.MUL, lo, hi, left, right)


def _add(dst, left, right):
    return policy_op(PolicyOp.ADD, dst, left, right)


def _sub(dst, left, right):
    return policy_op(PolicyOp.SUB, dst, left, right)


def _be_word(dst, src, offset, size, *, indexed=False):
    """Decode one through four big-endian bytes as an unsigned numeric operand."""
    parts = []
    if indexed:
        parts.append(emit(Op.SLICE, 14, BYTE_UNITS | INDEX_BY_ITERATION | src, offset, size, size))
        src, offset = 14, 0
    for i in reversed(range(offset, offset + size)):
        parts.append(emit(Op.SLICE, STACK_DEST, BYTE_UNITS | src, i, 1, 1))
    parts.append(emit(Op.JOIN, dst, 2, stack_items(size), zeros(1)))
    return b"".join(parts)


def slope_limbs():
    """Retain six full 64-bit words on the stack with the low word on top."""
    return _constant(8, RADIX) + static_repeat(
        LIMBS, emit(Op.SLICE, 14, BYTE_UNITS | INDEX_BY_ITERATION | 6, 0, 8, 8),
        _be_word(9, 14, 0, 4), _mul(9, 9, 9, 8),
        _be_word(10, 14, 4, 4), _add(STACK_DEST, 9, 10),
    )


def drop_limbs():
    return static_repeat(LIMBS, policy_op(PolicyOp.TAKE, 14, byte(0)))


def _difference(positive, negative):
    """Stack six words of A-B mod 2^384, high word on top. Return borrow in r13."""
    temp, diff, low, high, sign, radix, borrow = range(7, 14)
    # The input byte strings run high digit first; subtraction needs low digit first.
    words = static_repeat(
        2 * LIMBS, _be_word(temp, positive, 0, 4, indexed=True),
        _be_word(diff, negative, 0, 4, indexed=True), _sub(diff, temp, diff),
        policy_op(PolicyOp.TOALT, 0, diff),
    )

    def normalize(dst):
        return b"".join((
            policy_op(PolicyOp.FROMALT, diff), _sub(diff, diff, borrow),
            policy_op(PolicyOp.LT, borrow, diff, zeros(0)),
            _mul(sign, sign, borrow, radix), _add(dst, diff, sign),
        ))
    return b"".join((
        words, _constant(radix, RADIX), _constant(borrow, 0),
        static_repeat(LIMBS, normalize(low), normalize(high), _mul(high, high, high, radix),
                      _add(STACK_DEST, low, high)),
    ))


def _corrections(square, linear):
    """Push high column first the coefficients of cQ-RQ+R²-cR-L-borrow*mR."""
    quotient, constant, total, term, slope_digit = range(7, 12)
    borrow = 13
    save = policy_op(PolicyOp.TOALT, 0, total)
    top = _be_word(term, quotient, 0, 1)
    q = _be_word(term, quotient, 1, 4, indexed=True)

    def adjust_slope(offset, indexed):
        if square:
            return b""
        return (_be_word(slope_digit, 6, offset, 4, indexed=indexed)
                + _mul(slope_digit, slope_digit, slope_digit, borrow)
                + _sub(total, total, slope_digit))
    low = bytearray(q + _mul(total, total, term, constant))
    for sign, src in linear:
        low.extend(_be_word(term, src, 0, 4, indexed=True))
        low.extend((_sub if sign == 1 else _add)(total, total, term))
    return b"".join((
        emit(Op.READ, quotient, WIDTH + 1), _constant(constant, C),
        top, _sub(total, byte(1), term), save,  # column 24
        static_repeat(11, q, _sub(total, zeros(0), term), adjust_slope(0, True), save),
        top, _mul(total, total, term, constant),
        _be_word(term, quotient, WIDTH - 3, 4), _sub(total, total, term),
        _sub(total, total, constant), adjust_slope(WIDTH - 4, False), save,  # column 12
        static_repeat(12, bytes(low) + save),
    ))


def _product_words(square, limbs=LIMBS):
    """Push the full product as twice the input limb count, low word on top.

    Each row consumes and returns one accumulator word per limb. Its first
    written word is final. Park it on the alternate stack for the remainder
    of the multiplication. The high half of the final term begins the next
    accumulator window. Both loops execute the same bytecode for every row.
    """
    if not 3 <= limbs <= 15:
        raise ValueError("row multiplier requires 3..15 limbs")
    y, a, x, lo, hi, total, overflow, carry, sign, index, last_reg = range(11)
    last = 2 * limbs - 1
    init_last = _constant(last_reg, last) if last > 15 else b""
    last_source = last_reg if last > 15 else byte(last)
    # A biased word encodes (word xor 2^63) as int64. Ordering biased words
    # with signed LT is therefore exact unsigned ordering of their originals.
    # Adding an ordinary word directly to a biased word retains that bias.
    body = b"".join((
        policy_op(PolicyOp.TAKE, a, byte(0)),
        # With i advancing, the number of accumulator words still above the
        # operand falls by one, leaving the next source at a constant depth.
        policy_op(PolicyOp.PEEK, x, byte(limbs - 1) if square else last_source),
        _mul(lo, hi, x, y),
        _add(total, lo, a), policy_op(PolicyOp.LT, overflow, total, a),
        _add(hi, hi, overflow),
        _add(a, total, carry), policy_op(PolicyOp.LT, overflow, a, total),
        _add(carry, hi, overflow), policy_op(PolicyOp.TOALT, 0, a),
    ))
    # m_i*y_j + a_i + carry <= (2^64-1)^2 + 2*(2^64-1)
    #                         = 2^128-1, so the propagated high word fits.
    row = b"".join((
        (_add(index, byte(limbs), ITERATION) if square else _sub(index, last_source, ITERATION)),
        policy_op(PolicyOp.PEEK, y, index), _constant(carry, 0),
        static_repeat(limbs, body), _add(STACK_DEST, carry, sign),
        static_repeat(limbs - 1, policy_op(PolicyOp.FROMALT, STACK_DEST)),
    ))
    return b"".join((
        init_last, _constant(sign, -(1 << 63)),
        static_repeat(limbs, policy_op(PolicyOp.MOVE, STACK_DEST, sign)),
        static_repeat(limbs, row),
        static_repeat(limbs, policy_op(PolicyOp.FROMALT, STACK_DEST)),
    ))


def _verify_columns():
    """Check the field identity from the twelve unsigned product words."""
    word, low, high, scale, carry, bias, sign, total = range(8)

    def check(digit):
        return b"".join((
            policy_op(PolicyOp.FROMALT, total), _add(total, total, digit),
            _add(total, total, carry), _add(total, total, bias),
            _mul(total, carry, total, scale), emit(Op.VERIFY_EQUAL, total, zeros(0)),
        ))
    # Even with arbitrary 49-byte Q, each correction lies between -5*2^32
    # and (c+3)*2^32 < 2^60, including the signed linear terms.
    # The initial and final carry is H=2^28. The bias H*(2^32-1)
    # keeps each total positive and below 2^61 and each new carry below
    # 2^29. Thus the modular additions implement exact integer additions.
    # Multiplication by 2^32 tests divisibility and propagates the quotient.
    return b"".join((
        _constant(scale, RADIX), _constant(carry, CARRY_BIAS),
        _constant(bias, CARRY_BIAS * (RADIX - 1)), _constant(sign, -(1 << 63)),
        static_repeat(2 * LIMBS, policy_op(PolicyOp.TAKE, word, byte(0)),
                      _add(word, word, sign), _mul(low, high, word, scale),
                      _mul(word, low, low, scale), check(low), check(high)),
        check(zeros(0)), _constant(word, CARRY_BIAS), emit(Op.VERIFY_EQUAL, carry, word),
    ))


def mul_relation_program(difference, linear):
    """Check m*(A-B)-L = (Q-2^384)*p, or m²-L for the square."""
    square = difference is None
    save = b"".join(policy_op(PolicyOp.TOALT, 0, reg) for reg in range(7))
    restore = b"".join(policy_op(PolicyOp.FROMALT, reg) for reg in reversed(range(7)))
    return b"".join((
        save, b"" if square else _difference(*difference), _corrections(square, linear),
        _product_words(square), _verify_columns(), b"" if square else drop_limbs(), restore,
    ))


def mul_relation_witness(slope, rhs, linear):
    """Encode the biased quotient for the three affine relations.

    The largest absolute numerator is at most (p-1)^2 + 3(p-1), so
    an exact quotient differs from zero by at most p. Adding R puts
    it between zero and 2R, fitting one byte followed by 48 bytes.
    """
    quotient, residue = divmod(slope * rhs - sum(sign * value for sign, value in linear), P)
    if residue:
        raise ValueError("unsatisfied Finney field multiplication")
    return (quotient + FIELD_BOUND).to_bytes(WIDTH + 1, "big")
