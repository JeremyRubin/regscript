"""Packed RegScript compiler for the Finney circular-history experiment."""

from hashlib import sha256

from arithmetic import (ACCUMULATOR, CORRECTIONS, DIGITS, DOUBLE_LOOP_AGE, LOOP_AGE,
                        POINTS, PRODUCT, REVERSE_LOOP_AGE, SLOPE, read, write)
from finney384 import N, WIDTH, encoded, sha256_tag_digest
from finney_field import FIELD_BYTES
from finney_mul import C, CARRY_BIAS, RADIX
from register_deque import BankOp, bank_op, bank_source
from register_encoding import (branch, constant, hash_segments, policy_op, slice_value,
                               verify, verify_equal, zeros)
from register_fips205 import byte, emit, static_repeat
from register_policy import PolicyOp, word
from register_vm import Op, hash_widths


def _add(dst, left, right):
    return policy_op(PolicyOp.ADD, dst, left, right)


def _sub(dst, left, right):
    return policy_op(PolicyOp.SUB, dst, left, right)


def _constant(dst, value):
    return constant(dst, word(value))


def _mul(lo, hi, left, right):
    return bytes([0xb0 + lo, 0xb0 + hi, left, right])


def _be_word(dst, src, offset, size, *, indexed=False):
    # Curve encodings stay most-significant byte first. Convert each limb
    # once, as it enters the arithmetic registers.
    return (slice_value(dst, src, offset, size, 8, byte_units=True, indexed=indexed)
            + policy_op(PolicyOp.BYTEREV, dst, dst))


def _byte_slice(dst, src, offset, size):
    return slice_value(dst, src, offset, size, byte_units=True)


def _canonical(src):
    # All values with one of the high 352 bits clear are less than p.
    high, limit, equal, valid = 8, 9, 10, 11
    check_low = b"".join((
        _be_word(high, src, 44, 4),
        constant(limit, word(int.from_bytes(FIELD_BYTES[44:], "big"))),
        policy_op(PolicyOp.LT, valid, high, limit),
        verify(valid),
    ))
    return b"".join((
        _byte_slice(high, src, 0, 44),
        constant(limit, FIELD_BYTES[:44]),
        policy_op(PolicyOp.EQUAL, equal, high, limit),
        branch(equal, check_low),
    ))


def _corrections(square, linear, *, save):
    """Push high column first the coefficients of cQ-RQ+R²-cR-L-borrow*mR."""
    quotient, modulus_gap, total, term, slope_digit = range(7, 12)
    borrow = 13
    top = _be_word(term, quotient, 0, 1)
    q = _be_word(term, quotient, 1, 4, indexed=True)

    def adjust_slope(offset, indexed):
        if square:
            return b""
        return (_be_word(slope_digit, 6, offset, 4, indexed=indexed)
                + _mul(slope_digit, slope_digit, slope_digit, borrow)
                + _sub(total, total, slope_digit))
    low = bytearray(q + _mul(total, total, term, modulus_gap))
    for sign, src in linear:
        low.extend(_be_word(term, src, 0, 4, indexed=True))
        low.extend((_sub if sign == 1 else _add)(total, total, term))
    return b"".join((
        emit(Op.READ, quotient, WIDTH + 1), _constant(modulus_gap, C),
        top, _sub(total, byte(1), term), save,  # column 24
        static_repeat(11, q, _sub(total, zeros(8), term), adjust_slope(0, True), save),
        top, _mul(total, total, term, modulus_gap),
        _be_word(term, quotient, WIDTH - 3, 4), _sub(total, total, term),
        _sub(total, total, modulus_gap), adjust_slope(WIDTH - 4, False), save,  # column 12
        static_repeat(12, bytes(low) + save),
    ))


def _stack_for(bank):
    # Alternate stack holds corrections above the saved points and digits.
    return 1 if bank in (CORRECTIONS, POINTS, DIGITS) else 0


def _save(bank, src, stacks):
    if stacks:
        return bank_op(BankOp.PUSH, _stack_for(bank), src)
    return write(bank, src)


def _take(dst, bank, age, stacks):
    if stacks:
        return bank_op(BankOp.POP, _stack_for(bank), dst)
    return read(dst, bank, age)


def _difference(positive, negative, stacks):
    """Reverse the twelve 32-bit differences, then normalize pairs to words."""
    temp, diff, low, high, sign, radix, borrow = range(7, 14)
    digits = static_repeat(
        12, _be_word(temp, positive, 0, 4, indexed=True),
        _be_word(diff, negative, 0, 4, indexed=True),
        _sub(diff, temp, diff), _save(CORRECTIONS, diff, stacks),
    )

    def normalize(dst, age):
        return b"".join((
            _take(diff, CORRECTIONS, age, stacks), _sub(diff, diff, borrow),
            policy_op(PolicyOp.LT, borrow, radix, diff),
            _mul(sign, sign, borrow, radix), _add(dst, diff, sign),
        ))

    return b"".join((
        digits, _constant(radix, RADIX), _constant(borrow, 0),
        static_repeat(6, normalize(low, DOUBLE_LOOP_AGE),
                      normalize(high, DOUBLE_LOOP_AGE + 1),
                      _mul(high, high, high, radix), _add(low, low, high),
                      _save(PRODUCT, low, stacks)),
    ))


def _muladd(lo, hi, left, right, addend, carry):
    return bytes([0xb0 + lo, 0x0c, hi, left, right, addend, carry])


def _stack_product(square):
    # Each row leaves its low word on the alternate stack. Restore the
    # other five words over the carry before starting the next row.
    y, acc, x, carry = 3, 7, 8, 12
    restore = bank_op(BankOp.POP, 1, acc) + bank_op(BankOp.PUSH, 0, acc)
    term = b"".join((
        bank_op(BankOp.POP, 0, acc), read(x, 0, 5 if square else 11),
        _muladd(acc, carry, x, y, acc, carry), bank_op(BankOp.PUSH, 1, acc),
    ))
    row = b"".join((
        read(y, 0, LOOP_AGE + 6 if square else REVERSE_LOOP_AGE + 11),
        _constant(carry, 0), static_repeat(6, term),
        bank_op(BankOp.PUSH, 0, carry), static_repeat(5, restore),
    ))
    return b"".join((
        _constant(acc, 0), static_repeat(6, bank_op(BankOp.PUSH, 0, acc)),
        static_repeat(6, row), static_repeat(6, restore),
    ))


def _product(square, inline):
    # Each row consumes one difference limb and produces a finished word.
    # The inner loop rotates the oldest accumulator through MULADD.
    y, acc, x, carry = 3, 7, 8, 12
    left = bank_source(SLOPE, 6) if inline else x
    addend = bank_source(ACCUMULATOR, 5) if inline else acc
    term = b"".join((
        b"" if inline else read(acc, ACCUMULATOR, 5) + read(x, SLOPE, LOOP_AGE),
        _muladd(acc, carry, left, y, addend, carry),
        write(ACCUMULATOR, acc),
    ))
    row = b"".join((
        read(y, SLOPE, LOOP_AGE) if square else read(y, PRODUCT, 5),
        _constant(carry, 0), static_repeat(6, term),
        read(acc, ACCUMULATOR, 5), write(PRODUCT, acc), write(ACCUMULATOR, carry),
    ))
    return _constant(acc, 0) + static_repeat(6, write(ACCUMULATOR, acc)) + static_repeat(6, row)


def _verify_columns(inline, stacks):
    word, low, high, scale, carry, bias, total = (3, 7, 8, 9, 10, 11, 13)

    def check(digit, age):
        return b"".join((
            _take(total, CORRECTIONS, age, stacks), _add(total, total, digit),
            _add(total, total, carry), _add(total, total, bias),
            _mul(total, carry, total, scale), verify_equal(total, zeros(8)),
        ))

    def half(bank, base):
        source = bank_source(bank, 7) if inline else word
        return static_repeat(
            6, b"" if inline else _take(word, bank, REVERSE_LOOP_AGE + 5, stacks),
            _mul(low, high, source, scale),
            _mul(word, low, low, scale), check(low, DOUBLE_LOOP_AGE + base),
            check(high, DOUBLE_LOOP_AGE + base + 1),
        )

    return b"".join((
        _constant(scale, RADIX), _constant(carry, CARRY_BIAS),
        _constant(bias, CARRY_BIAS * (RADIX - 1)),
        half(PRODUCT, 0), half(ACCUMULATOR, 12),
        check(zeros(8), 24), _constant(word, CARRY_BIAS),
        verify_equal(carry, word),
    ))


def _chord(layout):
    """Preserve coordinates r0, r1, r2, r4, r5, slope r6 and caller-owned r14."""
    stacks = layout == "stacks"
    inline = layout == "fused"
    drop = static_repeat(6, bank_op(BankOp.POP, 0, 7)) if stacks else b""

    def relation(difference, linear):
        square = difference is None
        return b"".join((
            b"" if square else _difference(*difference, stacks),
            _corrections(square, linear, save=_save(CORRECTIONS, 9, stacks)),
            _stack_product(square) if stacks else _product(square, inline),
            _verify_columns(inline, stacks), b"" if square else drop,
        ))

    return b"".join((
        _canonical(4), _canonical(5), policy_op(PolicyOp.EQUAL, 8, 0, 2),
        policy_op(PolicyOp.NOT, 8, 8), verify(8),
        emit(Op.READ, 6, 48), _canonical(6),
        static_repeat(6, _be_word(7, 6, 0, 8, indexed=True), _save(SLOPE, 7, stacks)),
        relation((2, 0), [(1, 3), (-1, 1)]),
        relation(None, [(1, 0), (1, 2), (1, 4)]),
        relation((0, 4), [(1, 1), (1, 5)]), drop,
    ))


def _less_than_order(src):
    """Unsigned comparison of a 48-byte big-endian scalar against the fixed order."""
    current, limit, equal, less = 6, 7, 8, 9
    code = bytearray(_constant(less, 0))
    order = encoded(N)
    for i in reversed(range(0, WIDTH, 8)):
        # The highest unequal limb decides.
        code.extend(_be_word(current, src, i, 8))
        code.extend(constant(limit, word(int.from_bytes(order[i:i + 8], "big"))))
        code.extend(policy_op(PolicyOp.EQUAL, equal, current, limit))
        code.extend(branch(equal, b"", policy_op(PolicyOp.LT, less, current, limit)))
    code.extend(verify(less))
    return bytes(code)


def _open_path(bits, registers, width=WIDTH):
    """Use the unsigned index in r6 and leave the reconstructed root in r7."""
    return (b"".join(emit(Op.READ, reg, width) for reg in registers)
            + hash_segments(7, 32, *registers)
            + emit(Op.PATH, 7, zeros(0), 6, bits, hash_widths((bits + 7) // 8, 32), 7))


def _opening(root, bits, registers, width=WIDTH):
    return _open_path(bits, registers, width) + verify_equal(7, root)


def challenge_program(public_x):
    """Replace R.x in r0 with the 48-byte challenge over the current transaction."""
    if len(public_x) != WIDTH:
        raise ValueError("Finney-384 public key must be 48 bytes")
    rx, message, public, tag, first = range(5)
    return b"".join((
        emit(Op.SIGHASH, message, 0),
        constant(public, public_x),
        constant(tag, sha256_tag_digest(b"challenge", 1)),
        hash_segments(first, 32, tag, tag, rx, public, message),
        constant(tag, sha256_tag_digest(b"challenge", 2)),
        hash_segments(rx, 16, tag, tag, rx, public, message),
        emit(Op.JOIN, rx, 2, first, rx),
    ))


def opening(tables, roots, index, digest):
    window = tables.windows[index]
    path = _open_path(window.bits, (2, 3))
    if roots == "individual":
        return path + verify_equal(7, window.root)
    if roots == "blocks":
        # Check the same root immediately after PATH. Four adjacent literals
        # share one load and their offsets fit in an ordinary byte SLICE.
        load = b""
        if index % 4 == 0:
            block = b"".join(w.root for w in tables.windows[index:index + 4])
            load = constant(14, block)
        return (load + path + _byte_slice(8, 14, 32 * (index % 4), 32)
                + verify_equal(7, 8))
    init = constant(14, b"") if index == 0 else b""
    check = verify_equal(14, digest) if index + 1 == len(tables.windows) else b""
    return init + path + hash_segments(14, 32, 14, 7) + check


def compile_body(tables, layout, roots):
    if layout not in ("stacks", "rings", "fused") or roots not in ("individual", "blocks", "folded"):
        raise ValueError("unknown Finney layout or root strategy")
    stacks = layout == "stacks"
    in_register = roots == "individual"
    chord = _chord(layout)
    digits = 14 if in_register else 8
    chunks = [
        emit(Op.READ, 0, 48), emit(Op.READ, 1, 48), _less_than_order(1),
        _save(POINTS, 0, stacks), policy_op(PolicyOp.MOVE, 7, 1), challenge_program(tables.public),
        emit(Op.JOIN, digits, 2, 0, 7), emit(Op.READ, 6, 1),
        _opening(tables.offsets.root, 8, (0, 1, 2, 3)), _save(POINTS, 2, stacks), _save(POINTS, 3, stacks),
    ]
    if not in_register:
        chunks.append(_save(DIGITS, digits, stacks))
    digest = b""
    if roots == "folded":
        for window in tables.windows:
            digest = sha256(digest + window.root).digest()
    width = tables.bits // 8
    for i in range(len(tables.windows)):
        if not in_register:
            chunks.append(_take(digits, DIGITS, 0, stacks))
        # The low window of challenge || s is always at the same offset.
        # A zero-extending SLICE discards it and shifts in zeros on the left.
        chunks.extend((_byte_slice(6, digits, 96 - width, width),
                       slice_value(digits, digits, 0, 96 - width, 96, byte_units=True)))
        if not in_register:
            chunks.append(_save(DIGITS, digits, stacks))
        chunks.extend((opening(tables, roots, i, digest), emit(Op.READ, 4, 48),
                       emit(Op.READ, 5, 48), chord,
                       policy_op(PolicyOp.MOVE, 0, 4), policy_op(PolicyOp.MOVE, 1, 5)))
    if stacks and not in_register:
        chunks.append(bank_op(BankOp.POP, 1, digits))
    chunks.extend((_take(3, POINTS, 0, stacks), _take(2, POINTS, 1, stacks),
                   _take(4, POINTS, 2, stacks), emit(Op.READ, 5, 48), chord,
                   _byte_slice(6, 5, 47, 1), slice_value(6, 6, 7, 1),
                   verify_equal(6, b"\x00")))
    return b"".join(chunks)
