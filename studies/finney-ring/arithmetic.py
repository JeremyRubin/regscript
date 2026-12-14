"""Direct circular-history lowering of the three Finney affine relations.

The experimental flat program starts with a ULEB128 count and (width,
capacity) pairs. HREAD and HWRITE embed one of 16 bank IDs in the policy
opcode; their register is the ordinary destination nibble. HREAD has a
one-byte age. Optional inline sources encode one of eight banks and a
small age in an otherwise unused source selector.
"""

from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / path) for path in ("demo", "studies", "studies/stark")]

import finney_circular_buffers as storage
import finney_field as field
import finney_mul as mul
import register_vm as vm
from register_fips205 import byte, emit, static_repeat, zeros
from register_policy import PolicyOp, WordFormat, word_value
from register_vm import Op, policy_op
from routines.compiler import varuint
from script_vm import ScriptFailure, witness_size


SLOPE, CORRECTIONS, PRODUCT, ACCUMULATOR, POINTS, DIGITS = range(6)
READ_BASE, WRITE_BASE = 0x40, 0x50
SOURCE_BASE = 0x40
LOOP_AGE, REVERSE_LOOP_AGE, REGISTER_AGE, DOUBLE_LOOP_AGE = 64, 128, 192, 208


def ring_header(layout):
    header = varuint(len(layout))
    for width, capacity in layout:
        header.extend(varuint(width) + varuint(capacity))
    return bytes(header)


def read(dst, bank, age):
    return policy_op(READ_BASE + bank, dst, age)


def write(bank, source):
    return policy_op(WRITE_BASE + bank, source)


def inline_source(bank, mode):
    # Modes 0..5 address fixed ages; 6 and 7 walk from newest and oldest.
    return SOURCE_BASE + 8 * bank + mode


def _difference(positive, negative):
    """Reverse the twelve 32-bit differences, then normalize pairs to words."""
    temp, diff, low, high, sign, radix, borrow = range(7, 14)
    digits = static_repeat(
        12, mul._be_word(temp, positive, 0, 4, indexed=True),
        mul._be_word(diff, negative, 0, 4, indexed=True),
        mul._sub(diff, temp, diff), write(CORRECTIONS, diff),
    )

    def normalize(dst, age):
        return b"".join((
            read(diff, CORRECTIONS, age), mul._sub(diff, diff, borrow),
            policy_op(PolicyOp.LT, borrow, diff, zeros(0)),
            policy_op(PolicyOp.UNPACK, borrow, borrow, WordFormat.UNSIGNED_BE),
            mul._mul(sign, sign, borrow, radix), mul._add(dst, diff, sign),
        ))

    return b"".join((
        digits, mul._constant(radix, mul.RADIX), mul._constant(borrow, 0),
        static_repeat(6, normalize(low, DOUBLE_LOOP_AGE),
                      normalize(high, DOUBLE_LOOP_AGE + 1),
                      mul._mul(high, high, high, radix), mul._add(low, low, high),
                      write(PRODUCT, low)),
    ))


def _product(square, inline):
    # r3 becomes free after the first relation has emitted its corrections.
    # The x operand dies at MUL, so its register can then hold the sum.
    y, acc, lo, hi, total, overflow, carry, sign = (3, 7, 8, 9, 10, 11, 12, 13)
    x = inline_source(SLOPE, 6) if inline else total
    term = b"".join((
        read(acc, ACCUMULATOR, 5), b"" if inline else read(x, SLOPE, LOOP_AGE),
        mul._mul(lo, hi, x, y), mul._add(total, lo, acc),
        policy_op(PolicyOp.LT, overflow, total, acc),
        policy_op(PolicyOp.UNPACK, overflow, overflow, WordFormat.UNSIGNED_BE),
        mul._add(hi, hi, overflow), mul._add(acc, total, carry),
        policy_op(PolicyOp.LT, overflow, acc, total),
        policy_op(PolicyOp.UNPACK, overflow, overflow, WordFormat.UNSIGNED_BE),
        mul._add(carry, hi, overflow), write(ACCUMULATOR, acc),
    ))
    # Each row consumes its oldest difference limb and produces one finished
    # word. The finished word can therefore reuse the same physical slot.
    row = b"".join((
        read(y, SLOPE, LOOP_AGE) if square else read(y, PRODUCT, 5),
        mul._constant(carry, 0), static_repeat(6, term),
        read(acc, ACCUMULATOR, 5), write(PRODUCT, acc),
        mul._add(carry, carry, sign), write(ACCUMULATOR, carry),
    ))
    return b"".join((
        mul._constant(sign, -(1 << 63)), static_repeat(6, write(ACCUMULATOR, sign)),
        static_repeat(6, row),
    ))


def _verify_columns(inline):
    word, low, high, scale, carry, bias, sign, total = (3, 7, 8, 9, 10, 11, 12, 13)

    def check(digit, age):
        return b"".join((
            read(total, CORRECTIONS, age), mul._add(total, total, digit),
            mul._add(total, total, carry), mul._add(total, total, bias),
            mul._mul(total, carry, total, scale), emit(Op.VERIFY_EQUAL, total, zeros(8)),
        ))

    def half(bank, base):
        source = inline_source(bank, 7) if inline else word
        return static_repeat(
            6, b"" if inline else read(word, bank, REVERSE_LOOP_AGE + 5),
            mul._add(word, source, sign), mul._mul(low, high, word, scale),
            mul._mul(word, low, low, scale), check(low, DOUBLE_LOOP_AGE + base),
            check(high, DOUBLE_LOOP_AGE + base + 1),
        )

    return b"".join((
        mul._constant(scale, mul.RADIX), mul._constant(carry, mul.CARRY_BIAS),
        mul._constant(bias, mul.CARRY_BIAS * (mul.RADIX - 1)),
        mul._constant(sign, -(1 << 63)), half(PRODUCT, 0), half(ACCUMULATOR, 12),
        check(zeros(0), 24), mul._constant(word, mul.CARRY_BIAS),
        emit(Op.VERIFY_EQUAL, carry, word),
    ))


def ring_chord(inline=False):
    """Preserve coordinates r0, r1, r2, r4, r5, slope r6 and caller-owned r14."""
    def relation(difference, linear):
        square = difference is None
        return b"".join((
            b"" if square else _difference(*difference),
            mul._corrections(square, linear, save=write(CORRECTIONS, 9)),
            _product(square, inline), _verify_columns(inline),
        ))

    return b"".join((
        field._canonical(4), field._canonical(5), policy_op(PolicyOp.EQUAL, 8, 0, 2),
        policy_op(PolicyOp.NOT, 8, 8), policy_op(PolicyOp.VERIFY, 0, 8),
        emit(Op.READ, 6, 48), field._canonical(6),
        static_repeat(6, mul._be_word(7, 6, 0, 8, indexed=True), write(SLOPE, 7)),
        relation((2, 0), [(1, 3), (-1, 1)]),
        relation(None, [(1, 0), (1, 2), (1, 4)]),
        relation((0, 4), [(1, 1), (1, 5)]),
    ))


def scan_ring_program(program):
    reader = vm._Reader(program, 0, len(program))
    count = reader.routine_uint()
    if not 1 <= count <= 16:
        raise ScriptFailure("invalid history bank count")
    layout = [(reader.routine_uint(), reader.routine_uint()) for _ in range(count)]
    if (any(not 1 <= width <= vm.MAX_ITEM or not capacity for width, capacity in layout)
            or sum(width * capacity for width, capacity in layout) > storage.ARENA_BYTES):
        raise ScriptFailure("invalid history bank dimensions")
    operands = {READ_BASE + i: 1 for i in range(16)}
    operands.update({WRITE_BASE + i: 0 for i in range(16)})
    with patch.dict(vm._POLICY_OPERAND_BYTES, operands):
        if vm._scan_success(program, reader.pos, len(program)):
            raise ScriptFailure("unexpected SUCCESS instruction in benchmark")
    return reader.pos, [storage.Ring(width, capacity) for width, capacity in layout]


class RingMachine(vm._Machine):
    def __init__(self, *args, banks, **kwargs):
        super().__init__(*args, **kwargs)
        self.banks = banks

    def bank(self, number):
        if not 0 <= number < len(self.banks):
            raise ScriptFailure("unknown history bank")
        return self.banks[number]

    def read_bank(self, bank, age):
        if age < 0:
            raise ScriptFailure("negative history age")
        self.debit((bank.width + 7) // 8)
        return bank.read(age)

    def source(self, selector, iteration):
        if SOURCE_BASE <= selector < SOURCE_BASE + 64:
            number, mode = divmod(selector - SOURCE_BASE, 8)
            bank = self.bank(number)
            if mode < 6:
                age = mode
            elif iteration is None:
                raise ScriptFailure("indexed history source outside a repeat")
            else:
                age = iteration if mode == 6 else bank.capacity - 1 - iteration
            return self.read_bank(bank, age)
        return super().source(selector, iteration)

    def numeric_source(self, selector, iteration):
        if SOURCE_BASE <= selector < SOURCE_BASE + 64:
            return self.source(selector, iteration)
        return super().numeric_source(selector, iteration)

    def policy_value(self, kind, dst, reader, iteration):
        if READ_BASE <= kind < WRITE_BASE:
            if dst >= vm.STACK_DEST:
                raise ScriptFailure("history read needs a register destination")
            bank = self.bank(kind - READ_BASE)
            operand = reader.byte()
            if operand < LOOP_AGE:
                age = operand
            elif REGISTER_AGE <= operand < REGISTER_AGE + vm.STACK_DEST:
                age = word_value(self.registers[operand - REGISTER_AGE])
            elif operand >= DOUBLE_LOOP_AGE + 32 or operand == REGISTER_AGE + vm.STACK_DEST:
                raise ScriptFailure("unknown history age encoding")
            elif iteration is None:
                raise ScriptFailure("indexed history read outside a repeat")
            elif operand < REVERSE_LOOP_AGE:
                age = operand - LOOP_AGE + iteration
            elif operand < REGISTER_AGE:
                age = operand - REVERSE_LOOP_AGE - iteration
            else:
                age = operand - DOUBLE_LOOP_AGE + 2 * iteration
            return self.read_bank(bank, age)
        if WRITE_BASE <= kind < WRITE_BASE + 16:
            bank = self.bank(kind - WRITE_BASE)
            bank.append(self.raw(dst, iteration))
            self.debit((bank.width + 7) // 8)
            return None
        return super().policy_value(kind, dst, reader, iteration)


def execute_ring(program, stream, tx, *, committed=None):
    """Run a candidate on its signed leaf or a separately specified control leaf."""
    start, banks = scan_ring_program(program)
    leaf = tx.context.authenticate_leaf(program if committed is None else committed,
                                        tx.control_block)
    budget = vm.register_work_budget(witness_size([*stream, program, tx.control_block]))
    machine = RingMachine(stream, tx.context, leaf, None, budget, research=False, banks=banks)
    machine.run(program, start, len(program))
    machine.finish()
    return machine
