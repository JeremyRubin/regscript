"""RegScript SHAKE256 challenge for the SQIsign p324_3 transaction profile."""

from register_deque import ARRAY_FLAG, BankOp, bank_op, batch, deque_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, byte, emit, static_repeat
from register_policy import PolicyOp, word
from register_vm import Op, policy_const, policy_if, policy_op


# A lane is a big-endian VM word. Its index is x + 5*y.
ROTATIONS = (0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
             41, 45, 15, 21, 8, 18, 2, 61, 56, 14)
ROUND_CONSTANTS = (
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
)


def _slice_lane(dst, src, offset=0):
    return emit(Op.SLICE, dst, BYTE_UNITS | INDEX_BY_ITERATION | src, offset, 8, 8)


def _round_schedule(routine_base, bank_base, routine_count):
    arities = (5, 2, 3, 3, 0)
    records = []
    ages = [0] * 4

    def invoke(routine, *operands):
        args = []
        for operand in operands:
            if isinstance(operand, tuple):
                cursor, age = operand
                args.append((cursor, age - ages[cursor]))
                ages[cursor] = age
            else:
                args.append(operand)
        records.append((routine_base + routine, args))

    # WRITE appends newest-first, so emit lanes in descending destination order.
    for x in reversed(range(5)):
        invoke(0, *((0, x + 5*y) for y in range(5)))
    for x in reversed(range(5)):
        invoke(1, (1, (x - 1) % 5), (1, (x + 1) % 5))

    for dest in reversed(range(25)):
        y = dest % 5
        x = (3 * (dest // 5) + y) % 5  # inverse of (x,y) -> (y,2*x+3*y)
        src = x + 5*y
        invoke(2, (0, src), (2, x), word(1 << ROTATIONS[src]))
    for lane in reversed(range(25)):
        x, row = lane % 5, lane // 5 * 5
        invoke(3, (3, lane), (3, row + (x + 1) % 5), (3, row + (x + 2) % 5))
    invoke(4)
    batch_arities = [0] * routine_count
    batch_arities[routine_base:routine_base + len(arities)] = arities
    return batch(48, batch_arities, range(bank_base, bank_base + 4), records)


def challenge_parts(bank_base=0, routine_base=0, routine_count=None):
    """Take pk, recovered A, sighash in r10..12. Return 16 challenge bytes in r12.

    The caller supplies the fixed input widths (83, 82, 32). This is main
    code because the round schedule uses BATCH. It uses four fresh banks,
    five routines, registers r0..4, and r9..14. The state bank starts at zero.
    """
    state, parity, delta, permuted = range(bank_base, bank_base + 4)
    op = policy_op
    xor, mul, bit_or = PolicyOp.XOR, PolicyOp.MUL, PolicyOp.OR
    reverse = PolicyOp.BYTEREV

    def absorb(offset):
        return static_repeat(17, _slice_lane(0, 10, offset), op(reverse, 0, 0),
                             bank_op(BankOp.READ, state, 1, 0x40), op(xor, 0, 1, 0),
                             bank_op(BankOp.BWRITE, state, 0, 0x40))

    parity_body = (op(xor, 0, 0, 1) + op(xor, 0, 0, 2) + op(xor, 0, 0, 3) +
                   op(xor, 0, 0, 4) + bank_op(BankOp.WRITE, parity, 0))
    delta_body = (op(mul, 1, 2, 1, byte(2)) + op(bit_or, 1, 1, 2) + op(xor, 0, 0, 1) +
                  bank_op(BankOp.WRITE, delta, 0))
    rotate_body = (op(xor, 0, 0, 1) + op(mul, 0, 1, 0, 2) + op(bit_or, 0, 0, 1) +
                   bank_op(BankOp.WRITE, permuted, 0))
    chi_body = (op(PolicyOp.INVERT, 1, 1) + op(PolicyOp.AND, 1, 1, 2) +
                op(xor, 0, 0, 1) + bank_op(BankOp.WRITE, state, 0))
    # The first permutation consumes 136 bytes. Absorb the second padded
    # block after round 23, then run the identical batch schedule again.
    iota_body = (_slice_lane(0, 13) + bank_op(BankOp.READ, state, 1, 0) +
                 op(xor, 0, 0, 1) + bank_op(BankOp.BWRITE, state, 0, 0) +
                 op(PolicyOp.NUMEQUAL, 0, ITERATION, 14) + policy_if(0, absorb(136)))
    routines = [parity_body, delta_body, rotate_body, chi_body, iota_body]
    if routine_count is None:
        routine_count = routine_base + len(routines)
    if routine_count < routine_base + len(routines):
        raise ValueError('routine directory too short for the SHAKE256 challenge')
    schedule = _round_schedule(routine_base, bank_base, routine_count)
    padding = b"\x1f" + bytes(70) + b"\x80"
    constants = b"".join(map(word, ROUND_CONSTANTS))
    main = b"".join((
        policy_const(9, b"SQI"), policy_const(13, padding),
        emit(Op.JOIN, 10, 5, 9, 10, 11, 12, 13), policy_const(13, constants),
        emit(Op.JOIN, 13, 2, 13, 13),
        policy_const(14, word(23)), absorb(0), schedule,
        bank_op(BankOp.READ, state, 0, 0), op(reverse, 0, 0),
        bank_op(BankOp.READ, state, 1, 1), op(reverse, 1, 1),
        emit(Op.JOIN, 12, 2, 0, 1),
    ))
    return [(ARRAY_FLAG + 8, 25), (8, 5), (8, 5), (8, 25)], routines, main


def challenge_program():
    """Standalone relation probe: pk || recovered A || message || expected c."""
    banks, routines, challenge = challenge_parts()
    main = (emit(Op.READ, 10, 83) + emit(Op.READ, 11, 82) + emit(Op.READ, 12, 32) +
            challenge + emit(Op.READ, 0, 16) + emit(Op.VERIFY_EQUAL, 12, 0))
    return deque_program(banks, main, routines=routines, contribution=13000)
