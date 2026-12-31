"""Transcode the 140-byte SHRINCSPL-US tail to 159 bytes for Register Script.

The new bitstream is big-endian. Its first 177 fields are six-bit digits in
increasing source-slot order. The final 210 bits hold the original header.
"""

from fixtures import VECTOR_DIR
from register_fips205 import BYTE_UNITS, LITERAL, emit, static_repeat
from register_policy import PolicyOp, WordFormat, scalar_word
from register_vm import Op, STACK_DEST, policy_const, policy_op, stack_items
from yukon_register_kernel import measure
from yukon_shrincs import QUINT_MODULUS


def repack(source: bytes) -> bytes:
    if len(source) != 140:
        raise ValueError("expected a 140-byte source tail")
    header, digits = divmod(int.from_bytes(source, "little"), QUINT_MODULUS)
    if header >= 1 << 210:
        raise ValueError("noncanonical source tail")
    packed = 0
    for _ in range(177):
        digits, digit = divmod(digits, 35)
        packed = (packed << 6) | digit
    return ((packed << 210) | header).to_bytes(159, "big")


def _group(count):
    # sum(d + abs(d - 34)) equals 34*count precisely when every d <= 34.
    expected = scalar_word(34 * count)
    return b"".join((
        emit(Op.READ, 0, count * 6 // 8),
        emit(Op.DIGITS, 1, 0, 0, 6, count),
        emit(Op.SUM_ABS, 5, 1, 0, 8),
        emit(Op.SUM_ABS, 6, 1, 34, 8),
        policy_op(PolicyOp.ADD, 5, 5, 6),
        emit(Op.VERIFY_EQUAL, 5, LITERAL, len(expected)) + expected,
        policy_op(PolicyOp.MOVE, STACK_DEST, 1),
    ))


def register_tail():
    """Return the decoder. r3 holds 177 digits and r4 holds the 27-byte BE header."""
    return b"".join((
        static_repeat(2, _group(64)), _group(48),
        emit(Op.READ, 0, 27),
        emit(Op.SLICE, 1, 0, 0, 6, 1),
        policy_const(5, scalar_word(35)),
        policy_op(PolicyOp.UNPACK, 6, 1, WordFormat.UNSIGNED_BE),
        policy_op(PolicyOp.LT, 6, 6, 5),
        policy_op(PolicyOp.VERIFY, 0, 6),
        emit(Op.JOIN, 3, 2, stack_items(3), 1),
        emit(Op.SLICE, 4, 0, 6, 210, 27),
    ))


if __name__ == "__main__":
    import json
    signature = (VECTOR_DIR / "studies/yukon_2844.sig").read_bytes()
    print(json.dumps(measure(register_tail(), repack(signature[-140:])), indent=2))
