"""Value operations for native spending policies in the scalar register VM."""

from collections.abc import Callable, Sequence
from enum import IntEnum
from hashlib import new as new_hash, sha1, sha256
from operator import add, and_, eq, lt, or_, sub, xor

from script_vm import ScriptFailure, cast_to_bool, decode_script_num, encode_script_num


class PolicyOp(IntEnum):
    """Shared semantic IDs. The packed leaf remaps binary operations and MOVE."""

    CONST = 0
    ARG = 1
    EQUAL = 2
    ADD = 4
    SUB = 5
    NUMEQUAL = 6
    LT = 7
    BOOLAND = 8
    BOOLOR = 9
    NOT = 10
    SIZE = 11
    RIPEMD160 = 12  # Archived leaves only.
    SHA1 = 13       # Archived leaves only.
    HASH256 = 14
    HASH160 = 15    # Archived leaves only.
    VERIFY = 19
    IF = 20
    MOVE = 21
    DEPTH = 22
    PEEK = 23
    TAKE = 24
    TOALT = 25
    FROMALT = 26
    MUL = 0x20
    LOADCURVE = 0x23
    BIP340SCHNORR = 0x24
    XOR = 0x25
    AND = 0x26
    OR = 0x27
    INVERT = 0x28
    BYTEREV = 0x29
    LOAD32 = 0x2a
    LOADCOMPACT = 0x2b
    PACKCOMPACT = 0x2c
    UNPACK = 0x2d
    PACK = 0x2e


class WordFormat(IntEnum):
    SCRIPTNUM = 0
    UNSIGNED_LE = 1
    UNSIGNED_BE = 2


class TimelockMode(IntEnum):
    """Each TIMELOCK mode occupies one policy operation number."""
    ABS_HEIGHT = 0x11
    REL_BLOCKS = 0x12
    ABS_TIME = 0x1c
    REL_TIME512 = 0x1d


_NUMERIC = {PolicyOp.ADD: add, PolicyOp.SUB: sub, PolicyOp.NUMEQUAL: eq, PolicyOp.LT: lt}
_BITWISE = {PolicyOp.XOR: xor, PolicyOp.AND: and_, PolicyOp.OR: or_}
_INVERT_BYTES = bytes(reversed(range(256)))
_HASH_CALLS = {PolicyOp.RIPEMD160: 1, PolicyOp.SHA1: 1, PolicyOp.HASH256: 2, PolicyOp.HASH160: 2}
_WORD_MODULUS = 1 << 64
_SIGN_BIT = 1 << 63


def word(value: int, byteorder="little") -> bytes:
    """A 64-bit register word modulo 2^64, little-endian in the 0xda leaf."""
    return (value % _WORD_MODULUS).to_bytes(8, byteorder)


def scalar_word(value: int) -> bytes:
    """Archived scalar leaves use big-endian words in their signed programs."""
    return word(value, "big")


def word_value(data: bytes, byteorder="little", *, signed=False) -> int:
    if len(data) != 8:
        raise ScriptFailure("expected an eight-byte word")
    return int.from_bytes(data, byteorder, signed=signed)


def unpack_word(data: bytes, fmt: int, byteorder="little") -> bytes:
    if fmt == WordFormat.SCRIPTNUM:
        value = decode_script_num(data, 9)
        if not -_SIGN_BIT <= value < _SIGN_BIT:
            raise ScriptFailure("Script number exceeds signed word range")
        return word(value, byteorder)
    if fmt not in (WordFormat.UNSIGNED_LE, WordFormat.UNSIGNED_BE) or len(data) > 8:
        raise ScriptFailure("invalid unsigned word encoding")
    return word(int.from_bytes(data, "little" if fmt == WordFormat.UNSIGNED_LE else "big"), byteorder)


def pack_word(data: bytes, fmt: int, byteorder="little") -> bytes:
    if fmt == WordFormat.SCRIPTNUM:
        return encode_script_num(word_value(data, byteorder, signed=True))
    if fmt not in (WordFormat.UNSIGNED_LE, WordFormat.UNSIGNED_BE):
        raise ScriptFailure("unknown word format")
    value = word_value(data, byteorder)
    return value.to_bytes((value.bit_length() + 7) // 8, "little" if fmt == WordFormat.UNSIGNED_LE else "big")

BYTE_ARITY = {
    **dict.fromkeys(_BITWISE, 2),
    PolicyOp.INVERT: 1,
    PolicyOp.BYTEREV: 1,
}


def byte_op(op: PolicyOp, inputs: Sequence[bytes]) -> bytes:
    value = inputs[0]
    if op in _BITWISE:
        other = inputs[1]
        # Little-endian bit vectors align byte zero and implicitly right-pad
        # the shorter operand. Restore the wire width even for an all-zero result.
        bits = _BITWISE[op](int.from_bytes(value, "little"), int.from_bytes(other, "little"))
        return bits.to_bytes(max(len(value), len(other)), "little")
    if op == PolicyOp.INVERT:
        return value.translate(_INVERT_BYTES)
    if op == PolicyOp.BYTEREV:
        return value[::-1]
    raise ScriptFailure("invalid byte operation")


VALUE_ARITY = {
    **dict.fromkeys(_NUMERIC, 2),
    **BYTE_ARITY,
    **dict.fromkeys(_HASH_CALLS, 1),
    PolicyOp.EQUAL: 2,
    PolicyOp.BOOLAND: 2,
    PolicyOp.BOOLOR: 2,
    PolicyOp.NOT: 1,
    PolicyOp.SIZE: 1,
}


def multiply_words(left: bytes, right: bytes) -> tuple[bytes, bytes]:
    """Multiply unsigned word patterns and return numerical high and low halves."""
    a = word_value(left, "big")
    b = word_value(right, "big")
    high, low = divmod(a * b, _WORD_MODULUS)
    return scalar_word(high), scalar_word(low)


def hash_work(op: PolicyOp, size: int) -> tuple[int, int]:
    """Number of logical hash invocations and 64-byte compression blocks."""
    calls = _HASH_CALLS.get(op, 0)
    if not calls:
        return 0, 0
    # The second invocation of a double hash always processes a 32-byte digest.
    return calls, (size + 9 + 63) // 64 + (calls - 1)


def value_op(op: PolicyOp, inputs: Sequence[bytes], debit: Callable[[int], None]) -> bytes:
    """Evaluate already bounded register operands; dispatch is charged by the VM."""
    if VALUE_ARITY.get(op) != len(inputs):
        raise ScriptFailure("invalid register policy value operation or arity")
    value = inputs[0]
    if op == PolicyOp.SIZE:
        return scalar_word(len(value))
    if op in _HASH_CALLS:
        calls, blocks = hash_work(op, len(value))
        ripemd_blocks = blocks if op == PolicyOp.RIPEMD160 else int(op == PolicyOp.HASH160)
        debit(calls + blocks + (ripemd_blocks + 3) // 4)
        if op == PolicyOp.RIPEMD160:
            return new_hash("ripemd160", value).digest()
        if op == PolicyOp.SHA1:
            return sha1(value).digest()
        digest = sha256(value).digest()
        if op == PolicyOp.HASH256:
            return sha256(digest).digest()
        return new_hash("ripemd160", digest).digest()
    if op in _NUMERIC:
        left = word_value(value, "big", signed=True)
        right = word_value(inputs[1], "big", signed=True)
        result = _NUMERIC[op](left, right)
        return encode_script_num(result) if op in (PolicyOp.LT, PolicyOp.NUMEQUAL) else scalar_word(result)
    if op == PolicyOp.EQUAL:
        debit((max(len(value), len(inputs[1])) + 7) // 8)
        return encode_script_num(value == inputs[1])

    debit((sum(map(len, inputs)) + 7) // 8)
    if op in BYTE_ARITY:
        return byte_op(op, inputs)

    # Script truth also recognizes a final sign bit on an otherwise zero value.
    truth = cast_to_bool(value)
    if op == PolicyOp.NOT:
        truth = not truth
    elif op == PolicyOp.BOOLAND:
        truth = truth and cast_to_bool(inputs[1])
    elif op == PolicyOp.BOOLOR:
        truth = truth or cast_to_bool(inputs[1])
    return encode_script_num(truth)
