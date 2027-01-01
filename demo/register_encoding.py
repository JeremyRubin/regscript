"""Canonical instruction encoders for the packed RegScript leaf."""

from enum import IntEnum

from inline_repeat import compact_size
from register_alu import ALU_OPS, encode_alu
from register_deque import MAX_BANKS
from register_policy import PolicyOp, TimelockMode


class TxField(IntEnum):
    VERSION = 0
    LOCKTIME = 1
    INPUT_COUNT = 2
    OUTPUT_COUNT = 3
    INPUT_INDEX = 4
    HAS_ANNEX = 5
    INPUT_LEAFHASH = 6
    INPUT_PREVOUT = 7
    INPUT_SEQUENCE = 8
    INPUT_AMOUNT = 9
    INPUT_SCRIPT = 10
    OUTPUT_AMOUNT = 11
    OUTPUT_SCRIPT = 12
    SPENDING_TOTAL = 13
    TX_FEE = 14

    @property
    def indexed(self):
        return TxField.INPUT_LEAFHASH <= self <= TxField.OUTPUT_SCRIPT


class Reduction(IntEnum):
    L1 = 0
    L0 = 1
    L2SQ = 2
    LINF = 3
    DOT = 4
    HAMMING = 5


ZERO_LENGTHS = (0, 256, 2, 3, 4, 5, 6, 7, 8, 12, 16, 24, 32, 48, 64, 128)
IV_SELECTOR = 0x20
CHAIN_BYTE_BASE = 0x31
CHAIN_WITNESS = 0xff

# Fixed operands after a family-b header. Only active tags belong here.
PACKED_POLICY_OPERANDS = {
    1: 0, 10: 1, 11: 1, 12: 5, 0x24: 3, 0x28: 1, 0x29: 1,
    0x2a: 0, 0x2b: 0, 0x2c: 1, 0x2d: 2, 0x2e: 2,
    **dict.fromkeys(range(0xb0, 0xc0), 2),
}


def zeros(length):
    return 0x10 if length == 1 else 0x20 + ZERO_LENGTHS.index(length)


def _header(base, dst):
    if not 0 <= dst < 16:
        raise ValueError("invalid destination")
    return base + dst


def constant(dst, data):
    if len(data) > 520:
        raise ValueError("constant exceeds 520 bytes")
    return bytes([_header(0x20, dst)]) + compact_size(len(data)) + data


def verify_equal(lhs, rhs):
    if not 0 <= lhs < 15:
        raise ValueError("equality requires a register")
    header = bytes([0xc0 + lhs])
    if isinstance(rhs, bytes):
        n = len(rhs)
        return header + (bytes([128 + n]) if n < 127 else bytes([255, n])) + rhs
    if not 0 <= rhs < 128:
        raise ValueError("invalid equality source")
    return header + bytes([rhs])


def hash_segments(dst, width, *segments):
    if not 1 <= width <= 32 or len(segments) > 64:
        raise ValueError("invalid hash width or selector count")
    n = len(segments)
    fields = [32 * n + width - 1] if 1 <= n <= 7 else [width - 1, n]
    return bytes([_header(0x10, dst), *fields, *segments])


def digits(dst, src, offset, width, count):
    if not 0 <= src < 128 or not 1 <= width <= 8 or not 1 <= count <= 64:
        raise ValueError("invalid digit fields")
    fields = src << 9 | (count - 1) << 3 | (width - 1)
    return bytes([_header(0x90, dst), fields >> 8, fields & 255, offset])


def reduce_bytes(mode, dst, lhs, rhs, out, *, broadcast):
    if not 1 <= out <= 8:
        raise ValueError("invalid reduction width")
    flags = (0 if broadcast else 128) | (Reduction(mode) << 3) | (out - 1)
    return bytes([_header(0xa0, dst), lhs, rhs, flags])


def slice_value(dst, src, start, length, out=None, *, byte_units=False, indexed=False):
    if not (0 <= src < 15 or 16 <= src <= 48):
        raise ValueError("invalid slice source")
    flags = src | (128 if byte_units else 0) | (64 if indexed else 0)
    default = length if byte_units else max(1, (length + 7) // 8)
    if out is None:
        out = default
    if not 1 <= out <= 255 or out < default:
        raise ValueError("invalid slice width")
    if src < 15 and (out == default or out in (2, 4, 8)):
        if out != default:
            flags |= (out.bit_length() - 1) << 4
        return bytes([_header(0x30, dst), flags, start, length])
    return bytes([_header(0xb0, dst), 0, flags, start, length, out])


def program_slice(dst, start, length, *, indexed=False):
    if not 0 <= start < 1 << 22 or not 1 <= length <= 520:
        raise ValueError("invalid program range")
    if max(start, length) <= 255:
        return bytes([_header(0x30, dst), 0xcf if indexed else 0x8f, start, length])
    return bytes([_header(0xb0, dst), 0x17 if indexed else 0x16]) + (start << 10 | length).to_bytes(4, "big")


def branch(condition, yes, no=b""):
    return bytes([0x53, condition]) + compact_size(len(yes)) + compact_size(len(no)) + yes + no


def verify(source):
    return bytes([0x52, source])


def schnorr_verify(key, signature, message, *, expected=True):
    """Require a literal boolean or the exact word in a register r0 through r13."""
    if isinstance(expected, bool):
        code = 14 + int(expected)
    elif 0 <= expected < 14:
        code = expected
    else:
        raise ValueError("invalid Schnorr expectation register")
    return bytes([0xb0 + code, 0x24, key, signature, message])


def load_builtin_curve(curve):
    return bytes([0x55, 0]) + compact_size(curve)


def timelock(mode, source):
    return bytes([0x56 + tuple(TimelockMode).index(mode), source])


def _region(bank):
    if not 0 <= bank < MAX_BANKS:
        raise ValueError("invalid region")
    return bank


def trim(bank, front, back):
    return bytes([0x5f, _region(bank), front, back])


def trim_all(bank):
    return bytes([0x5f, 0x80 | _region(bank)])


def specstr(dst, identifier):
    return bytes([_header(0x20, dst), 255]) + compact_size(identifier)


def join_segments(dst, *segments, framed=False):
    if len(segments) > 64:
        raise ValueError("too many join selectors")
    return bytes([_header(0x60, dst), len(segments) | (128 if framed else 0), *segments])


def policy_op(op, dst, *sources):
    """Encode a packed policy instruction. MOVE names a single scalar JOIN."""
    if op in ALU_OPS:
        a, b = sources
        return encode_alu(op, dst, a, b)
    if op == PolicyOp.MOVE:
        source, = sources
        if not (0 <= source < 15 or 16 <= source <= 48 or 64 <= source < 128):
            raise ValueError("MOVE requires a scalar source")
        return join_segments(dst, source)
    if PACKED_POLICY_OPERANDS.get(op) != len(sources):
        raise ValueError("unsupported packed policy operation or arity")
    return bytes([_header(0xb0, dst), op, *sources])


def chain_byte(register):
    """Select the byte at the current loop ordinal as CHAIN's starting index."""
    if not 0 <= register < 15:
        raise ValueError("invalid chain digit register")
    return CHAIN_BYTE_BASE + register


def sha256stream(dst, state, *segments, width=None, framed=False):
    """Absorb new segments, or finalize to a digest prefix when width is given."""
    count = len(segments)
    if not 0 <= state < 128 or count > 64:
        raise ValueError("invalid stream state selector or selector count")
    if width is not None and not 1 <= width <= 32:
        raise ValueError("invalid digest width")
    header = _header(0x10, dst)
    if width is not None and state == IV_SELECTOR:
        if not framed:
            return hash_segments(dst, width, *segments)
        return bytes([header, width - 1, 128 | count, *segments])
    code = min(count + 1, 7) | (0xc0 if framed else 0)
    fields = [header, (width or 1) - 1, code, state | (128 if width is not None else 0)]
    if count >= 6:
        fields.append(count)
    return bytes([*fields, *segments])


def tapbranch(dst, node, bank, count):
    if not 0 <= dst < 15:
        raise ValueError("PATH TAPBRANCH requires a register")
    return bytes([0xb0 + dst, 0x32, node, _region(bank), count])


def txget(dst, field, index=None):
    field = TxField(field)
    if (index is not None) != field.indexed:
        raise ValueError("wrong index arity for TXGET field")
    header = bytes([_header(0xb0, dst), 0x30, field])
    return header if index is None else header + bytes([index])


def loadpath(bank, index):
    return bytes([0xcf, _region(bank), index])
