"""Reference byte-escape codec for a candidate Compressed Tapleaf.

The marker is a pre-execution encoding byte, not an executed opcode. Other
bytes copy into the expanded Script directly, even within push data. C0 00
emits one literal C0 byte. The C0 01 depth marker emits a minimal ScriptNum
push of an active repeat's zero-based index; depth zero selects the innermost
repeat. Script is parsed only after expansion, preserving BIP 342's
OP_SUCCESSx rule.
The marker byte is a demonstration choice, not an assigned consensus byte.
"""

from dataclasses import dataclass
from typing import Collection, Sequence

MARKER = 0xC0  # An unassigned OP_SUCCESSx byte in this demonstration.
MAX_COMPACT_SIZE = (1 << 64) - 1
MAX_BLOCK_WEIGHT = 4_000_000
MAX_NESTING = 4
MAX_REPEAT = 256
OP_SUCCESS = {80, 98, *range(126, 130), *range(131, 135),
              *range(137, 139), *range(141, 143), *range(149, 154),
              *range(187, 255)}


@dataclass(frozen=True)
class Literal:
    data: bytes


@dataclass(frozen=True)
class Repeat:
    count: int
    body: tuple["Record | Counter", ...]


Record = Literal | Repeat


@dataclass(frozen=True)
class Counter:
    """Emit a minimal ScriptNum push of an active repeat's index."""

    depth: int = 0


def compact_size(value: int) -> bytes:
    if not isinstance(value, int) or not 0 <= value <= MAX_COMPACT_SIZE:
        raise ValueError("CompactSize value out of range")
    if value < 253:
        return bytes([value])
    if value <= 0xFFFF:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= 0xFFFFFFFF:
        return b"\xfe" + value.to_bytes(4, "little")
    return b"\xff" + value.to_bytes(8, "little")


def decoded_opcode_positions(
    script: bytes, activated_success: Collection[int] = ()
) -> int:
    """Count BIP 342 decoded positions, stopping at OP_SUCCESSx."""
    offset = 0
    positions = 0
    while offset < len(script):
        opcode = script[offset]
        offset += 1
        positions += 1
        if opcode in OP_SUCCESS and opcode not in activated_success:
            break
        if 1 <= opcode <= 75:
            pushed = opcode
        elif opcode in (76, 77, 78):
            width = {76: 1, 77: 2, 78: 4}[opcode]
            if len(script) - offset < width:
                raise ValueError("truncated push length")
            pushed = int.from_bytes(script[offset:offset + width], "little")
            offset += width
        else:
            continue
        if pushed > len(script) - offset:
            raise ValueError("truncated push data")
        offset += pushed
    return positions


def read_compact_size(data: bytes, offset: int, end: int) -> tuple[int, int]:
    if offset >= end:
        raise ValueError("truncated CompactSize")
    tag = data[offset]
    offset += 1
    if tag < 253:
        return tag, offset
    width = {253: 2, 254: 4, 255: 8}[tag]
    if end - offset < width:
        raise ValueError("truncated CompactSize")
    value = int.from_bytes(data[offset:offset + width], "little")
    if value < {2: 253, 4: 0x10000, 8: 0x100000000}[width]:
        raise ValueError("nonminimal CompactSize")
    return value, offset + width


def _checked_add(left: int, right: int) -> int:
    if right > MAX_COMPACT_SIZE - left:
        raise ValueError("expanded length overflow")
    return left + right


def _checked_mul(left: int, right: int) -> int:
    if right and left > MAX_COMPACT_SIZE // right:
        raise ValueError("expanded length overflow")
    return left * right


def _sum_counter_push_lengths(count: int) -> int:
    """Size of minimal ScriptNum pushes for indices zero through count-1."""
    one_byte = min(count, 17)
    two_bytes = max(0, min(count, 128) - 17)
    three_bytes = max(0, count - 128)
    return one_byte + 2 * two_bytes + 3 * three_bytes


def _counter_push(index: int) -> bytes:
    if index == 0:
        return b"\x00"
    if index <= 16:
        return bytes([0x50 + index])
    if index <= 127:
        return bytes([1, index])
    return bytes([2, index, 0])


def _length_sequence(
    data: bytes, offset: int, end: int, depth: int
) -> tuple[int, list[int]]:
    # Length is affine in the active outer-loop indices' ScriptNum push sizes.
    # Folding a repeat sums its own index contribution analytically, so a
    # nested repeat never makes preflight enumerate its expanded iterations.
    constant = 0
    coefficients = [0] * depth
    while offset < end:
        if data[offset] != MARKER:
            constant = _checked_add(constant, 1)
            offset += 1
            continue
        offset += 1
        count, offset = read_compact_size(data, offset, end)
        if count == 0:  # Escape one literal marker byte, even in push data.
            constant = _checked_add(constant, 1)
            continue
        if count == 1:
            if offset >= end:
                raise ValueError("truncated counter depth")
            selected_depth = data[offset]
            offset += 1
            if selected_depth >= depth:
                raise ValueError("counter depth is outside active repeats")
            selected = depth - 1 - selected_depth
            coefficients[selected] = _checked_add(coefficients[selected], 1)
            continue
        if depth >= MAX_NESTING:
            raise ValueError("repetition nesting limit exceeded")
        if not 2 <= count <= MAX_REPEAT:
            raise ValueError("repetition count out of range")
        body_length, offset = read_compact_size(data, offset, end)
        if body_length == 0 or body_length > end - offset:
            raise ValueError("empty or truncated repetition body")
        body_end = offset + body_length
        body_constant, body_coefficients = _length_sequence(
            data, offset, body_end, depth + 1
        )
        if body_constant == 0 and not any(body_coefficients):
            raise ValueError("repetition body expands to empty Script")
        repeated_constant = _checked_add(
            _checked_mul(count, body_constant),
            _checked_mul(
                body_coefficients[-1], _sum_counter_push_lengths(count)
            ),
        )
        constant = _checked_add(constant, repeated_constant)
        for index in range(depth):
            coefficients[index] = _checked_add(
                coefficients[index],
                _checked_mul(count, body_coefficients[index]),
            )
        offset = body_end
    return constant, coefficients


def preflight(encoded: bytes, witness_size: int) -> int:
    """Check marker syntax and witness-funded length before expansion."""
    if not isinstance(witness_size, int) or not 0 <= witness_size <= MAX_BLOCK_WEIGHT:
        raise ValueError("physical witness size out of block range")
    if len(encoded) > witness_size:
        raise ValueError("encoded Script exceeds physical witness size")
    length, coefficients = _length_sequence(encoded, 0, len(encoded), 0)
    assert not coefficients
    if length - len(encoded) > witness_size:
        raise ValueError("witness-derived expansion budget exceeded")
    return length


def _emit_sequence(
    data: bytes, offset: int, end: int, output: bytearray, indices: list[int]
) -> None:
    while offset < end:
        if data[offset] != MARKER:
            output.append(data[offset])
            offset += 1
            continue
        offset += 1
        count, offset = read_compact_size(data, offset, end)
        if count == 0:
            output.append(MARKER)
            continue
        if count == 1:
            selected_depth = data[offset]
            offset += 1
            output.extend(_counter_push(indices[-1 - selected_depth]))
            continue
        body_length, offset = read_compact_size(data, offset, end)
        body_end = offset + body_length
        for index in range(count):
            indices.append(index)
            _emit_sequence(data, offset, body_end, output, indices)
            indices.pop()
        offset = body_end


def expand(encoded: bytes, witness_size: int) -> bytes:
    length = preflight(encoded, witness_size)
    output = bytearray()
    _emit_sequence(encoded, 0, len(encoded), output, [])
    assert len(output) == length
    return bytes(output)


def validate(
    encoded: bytes, witness_size: int, activated_success: Collection[int] = ()
) -> tuple[bytes, int]:
    script = expand(encoded, witness_size)
    positions = decoded_opcode_positions(script, activated_success)
    if positions > witness_size:
        raise ValueError("witness-derived opcode budget exceeded")
    return script, positions


def _encode_literal(data: bytes) -> bytes:
    """Escape every marker byte, including marker bytes inside push data."""
    if not data:
        raise ValueError("empty literal")
    return data.replace(bytes([MARKER]), bytes([MARKER, 0]))


def _encode_sequence(records: Sequence[Record | Counter], depth: int) -> bytes:
    result = bytearray()
    for record in records:
        if isinstance(record, Literal):
            result.extend(_encode_literal(record.data))
        elif isinstance(record, Counter):
            if (
                type(record.depth) is not int
                or not 0 <= record.depth < depth
            ):
                raise ValueError("counter depth is outside active repeats")
            result.extend(bytes([MARKER, 1, record.depth]))
        elif isinstance(record, Repeat):
            if depth >= MAX_NESTING:
                raise ValueError("repetition nesting limit exceeded")
            if not 2 <= record.count <= MAX_REPEAT:
                raise ValueError("repetition count out of range")
            body = _encode_sequence(record.body, depth + 1)
            if not body:
                raise ValueError("empty repetition body")
            result.extend(
                bytes([MARKER]) + compact_size(record.count)
                + compact_size(len(body)) + body
            )
        else:
            raise TypeError("unknown repetition record")
    return bytes(result)


def encode(records: Sequence[Record | Counter]) -> bytes:
    """Encode literal bytes, nested repeats, and optional counter pushes."""
    encoded = _encode_sequence(records, 0)
    _length_sequence(encoded, 0, len(encoded), 0)
    return encoded
