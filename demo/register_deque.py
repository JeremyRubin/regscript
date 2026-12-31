"""Bytecode construction and bounded value storage for the deque leaf."""

from dataclasses import dataclass
from enum import IntEnum

from script_vm import ScriptFailure


MAX_BANKS = 64
MAX_CURSORS = 255
ARRAY_FLAG = 2048
CURSOR_UNIT = 4096
CURSOR_AGE = 0xf8
ARENA_BYTES = 520_000
MAX_WIDTH = 520
BLOCK_COMPUTE_LIMIT = 4_000_000
CALL = 0x3f
EXTENDED = 0xa0


class BankOp(IntEnum):
    READ = 0x40
    WRITE = 0x50
    PUSH = 0x60
    POP = 0x70
    POPFRONT = 0x80
    COUNT = 0x90
    BWRITE = 0xa6


def uint(value):
    """Encode a shortest unsigned 32-bit LEB128."""
    if not 0 <= value <= 0xffffffff:
        raise ValueError("integer outside uint32")
    result = bytearray()
    while value >= 128:
        result.append(128 | (value & 127))
        value >>= 7
    result.append(value)
    return bytes(result)


def directory_header(regions, routines, contribution=None):
    """Pack both counts unless the six-bit count field would reach 63."""
    if not 0 <= regions <= MAX_BANKS or not 0 <= routines <= 255:
        raise ValueError("invalid program counts")
    short = regions < 8 and routines < 8 and (regions, routines) != (7, 7)
    header = regions + 8 * routines if short else 63 + regions
    prefix = bytearray([header])
    if contribution is not None:
        if type(contribution) is not int or not 0 <= contribution <= BLOCK_COMPUTE_LIMIT:
            raise ValueError("invalid compute contribution")
        prefix[0] |= 128
        prefix.extend(uint(contribution))
    if not short:
        prefix.append(routines)
    return bytes(prefix)


def read_directory_header(reader):
    header = reader.byte()
    contribution = reader.routine_uint() if header & 128 else None
    if contribution is not None and contribution > BLOCK_COMPUTE_LIMIT:
        raise ScriptFailure("compute contribution exceeds block limit")
    counts = header & 127
    if counts < 63:
        return counts & 7, counts >> 3, contribution
    regions, routines = counts - 63, reader.byte()
    if regions < 8 and routines < 8 and (regions, routines) != (7, 7):
        raise ScriptFailure("nonminimal program counts")
    return regions, routines, contribution


def _cursor_banks(regions, failure):
    """Validate the whole arena and assign consecutive cursors in region order."""
    banks = bytearray()
    used = 0
    for bank, (code, capacity) in enumerate(regions):
        count, width = divmod(code, CURSOR_UNIT)
        if not 0 <= count <= MAX_CURSORS - len(banks):
            raise failure("too many cursors")
        if width >= ARRAY_FLAG:
            width -= ARRAY_FLAG
        if not 1 <= width <= 2 * MAX_WIDTH or capacity < 1:
            raise failure("invalid deque declaration")
        stride = width if width <= MAX_WIDTH else width - MAX_WIDTH + 2
        used += stride * capacity
        if used > ARENA_BYTES:
            raise failure("deque declarations exceed arena")
        banks.extend(bytes([bank]) * count)
    return bytes(banks)


@dataclass(frozen=True)
class ProgramDirectory:
    contribution: int | None
    regions: tuple
    cursor_banks: bytes
    routines: tuple
    main_start: int
    arities: bytes
    returns: tuple[int, ...]

    def allocate(self):
        if not self.regions:
            return [DequeBank(MAX_WIDTH, 1000, variable=True)]
        banks = []
        for code, capacity in self.regions:
            code %= CURSOR_UNIT
            array = code >= ARRAY_FLAG
            width = code - ARRAY_FLAG if array else code
            variable = width > MAX_WIDTH
            if variable:
                width -= MAX_WIDTH
            banks.append(DequeBank(width, capacity, variable=variable, array=array))
        return banks


@dataclass(frozen=True)
class Routine:
    """An empty body shares the preceding definition, with an independent signature."""
    body: bytes
    arity: int = 0
    returns: tuple[int, ...] = ()

    def descriptor(self):
        if not 0 <= self.arity <= 15:
            raise ValueError("invalid routine arity")
        if (any(not 0 <= r < 15 for r in self.returns)
                or tuple(sorted(set(self.returns))) != self.returns):
            raise ValueError("return registers must be strictly increasing")
        size = len(self.body) << 4
        if not self.returns and self.arity < 15:
            return uint(size | self.arity)
        count = len(self.returns)
        prefix = uint(size | 15)
        if count < 15 and self.returns == tuple(range(count)):
            return prefix + bytes([count << 4 | self.arity])
        mask = sum(1 << r for r in self.returns)
        return prefix + bytes([0xf0 | self.arity]) + mask.to_bytes(2, "little")


def _descriptor(reader):
    size, tag = divmod(reader.routine_uint(), 16)
    if tag < 15:
        return size, tag, 0
    count, arity = divmod(reader.byte(), 16)
    if not count and arity < 15:
        raise ScriptFailure("nonminimal routine descriptor")
    if count < 15:
        return size, arity, (1 << count) - 1
    mask = int.from_bytes(reader.take(2), "little")
    # Only the full 15-register prefix has no shorter count encoding.
    if mask > 0x7fff or (mask != 0x7fff and not mask & (mask + 1)):
        raise ScriptFailure("invalid routine return mask")
    return size, arity, mask


def read_directory(reader, *, debit=None):
    """Validate every body range before the scanner can accept a marker."""
    count, routines, contribution = read_directory_header(reader)
    if debit is not None:
        debit(count + routines)
    regions = tuple((reader.routine_uint(), reader.routine_uint()) for _ in range(count))
    cursor_banks = _cursor_banks(regions, ScriptFailure)
    descriptors = [_descriptor(reader) for _ in range(routines)]
    if descriptors and not descriptors[0][0]:
        raise ScriptFailure("first routine cannot inherit a body")
    bodies = []
    for size, _, _ in descriptors:
        bodies.append(reader.span(size) if size else bodies[-1])
    return ProgramDirectory(contribution, regions, cursor_banks, tuple(bodies), reader.pos,
                            bytes(k for _, k, _ in descriptors), tuple(m for _, _, m in descriptors))


def deque_program(regions, main, *, routines=(), contribution=None):
    regions, routines = tuple(regions), tuple(routines)
    prefix = bytearray(directory_header(len(regions), len(routines), contribution))
    if routines and not routines[0].body:
        raise ValueError("first routine cannot inherit a body")
    _cursor_banks(regions, ValueError)
    for code, capacity in regions:
        prefix.extend(uint(code) + uint(capacity))
    for routine in routines:
        prefix.extend(routine.descriptor())
    return bytes(prefix) + b"".join(r.body for r in routines) + main


@dataclass(frozen=True)
class Cursor:
    """Adjust by a signed delta or set an absolute age before accessing the entry."""
    index: int
    value: int = 0
    absolute: bool = False

    def encode(self):
        if not 0 <= self.index < MAX_CURSORS:
            raise ValueError("invalid cursor index")
        if self.absolute:
            return uint(2 * self.index + 2) + uint(self.value)
        if not -(1 << 31) <= self.value < 1 << 31:
            raise ValueError("invalid cursor delta")
        return uint(2 * self.index + 1) + uint((self.value << 1) ^ (self.value >> 31))


def bank_op(operation, bank, register, age=None, *, literal_age=None):
    """BREAD and BWRITE accept an age-mode byte, a Cursor or a uint32 literal age."""
    operation = BankOp(operation)
    if not 0 <= bank < MAX_BANKS or not 0 <= register < 15:
        raise ValueError("invalid deque bank or register")
    if age is not None and not isinstance(age, Cursor) and not 0 <= age < 0xff:
        raise ValueError("invalid short age operand")
    if operation in (BankOp.READ, BankOp.BWRITE):
        if (age is None) == (literal_age is None):
            raise ValueError("indexed bank operations take one age")
    elif age is not None or literal_age is not None:
        raise ValueError("only indexed bank operations carry an age")
    if operation == BankOp.BWRITE:
        code = (operation, bank)
    elif bank < 16:
        code = (operation + bank,)
    else:
        code = (EXTENDED + (operation - BankOp.READ) // 16, bank)
    result = bytes((0xb0 + register, *code))
    if literal_age is not None:
        return result + b"\xff" + uint(literal_age)
    if isinstance(age, Cursor):
        return result + bytes([CURSOR_AGE]) + age.encode()
    return result + bytes([age]) if age is not None else result


def bank_source(bank, mode):
    if not 0 <= bank < 8 or not 0 <= mode < 8:
        raise ValueError("invalid inline deque source")
    return 0x40 + 8 * bank + mode


def _record(number, operands):
    if not 0 <= number < 255 or len(operands) > 15:
        raise ValueError("invalid routine ID or argument count")
    record = bytearray([number])
    for operand in operands:
        if isinstance(operand, bytes):
            if len(operand) > MAX_WIDTH:
                raise ValueError("oversize call literal")
            record.extend(b"\0" + uint(len(operand)) + operand)
        elif isinstance(operand, Cursor):
            record.extend(operand.encode())
        else:
            raise ValueError("invalid call argument")
    return record


def call_routine(number, operands=(), *, restore=False):
    return (b"\x5e" if restore else b"\x5c") + _record(number, operands)


def batch(records):
    """Each record uses its declared arity. Only an ID byte can end the batch."""
    payload = b"".join(_record(number, operands) for number, operands in records)
    if not payload:
        raise ValueError("empty batch")
    return b"\x5d" + payload + b"\xff"


class DequeBank:
    """Slots use fixed strides; age zero always names the newest live value."""

    def __init__(self, width, capacity, *, variable, array=False):
        self.width = width
        self.capacity = capacity
        self.variable = variable
        self.stride = width + (2 if variable else 0)
        self.storage = bytearray(self.stride * capacity)
        self.head = 0
        self.count = capacity if array else 0

    def push(self, value, *, overwrite=False, front=False):
        size = len(value)
        if size > self.width or (not self.variable and size != self.width):
            raise ScriptFailure("deque value has wrong width")
        slot = (self.head + self.count) % self.capacity
        if self.count == self.capacity:
            if not overwrite:
                raise ScriptFailure("deque is full")
            self.head = (self.head + 1) % self.capacity
        else:
            self.count += 1
        if front:
            self.head = slot = (self.head - 1) % self.capacity
        self._store(slot * self.stride, value)

    def replace(self, age, value):
        if not 0 <= age < self.count:
            raise ScriptFailure("deque age out of range")
        if len(value) > self.width or (not self.variable and len(value) != self.width):
            raise ScriptFailure("deque value has wrong width")
        self._store(self._offset(age), value)

    def _store(self, offset, value):
        size = len(value)
        if self.variable:
            self.storage[offset:offset + 2] = size.to_bytes(2, "little")
            offset += 2
        self.storage[offset:offset + size] = value

    def _offset(self, age):
        return ((self.head + self.count - 1 - age) % self.capacity) * self.stride

    def peek(self, age):
        if not 0 <= age < self.count:
            raise ScriptFailure("deque age out of range")
        offset, size = self._offset(age), self.width
        if self.variable:
            size = int.from_bytes(self.storage[offset:offset + 2], "little")
            offset += 2
        return bytes(self.storage[offset:offset + size])

    def trim(self, front, back):
        if front > self.count or back > self.count - front:
            raise ScriptFailure("trim exceeds live count")
        self.count -= front + back
        self.head = (self.head + front) % self.capacity if self.count else 0

    def pop(self, *, oldest=False):
        value = self.peek(self.count - 1 if oldest else 0)
        if oldest:
            self.head = (self.head + 1) % self.capacity
        self.count -= 1
        return value
