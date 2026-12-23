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
        used += stride * capacity + 4 * count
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


def read_directory(reader):
    """Validate every body range before the scanner can accept a marker."""
    count, routines, contribution = read_directory_header(reader)
    regions = tuple((reader.routine_uint(), reader.routine_uint()) for _ in range(count))
    cursor_banks = _cursor_banks(regions, ScriptFailure)
    sizes = [reader.routine_uint() for _ in range(routines)]
    if sizes and not sizes[0]:
        raise ScriptFailure("first routine cannot inherit a body")
    bodies = []
    for size in sizes:
        bodies.append(reader.span(size) if size else bodies[-1])
    return ProgramDirectory(contribution, regions, cursor_banks, tuple(bodies), reader.pos)


def deque_program(regions, main, *, routines=(), contribution=None):
    regions, routines = tuple(regions), tuple(routines)
    prefix = bytearray(directory_header(len(regions), len(routines), contribution))
    if routines and not routines[0]:
        raise ValueError("first routine cannot inherit a body")
    _cursor_banks(regions, ValueError)
    for code, capacity in regions:
        prefix.extend(uint(code) + uint(capacity))
    for body in routines:
        prefix.extend(uint(len(body)))
    return bytes(prefix) + b"".join(routines) + main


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


def call_routine(number):
    return bytes([0x5c, number])


def batch(visits, arities, records):
    """Encode routine IDs and operands (literal bytes or Cursor)."""
    arities = bytes(arities)
    if not 1 <= visits <= 256 or len(arities) > 255 or any(a > 15 for a in arities):
        raise ValueError("invalid batch directory")
    payload = bytearray()
    for routine_id, operands in records:
        if not 0 <= routine_id < len(arities) or len(operands) != arities[routine_id]:
            raise ValueError("invalid batch call")
        payload.append(routine_id)
        for operand in operands:
            if isinstance(operand, bytes):
                if len(operand) > MAX_WIDTH:
                    raise ValueError("oversize batch literal")
                payload.extend(b"\0" + uint(len(operand)) + operand)
            elif isinstance(operand, Cursor):
                payload.extend(operand.encode())
            else:
                raise ValueError("invalid batch operand")
    if not payload:
        raise ValueError("empty batch payload")
    return bytes((0x5d, visits - 1)) + uint(len(payload)) + arities + payload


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

    def pop(self, *, oldest=False):
        value = self.peek(self.count - 1 if oldest else 0)
        if oldest:
            self.head = (self.head + 1) % self.capacity
        self.count -= 1
        return value
