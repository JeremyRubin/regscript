"""Experimental register leaf with bounded loops and indexed SHA256 operations."""

from array import array
from dataclasses import dataclass
from enum import IntEnum
from hashlib import sha256

from curves.curve_registry import DEFAULT_DOMAIN, NAMED_DOMAINS
from curves.custom_domain import MAX_WIDTH, decode_domain
from curves.schnorr import check_bip340schnorr
from indexed_hash import IndexedHashError, chain, chainset, merkle_path
from inline_repeat import MAX_BLOCK_WEIGHT, compact_size, read_compact_size
from page_schedule import PAGE_BYTES
from register_alu import decode_alu, reserved_alu
from register_auth import RegisterAuth, TxFields, selected_path, tx_field
from register_deque import (
    BLOCK_COMPUTE_LIMIT, CURSOR_AGE, EXTENDED,
    BankOp, DequeBank, read_directory, read_directory_header,
)
from register_encoding import (
    CHAIN_BYTE_BASE, CHAIN_WITNESS, IV_SELECTOR, PACKED_POLICY_OPERANDS, UNARY_OPS, ZERO_LENGTHS,
    TxField, short_slice,
)
from register_policy import (
    BYTE_ARITY, PolicyOp, TimelockMode, VALUE_ARITY, byte_op, hash_work, multiply_words, pack_word,
    unpack_word, value_op, word, word_value,
)
from register_sha256 import SHA256_IV, stream, tagged_state
from script_vm import ScriptFailure, cast_to_bool, decode_script_num, encode_script_num, tagged_hash
from vector_hash import map_chains, map_hashes
from witness_stream import MAX_PAGES, WitnessStream, WitnessStreamError, read_cost


LEAF_VERSION = 0xD2
STREAM_LEAF_VERSION = 0xD4
PAGE_PRICED_LEAF_VERSION = 0xE2
SCALAR_LEAF_VERSION = 0xE4
MAP_LEAF_VERSION = 0xE6
STACK_LEAF_VERSION = 0xE8
ROUTINE_LEAF_VERSION = 0xF6
DEQUE_LEAF_VERSION = 0xDA
REGISTER_LEAF_VERSIONS = (STACK_LEAF_VERSION, ROUTINE_LEAF_VERSION, DEQUE_LEAF_VERSION)
REGISTER_WORK_ALLOWANCE = 656
REGISTER_WORK_PER_WITNESS_BYTE = 4
TICKS_PER_CU = 4
MAX_IF_DEPTH = 32
MAX_REPEAT_DEPTH = 4
MAX_SEGMENTS = 64
MAX_ITEM = 520
STACK_DEST = 15
INDEXED_BYTE_BASE = 0x40
STACK_ITEMS_BASE = 0x80
TIMELOCK_MODES = {mode.value: mode for mode in TimelockMode}
RESERVED_TIMELOCK_MODES = (0x1e, 0x1f)
CODEPOSITION = 0x40
SIGHASH_REGISTER = 0x10


def register_work_budget(physical):
    return REGISTER_WORK_ALLOWANCE + REGISTER_WORK_PER_WITNESS_BYTE * physical


def register_witness_for_work(work):
    """Smallest serialized witness size funding the supplied work."""
    rate = REGISTER_WORK_PER_WITNESS_BYTE
    return max(0, (work - REGISTER_WORK_ALLOWANCE + rate - 1) // rate)


def indexed_byte(register):
    """Read one byte of a named register at the innermost loop ordinal."""
    if not 0 <= register < STACK_DEST:
        raise ValueError("invalid indexed byte register")
    return INDEXED_BYTE_BASE + register


def stack_items(count):
    """Consume the last count stack results as segments, oldest first."""
    if not 1 <= count <= MAX_SEGMENTS:
        raise ValueError("invalid stack segment count")
    return STACK_ITEMS_BASE + count - 1


def hash_widths(width, size):
    """Pack the counter width (1..8) and digest size (1..32) in one byte."""
    if not 1 <= width <= 8 or not 1 <= size <= 32:
        raise ValueError("invalid indexed hash width")
    return ((width - 1) << 5) | (size - 1)


class Op(IntEnum):
    READ = 0
    HASH = 1
    MAP = 2
    SLICE = 3
    JOIN_BITS = 4
    REPEAT = 5
    JOIN = 6
    PATH = 7
    CHAINS = 8
    DIGITS = 9
    SUM_ABS = 10
    POLICY = 11
    VERIFY_EQUAL = 12
    SIGHASH = 13
    CHAIN = 14
    COLLECT = 15


# Framing for the published leaf. SUCCESS markers, inline literals and
# nested code have separate decoding rules below.
_FIXED_OPERAND_BYTES = {
    Op.READ: 1, Op.SLICE: 4, Op.JOIN_BITS: 4, Op.PATH: 5, Op.DIGITS: 4,
    Op.SUM_ABS: 3, Op.SIGHASH: 1,
}
_VECTOR_PREFIX_BYTES = {Op.HASH: 1, Op.JOIN: 0, Op.CHAIN: 4}
_POLICY_EFFECT_BYTES = {
    **dict.fromkeys((PolicyOp.VERIFY, PolicyOp.TOALT, *TIMELOCK_MODES, *RESERVED_TIMELOCK_MODES), 1),
    PolicyOp.LOADCURVE: 0,  # Inline parameters or a CompactSize identifier.
}
_POLICY_OPERAND_BYTES = {
    **VALUE_ARITY,
    **_POLICY_EFFECT_BYTES,
    **dict.fromkeys((PolicyOp.ARG, PolicyOp.DEPTH, PolicyOp.FROMALT), 0),
    **dict.fromkeys((PolicyOp.MOVE, PolicyOp.PEEK, PolicyOp.TAKE), 1),
    PolicyOp.BIP340SCHNORR: 3,
    PolicyOp.MUL: 3,
    PolicyOp.LOAD32: 0, PolicyOp.LOADCOMPACT: 0, PolicyOp.PACKCOMPACT: 1,
    PolicyOp.UNPACK: 2, PolicyOp.PACK: 2,
}


@dataclass(frozen=True)
class RegisterResult:
    budget_spent: int
    budget_remaining: int
    decoded_positions: int
    hash_calls: int
    hash_compression_blocks: int


def policy_op(op: PolicyOp | TimelockMode, dst: int, *sources: int) -> bytes:
    """Encode the historical stack and routine leaves' policy instructions."""
    if not 0 <= dst <= STACK_DEST:
        raise ValueError("invalid policy destination")
    return bytes([16 * Op.POLICY + dst, op, *sources])


def policy_const(dst: int, value: bytes) -> bytes:
    if len(value) > MAX_ITEM:
        raise ValueError("oversized register constant")
    return policy_op(PolicyOp.CONST, dst) + compact_size(len(value)) + value


def policy_arg(dst: int) -> bytes:
    return policy_op(PolicyOp.ARG, dst)


def timelock(mode: TimelockMode, amount_source: int) -> bytes:
    return policy_op(TimelockMode(mode), 0, amount_source)


def policy_if(condition: int, yes_code: bytes, no_code: bytes = b"") -> bytes:
    return (policy_op(PolicyOp.IF, 0, condition)
            + compact_size(len(yes_code)) + compact_size(len(no_code)) + yes_code + no_code)


def _item_size(item):
    return len(compact_size(len(item))) + len(item)


def _units(length, width):
    return (length + width - 1) // width


def _bits(value, offset, width):
    end = offset + width
    if end > 8 * len(value):
        raise ScriptFailure("bit slice exceeds source")
    after = _units(end, 8)
    data = int.from_bytes(value[offset // 8:after], "big")
    return (data >> (8 * after - end)) & ((1 << width) - 1)


class _Reader:
    def __init__(self, data, start, end, page_reads=None):
        self.data = data
        self.pos = start
        self.end = end
        self.page_reads = page_reads

    def touch(self, offset):
        for tracker in self.page_reads:
            tracker.touch(offset)

    def byte(self):
        if self.pos >= self.end:
            raise ScriptFailure("missing operand")
        if self.page_reads:
            self.touch(self.pos)
        value = self.data[self.pos]
        self.pos += 1
        return value

    def skip(self, n):
        end = self.pos + n
        if end > self.end:
            raise ScriptFailure("truncated register operand or body")
        self.pos = end

    def span(self, n):
        start = self.pos
        self.skip(n)
        return start, self.pos

    def consume(self, n):
        start, end = self.span(n)
        if self.page_reads and n:
            # Only inline fields are read here. Nested code is skipped by
            # span() and gets its own reader on each executed visit.
            self.touch(start)
            for offset in range((start // PAGE_BYTES + 1) * PAGE_BYTES, end, PAGE_BYTES):
                self.touch(offset)
        return start, end

    def take(self, n):
        start, end = self.consume(n)
        return self.data[start:end]

    def size(self):
        if self.page_reads:
            # Execution follows a successful structural scan.
            self.touch(self.pos)
            tag = self.data[self.pos]
            if tag >= 253:
                self.touch(self.pos + (1 << (tag - 252)))
        try:
            value, self.pos = read_compact_size(self.data, self.pos, self.end)
        except ValueError as error:
            raise ScriptFailure(str(error)) from error
        return value

    def routine_uint(self):
        n = 0
        for shift in range(0, 35, 7):
            b = self.byte()
            if shift == 28 and b > 15:
                break
            n |= (b & 127) << shift
            if b < 128:
                if not b and shift:
                    break
                return n
        raise ScriptFailure("invalid routine ULEB128")

    def branches(self):
        yes_size, no_size = self.size(), self.size()
        return self.span(yes_size), self.span(no_size)


def input_allowance(physical, program):
    """Absolute CU for one authenticated RegScript input."""
    if type(physical) is not int or not 0 <= physical <= MAX_BLOCK_WEIGHT:
        raise ScriptFailure("invalid physical witness size")
    if not isinstance(program, bytes) or len(program) > min(MAX_BLOCK_WEIGHT, 16 * physical):
        raise ScriptFailure("invalid decoded register program size")
    _, _, amount = read_directory_header(_Reader(program, 0, len(program)))
    if 164 + physical > MAX_BLOCK_WEIGHT:
        raise ScriptFailure("input exceeds block weight")
    return 164 + physical if amount is None else amount


@dataclass
class _Routine:
    arity: int
    returns: int
    start: int
    end: int
    repeat_depth: int = 0
    if_depth: int = 0


def _cursor_index(selector, banks):
    if not 1 <= selector <= 2 * len(banks):
        raise ScriptFailure("undeclared cursor")
    return (selector - 1) // 2


def _call_records(reader, directory, batched, vm=None):
    """Yield each complete record before reading the next ID or terminator."""
    number = reader.byte()
    if batched and number == 255:
        raise ScriptFailure("empty batch")
    while True:
        if number >= len(directory.routines):
            raise ScriptFailure("undeclared routine")
        if batched and vm is not None:
            vm.debit(1)
            vm.dispatched += 1
        for dest in range(directory.arities[number]):
            source, argument = reader.routine_uint(), reader.routine_uint()
            if source == 0:
                if argument > MAX_ITEM:
                    raise ScriptFailure("oversize call literal")
                if vm is None:
                    reader.skip(argument)
                    continue
                value = reader.take(argument)
            else:
                cursor = _cursor_index(source, directory.cursor_banks)
                if vm is None:
                    continue
                age = vm.cursor_age(cursor, source, argument)
                value = vm.bank(directory.cursor_banks[cursor]).peek(age)
            vm.debit(1 + _units(len(value), 8))
            vm.registers[dest] = value
        yield number
        if not batched:
            return
        number = reader.byte()
        if number == 255:
            return


def _hash_shape(reader):
    """Return digest width (None for UPDATE), state selector, framing and count."""
    field = reader.byte()
    width = (field & 31) + 1
    if field >> 5:
        return width, IV_SELECTOR, False, field >> 5
    code = reader.byte()
    if code > 0xc7:
        raise ScriptFailure("reserved stream count")
    if code == 0 or 8 <= code <= 0xc0:
        return width, IV_SELECTOR, code >= 128, code & 127
    mode = reader.byte()
    state = mode & 127
    if mode & 128:
        if state == IV_SELECTOR:
            raise ScriptFailure("explicit IV in stream finalization")
    elif field:
        raise ScriptFailure("width on stream update")
    else:
        width = None
    count = (code & 7) - 1
    if count == 6:
        count = reader.byte()
        if count < 6:
            raise ScriptFailure("nonminimal stream selector count")
    return width, state, code >= 128, count


def _join_shape(reader):
    code = reader.byte()
    return code & 127, code >= 128


def _equality_source(reader):
    tag = reader.byte()
    if tag < 128:
        return tag
    size = tag - 128
    if tag == 255:
        size = reader.byte()
        if size < 127:
            raise ScriptFailure("nonminimal equality literal")
    return reader.take(size)


def _slice_fields(reader, op=None, *, executing=False):
    if op in (0x16, 0x17):
        fields = int.from_bytes(reader.take(4), "big")
        start, length = divmod(fields, 1024)
        if max(start, length) <= 255:
            raise ScriptFailure("nonminimal program slice")
        return 0x8f if op == 0x16 else 0xcf, start, length, length
    flags = reader.byte()
    if op is None and flags & 15 == 15 and flags not in (0x8f, 0xcf):
        if not executing:
            # Never a PROGRAM access. Check index and length only if executed.
            reader.skip(1)
            return flags, 0, 0, 0
        group = flags >> 4
        src, low = divmod(reader.byte(), 16)
        field = (group & 3) * 16 + low
        if src == 15 or 4 <= group < 8 and not 2 <= field <= 56:
            raise ScriptFailure("invalid short slice")
        if group < 4:
            return 0x30 | src, field, 1, 8
        if group < 8:
            return 0x30 | src, 0, field, 8
        length = field - 15
        byte_units = group >= 13
        return (0xc0 if byte_units else 0x40) | src, 0, length, length if byte_units else _units(length, 8)
    start, length = reader.take(2)
    default = length if flags & 128 else max(1, _units(length, 8))
    if op is None:
        width = (flags >> 4) & 3
        out = 1 << width if width else default
        if width and out == default:
            raise ScriptFailure("nonminimal slice width")
        if executing and short_slice(flags, start, length):
            raise ScriptFailure("nonminimal short slice")
    else:
        out = reader.byte()
        if (flags & 63) < 15 and out in (default, 2, 4, 8):
            raise ScriptFailure("nonminimal register slice")
    return flags, start, length, out


def _scan_memory(reader, dst, op, cursor_banks):
    if dst == STACK_DEST:
        raise ScriptFailure("memory instruction requires a register")
    bank = reader.byte() if op >= 0xa0 else op & 15
    if op < 0x50 or op in (0xa0, 0xa6):
        age = reader.byte()
        if 0xf0 <= age <= 0xf7:
            reader.skip(1)
        elif age == CURSOR_AGE:
            cursor = _cursor_index(reader.routine_uint(), cursor_banks)
            if cursor_banks[cursor] != bank:
                raise ScriptFailure("cursor bound to a different region")
            reader.routine_uint()
        elif age == 0xff:
            reader.routine_uint()


def _scan_packed(reader, directory, routine=None, loops=0, branches=0, event=None):
    if loops > MAX_REPEAT_DEPTH or branches > MAX_IF_DEPTH:
        raise ScriptFailure("control nesting limit")
    if routine is not None:
        routine.repeat_depth = max(routine.repeat_depth, loops)
        routine.if_depth = max(routine.if_depth, branches)
    while reader.pos < reader.end:
        header = reader.byte()
        family, dst = divmod(header, 16)
        if family == 0 or header == 0x52 or 0x56 <= header <= 0x59:
            reader.skip(1)
        elif family == 13:
            tag = reader.byte()
            if tag in (0x37, 0x3f, 0x4f):
                return True
            if 0x46 <= tag <= 0x4c or tag >= 0x5f and tag & 15 == 15:
                reader.skip(1)
        elif family == 1:
            _, _, _, count = _hash_shape(reader)
            reader.skip(count)
        elif family == 2:
            if reader.pos < reader.end and reader.data[reader.pos] == 255:
                return True
            reader.skip(reader.size())
        elif family == 3:
            flags, offset, size, _ = _slice_fields(reader)
            if event and flags in (0x8f, 0xcf):
                event(reader.pos, "program", offset, size, bool(flags & 64))
        elif family == 4:
            reader.skip(3)
        elif header == 0x50:
            count = reader.byte() + 1
            body = _Reader(reader.data, *reader.span(reader.byte()))
            if event:
                event(body.pos, "repeat", body.end, count)
            if _scan_packed(body, directory, routine, loops + 1, branches, event):
                return True
        elif header == 0x53:
            selector = reader.byte()
            yes, no = reader.branches()
            if event:
                event(yes[0], "if", yes[1], no[1], selector)
            for start, end in (yes, no):
                body = _Reader(reader.data, start, end)
                if _scan_packed(body, directory, routine, loops, branches + 1, event):
                    return True
        elif header == 0x54:
            reader.skip(2)
        elif header == 0x55:
            width = reader.byte()
            if width:
                reader.skip(6 * width)
            elif reader.size() > 1:
                return True
        elif header in (0x5c, 0x5d, 0x5e):
            if header == 0x5e and routine is not None:
                raise ScriptFailure("RESTORE inside routine")
            for number in _call_records(reader, directory, header == 0x5d):
                if routine is not None and directory.routines[number][0] >= routine.start:
                    return True
                if event:
                    event(reader.pos, "call", *directory.routines[number])
        elif header == 0x5f:
            if not reader.byte() & 0x80:
                reader.skip(2)
        elif family == 6:
            count, _ = _join_shape(reader)
            reader.skip(count)
        elif family == 14:
            state = reader.byte()
            reader.skip(3)
            reader.skip((state >> 4) & 7 if 0x80 <= state < 0xf0 else reader.byte())
        elif family == 7:
            reader.skip(3 if reader.byte() & 128 else 4)
        elif family == 8:
            # Only whole unassigned groups trigger structural SUCCESS.
            if reserved_alu(reader.byte(), reader.byte()):
                return True
        elif family == 9:
            reader.skip(1 if 0x31 <= reader.byte() >> 1 < 0x40 else 2)
        elif family == 10:
            lhs = reader.byte()
            reader.skip(1)
            if lhs < 128 and ((reader.byte() >> 3) & 15) >= 6:
                return True
        elif family == 11:
            op = reader.byte()
            if op in (0, 0x16, 0x17):
                flags, offset, size, _ = _slice_fields(reader, op)
                if event and op in (0x16, 0x17):
                    event(reader.pos, "program", offset, size, bool(flags & 64))
            elif op == 0x32:
                if dst == STACK_DEST:
                    raise ScriptFailure("PATH TAPBRANCH requires a register")
                reader.skip(3)
            elif 0x40 <= op <= 0xa6:
                _scan_memory(reader, dst, op, directory.cursor_banks)
            elif op in PACKED_POLICY_OPERANDS:
                reader.skip(PACKED_POLICY_OPERANDS[op])
            else:
                return True
        elif header == 0xcf:
            reader.skip(2)
        elif family == 12 and dst != STACK_DEST:
            _equality_source(reader)
        else:
            return True
    return False


def scan_program(code, *, debit=None, event=None):
    """Return directory, routine depth summaries and structural SUCCESS.

    Optional planning events mark the end of each contiguous execution
    read before a jump, loop, branch or PROGRAM access. Discard them on
    structural SUCCESS, which bypasses execution altogether.
    """
    reader = _Reader(code, 0, len(code))
    directory = read_directory(reader, debit=debit)
    routines = []
    for start, end in directory.routines:
        if routines and routines[-1].start == start:
            routines.append(routines[-1])
            continue
        routine = _Routine(0, 0, start, end)
        if _scan_packed(_Reader(code, start, end), directory, routine, event=event):
            return directory, routines, True
        routines.append(routine)
    return directory, routines, _scan_packed(reader, directory, event=event)


def _scan_success(code, start, end, repeat_depth=0, if_depth=0, routine=None):
    """Scan instruction boundaries in wire order without reading VM state."""
    reader = _Reader(code, start, end)
    while reader.pos < reader.end:
        header = reader.byte()
        op = header >> 4
        if op in (0x2, 0x8, 0xf) or 0x51 <= header <= 0x5f or header == 0xcf:
            return True
        if op in _FIXED_OPERAND_BYTES:
            reader.skip(_FIXED_OPERAND_BYTES[op])
        elif op in _VECTOR_PREFIX_BYTES:
            reader.skip(_VECTOR_PREFIX_BYTES[op])
            reader.skip(reader.byte())
        elif op == Op.VERIFY_EQUAL:
            if reader.byte() == 0xff:
                reader.skip(reader.byte())
        elif op == Op.REPEAT:
            if repeat_depth >= MAX_REPEAT_DEPTH:
                raise ScriptFailure("repeat nesting limit exceeded")
            reader.byte()
            body = reader.span(reader.byte())
            if routine is not None:
                routine.repeat_depth = max(routine.repeat_depth, repeat_depth + 1)
            if _scan_success(code, *body, repeat_depth + 1, if_depth, routine):
                return True
        elif op == Op.POLICY:
            kind = reader.byte()
            if header != 0xb0 and (kind == PolicyOp.IF or kind in _POLICY_EFFECT_BYTES):
                return True
            if kind == PolicyOp.LOADCURVE:
                width = reader.byte()
                if width:
                    reader.skip(6 * width)
                elif reader.size() not in NAMED_DOMAINS:
                    return True
            elif kind == PolicyOp.CONST:
                reader.skip(reader.size())
            elif kind == PolicyOp.IF:
                if if_depth >= MAX_IF_DEPTH:
                    raise ScriptFailure("conditional nesting limit exceeded")
                reader.byte()  # Condition selector.
                if routine is not None:
                    routine.if_depth = max(routine.if_depth, if_depth + 1)
                for branch in reader.branches():
                    if _scan_success(code, *branch, repeat_depth, if_depth + 1, routine):
                        return True
            elif kind in _POLICY_OPERAND_BYTES:
                reader.skip(_POLICY_OPERAND_BYTES[kind])
            else:
                return True  # Unassigned policy number is a complete SUCCESS marker.
        else:
            raise ScriptFailure("unknown register instruction")
    return False


class _Machine:
    packed = False
    word_order = "big"  # Archived scalar leaves.

    def __init__(self, args, context, leaf_hash, annex_hash, budget, *, research):
        self.page_reads = None
        if not research:
            self.stream = WitnessStream(args[0])
        elif context.leaf_version == LEAF_VERSION:
            self.stream = None
        else:
            self.stream = WitnessStream.from_pages(args)
        self.args = iter(args)
        self.context = context
        self.auth = RegisterAuth(context, leaf_hash, annex_hash)
        self.registers = [b""] * 16
        self.stack = [] if context.leaf_version in REGISTER_LEAF_VERSIONS else None
        self.research = research
        self.curve_register = DEFAULT_DOMAIN
        self.altstack = []
        self.budget = budget
        if research and context.leaf_version in (
            PAGE_PRICED_LEAF_VERSION, SCALAR_LEAF_VERSION, MAP_LEAF_VERSION, STACK_LEAF_VERSION,
        ):
            # These archived tariffs charged once for each physical page.
            self.debit(len(args))
        self.dispatched = 0
        self.calls = 0
        self.blocks = 0

    def debit(self, units):
        if units > self.budget:
            raise ScriptFailure("register work budget exhausted")
        self.budget -= units

    def next_item(self, size):
        if self.stream is not None:
            if self.context.leaf_version == STREAM_LEAF_VERSION:
                self.debit(read_cost(size))
            return self.stream.read(size)
        value = next(self.args, None)
        if value is None or len(value) != size:
            raise ScriptFailure("missing or wrong-sized witness item")
        return value

    def finish(self):
        if self.stack or self.altstack:
            raise ScriptFailure("unconsumed register stack results")
        if self.stream is not None:
            self.stream.finish()
        elif next(self.args, None) is not None:
            raise ScriptFailure("unconsumed witness")

    def source(self, selector, iteration):
        if self.stack is not None:
            if selector == STACK_DEST:
                raise ScriptFailure("stack destination is not a named register")
            if self.research and INDEXED_BYTE_BASE <= selector < INDEXED_BYTE_BASE + STACK_DEST:
                value = self.registers[selector - INDEXED_BYTE_BASE]
                if iteration is None or iteration >= len(value):
                    raise ScriptFailure("indexed byte outside register or loop")
                self.debit(1)
                return value[iteration:iteration + 1]
        if selector < 16:
            return self.registers[selector]
        if selector < 32:
            return bytes([selector - 16])
        if selector < 48:
            return bytes(selector - 32)
        if selector == 48 and iteration is not None:
            return bytes([iteration])
        raise ScriptFailure("invalid operand selector")

    def raw(self, selector, iteration):
        value = self.source(selector, iteration)
        if not isinstance(value, bytes):
            raise ScriptFailure("expected a byte string")
        return value

    def segments(self, reader, iteration, count=None, *, framed=False):
        if count is None:
            count = reader.byte()
        if count > MAX_SEGMENTS:
            raise ScriptFailure("too many sources")
        self.debit(_units(count, 8))
        parts = []
        for _ in range(count):
            selector = reader.byte()
            from_stack = (self.stack is not None
                          and STACK_ITEMS_BASE <= selector < STACK_ITEMS_BASE + MAX_SEGMENTS)
            if from_stack:
                take = selector - STACK_ITEMS_BASE + 1
            else:
                value = self.source(selector, iteration)
                if isinstance(value, bytes):
                    value = (value,)
                take = len(value)
            expanded = len(parts) + take
            if expanded > MAX_SEGMENTS:
                raise ScriptFailure("too many segments")
            if self.research:
                self.debit(_units(take, 8))
            else:
                # Pay for each eight-segment group as soon as it is needed.
                self.debit(_units(expanded, 8) - _units(len(parts), 8))
            if from_stack:
                parts.extend(self.remove_segments(take))
            else:
                parts.extend(value)
        if framed:
            return [word(len(part)) + part for part in parts]
        return parts

    def remove_segments(self, count):
        if len(self.stack) < count:
            raise ScriptFailure("register stack underflow")
        segments = self.stack[-count:]
        del self.stack[-count:]
        return segments

    def read_hash_widths(self, reader):
        if self.stack is not None:
            packed = reader.byte()
            return (packed >> 5) + 1, (packed & 31) + 1
        return reader.byte(), reader.byte()

    def stack_room(self):
        if len(self.stack) + len(self.altstack) >= 1000:
            raise ScriptFailure("register stack exceeds 1000 items")

    def write(self, dst, result):
        if self.stack is not None and dst == STACK_DEST:
            self.stack_room()
            self.stack.append(result)
        else:
            self.registers[dst] = result

    def numeric_source(self, selector, iteration):
        value = self.raw(selector, iteration)
        return word(int.from_bytes(value, self.word_order), self.word_order) if selector >= 0x10 else value

    def convert_word(self, kind, value, fmt=None):
        if kind == PolicyOp.PACKCOMPACT:
            result = compact_size(word_value(value, self.word_order))
            self.debit(_units(len(result), 8))
        else:
            convert = unpack_word if kind == PolicyOp.UNPACK else pack_word
            result = convert(value, fmt, self.word_order)
            self.debit(_units(max(len(result), len(value)), 8))
        return result

    def policy_value(self, kind, dst, reader, iteration):
        """Effect-only instructions return None; value instructions write dst."""
        def operand():
            return self.raw(reader.byte(), iteration)

        def numeric_operand():
            return self.numeric_source(reader.byte(), iteration)

        if kind == PolicyOp.LOAD32:
            self.debit(1)
            return word(int.from_bytes(self.next_item(4), "little"), self.word_order)
        if kind == PolicyOp.LOADCOMPACT:
            value = self.stream.compact_word()
            self.debit(1 + (value >= 1 << 32))
            return word(value, self.word_order)
        if kind == PolicyOp.PACKCOMPACT:
            return self.convert_word(kind, operand())
        if kind in (PolicyOp.UNPACK, PolicyOp.PACK):
            return self.convert_word(kind, operand(), reader.byte())

        if kind in VALUE_ARITY:
            take = numeric_operand if kind in (PolicyOp.ADD, PolicyOp.SUB, PolicyOp.LT, PolicyOp.NUMEQUAL) else operand
            inputs = [take() for _ in range(VALUE_ARITY[kind])]
            result = value_op(kind, inputs, self.debit)
            calls, blocks = hash_work(kind, len(inputs[0]))
            self.calls += calls
            self.blocks += blocks
            return result
        if kind == PolicyOp.LOADCURVE:
            if dst:
                raise ScriptFailure("curve load requires destination zero")
            begin = reader.pos
            width = reader.byte()
            if width:
                if width > MAX_WIDTH:
                    raise ScriptFailure("invalid curve width")
                reader.consume(6 * width)
                wire = memoryview(reader.data)[begin:reader.pos]
                try:
                    self.curve_register = decode_domain(wire, self.debit)
                except ValueError as error:
                    raise ScriptFailure(str(error)) from error
            else:
                domain = NAMED_DOMAINS.get(reader.size())
                if domain is None:
                    raise ScriptFailure("unassigned curve identifier reached execution")
                self.curve_register = domain
            return None
        if kind == PolicyOp.BIP340SCHNORR:
            fields = [operand() for _ in range(3)]
            return encode_script_num(check_bip340schnorr(self.curve_register, *fields, debit=self.debit))
        if kind == PolicyOp.MUL:
            high_dst = reader.byte()
            if high_dst > STACK_DEST:
                raise ScriptFailure("invalid multiply destination")
            self.debit(1)
            high, low = multiply_words(numeric_operand(), numeric_operand())
            self.write(high_dst, high)
            return low
        if kind == PolicyOp.CONST:
            size = reader.size()
            if size > MAX_ITEM:
                raise ScriptFailure("oversized register constant")
            self.debit(_units(size, 8))
            return reader.take(size)
        if kind == PolicyOp.ARG:
            size = self.stream.argument_size()
            self.debit(_units(size, 8))
            return self.next_item(size) if size else b""
        if kind == PolicyOp.MOVE:
            value = operand()
            self.debit(_units(len(value), 8))
            return value
        if kind == PolicyOp.DEPTH:
            return word(len(self.stack), self.word_order)
        if kind in (PolicyOp.PEEK, PolicyOp.TAKE):
            index = word_value(numeric_operand(), self.word_order)
            if not 0 <= index < len(self.stack):
                raise ScriptFailure("register stack index out of range")
            value = self.stack[-1 - index]
            self.debit(_units(len(value), 8) + (index if kind == PolicyOp.TAKE else 0))
            if kind == PolicyOp.TAKE:
                self.stack.pop(-1 - index)
            return value
        if kind == PolicyOp.FROMALT:
            if not self.altstack:
                raise ScriptFailure("register altstack underflow")
            self.debit(_units(len(self.altstack[-1]), 8))
            return self.altstack.pop()

        if dst:
            raise ScriptFailure("effect-only instruction requires destination zero")
        if kind == PolicyOp.VERIFY:
            value = operand()
            self.debit(_units(len(value), 8))
            if not cast_to_bool(value):
                raise ScriptFailure("register policy verification failed")
        elif kind in TIMELOCK_MODES:
            amount = decode_script_num(operand(), 5)
            if not self.auth.check_timelock(TIMELOCK_MODES[kind], amount):
                raise ScriptFailure("register timelock failed")
        elif kind in RESERVED_TIMELOCK_MODES:
            reader.byte()  # The operand is opaque until the mode is assigned.
        elif kind == PolicyOp.TOALT:
            value = operand()
            self.stack_room()
            self.debit(_units(len(value), 8))
            self.altstack.append(value)
        else:
            raise ScriptFailure("unknown register policy instruction")
        return None

    def index_hash(self, op, reader, iteration):
        kernel = reader.byte() if op == Op.MAP else None
        if op == Op.MAP and kernel not in (Op.CHAIN, Op.HASH):
            raise ScriptFailure("unsupported register map kernel")
        prefix_src, index_src = reader.take(2)
        compact = self.packed and prefix_src >= 128
        if compact:
            prefix_src &= 127
            index_src, node_src = divmod(index_src, 16)
            if node_src == 15:
                node_src = CHAIN_WITNESS
        prefix = self.raw(prefix_src, iteration)
        operand = self.source(index_src, iteration)
        parameter = None if kernel == Op.HASH else reader.byte()
        width, size = self.read_hash_widths(reader)
        if not 1 <= width <= 8 or not 1 <= size <= 32:
            raise ScriptFailure("invalid indexed hash width")
        try:
            if kernel == Op.HASH:
                if not isinstance(operand, tuple):
                    raise ScriptFailure("hash map requires vector input")
                result = map_hashes((prefix,), operand, width, size, debit=self.debit)
            elif not isinstance(operand, bytes):
                raise ScriptFailure("expected a byte string")
            elif op in (Op.CHAINS, Op.MAP):
                if not 1 <= len(operand) <= MAX_SEGMENTS:
                    raise ScriptFailure("invalid number of chain lanes")
                states = tuple(self.next_item(size) for _ in operand)
                operation = map_chains if op == Op.MAP else chainset
                result = operation((prefix,), operand, states, parameter, width, size, debit=self.debit)
            else:
                if not compact:
                    node_src = reader.byte()
                    if self.packed and index_src < 15 and (node_src < 15 or node_src == CHAIN_WITNESS):
                        raise ScriptFailure("nonminimal path")
                if len(operand) > 8:
                    raise ScriptFailure("oversized path index")
                node = self.next_item(size) if node_src == CHAIN_WITNESS else self.raw(node_src, iteration)
                siblings = tuple(self.next_item(size) for _ in range(parameter & 127))
                result = merkle_path(
                    (prefix,), int.from_bytes(operand, "big"), node, siblings, width, size,
                    hash_leaf=bool(parameter & 128), debit=self.debit,
                    declared=self.context.leaf_version == DEQUE_LEAF_VERSION,
                )
        except IndexedHashError as error:
            raise ScriptFailure(str(error)) from error
        self.calls += result.calls
        self.blocks += result.blocks
        return result.values[0] if op == Op.PATH else result.values

    def sighash(self, operand, position, iteration):
        self.debit(25)
        flag = operand & ~CODEPOSITION
        if SIGHASH_REGISTER <= flag < SIGHASH_REGISTER + STACK_DEST:
            source = self.raw(flag - SIGHASH_REGISTER, iteration)
            if len(source) != 1:
                raise ScriptFailure("SIGHASH requires a one-byte hash type")
            flag = source[0]
        return self.auth.digest(flag, position if operand & CODEPOSITION else 0xffffffff)

    def run(self, code, start, end, ordinals=(), if_depth=0):
        iteration = ordinals[-1] if ordinals else None
        r = _Reader(code, start, end, self.page_reads)
        while r.pos < r.end:
            self.debit(1)
            self.dispatched += 1
            position = r.pos
            op, dst = divmod(r.byte(), 16)
            if self.packed and op == 5 and dst:
                self.control(0x50 + dst, r, ordinals, if_depth)
                continue
            if self.packed and op in (1, 2, 3, 8, 9, 10, 11, 12):
                result = self.packed_value(op, dst, r, iteration)
                if result is None:
                    continue
            elif op == Op.READ:
                result = self.next_item(r.byte())
            elif op == Op.SIGHASH:
                result = (self.unary(r, position, iteration) if self.packed else
                          self.sighash(r.byte(), position, iteration))
            elif op == Op.POLICY and self.stack is not None:
                kind = r.byte()
                if kind == PolicyOp.IF:
                    if dst or if_depth >= MAX_IF_DEPTH:
                        raise ScriptFailure("invalid register conditional")
                    condition = self.raw(r.byte(), iteration)
                    if condition not in (b"", b"\x01"):
                        raise ScriptFailure("noncanonical register conditional")
                    yes, no = r.branches()
                    branch = yes if condition else no
                    self.run(code, *branch, ordinals, if_depth + 1)
                    continue
                result = self.policy_value(kind, dst, r, iteration)
                if result is None:
                    continue
            elif op == Op.HASH:
                out = r.byte()
                parts = self.segments(r, iteration)
                size = sum(map(len, parts))
                if not 1 <= out <= 32 or size > 1024:
                    raise ScriptFailure("hash bounds exceeded")
                blocks = _units(size + 9, 64)
                self.debit(blocks + _units(len(parts), 8))
                result = sha256(b"".join(parts)).digest()[:out]
                self.calls += 1
                self.blocks += blocks
            elif op == Op.SLICE:
                flags = r.byte()
                value = self.raw(flags & 63, iteration)
                start, length, out = r.byte(), r.byte(), r.byte()
                if flags & 64:
                    if iteration is None:
                        raise ScriptFailure("indexed slice outside loop")
                    start += iteration * length
                unit = 8 if flags & 128 else 1
                if not 1 <= out <= MAX_ITEM or length * unit > 8 * out:
                    raise ScriptFailure("invalid slice width")
                self.debit(_units(out, 8))
                result = _bits(value, start * unit, length * unit).to_bytes(out, "big")
            elif op == Op.JOIN_BITS:
                a, b, shift = r.take(3)
                if self.packed:
                    out = 1 + ((a >> 7) | (b >> 7) << 1 | (shift >> 7) << 2)
                    a, b, shift = a & 127, b & 127, shift & 127
                else:
                    out = r.byte()
                high = self.raw(a, iteration)
                low = self.raw(b, iteration)
                if len(high) > 8 or len(low) > 8 or not 1 <= out <= 8 or shift > 64:
                    raise ScriptFailure("bit join exceeds bounds")
                low_int = int.from_bytes(low, "big")
                value = (int.from_bytes(high, "big") << shift) | low_int
                if low_int.bit_length() > shift or value.bit_length() > 8 * out:
                    raise ScriptFailure("bit join overflows")
                result = value.to_bytes(out, "big")
            elif op == Op.REPEAT:
                count, length = r.byte() + 1, r.byte()
                if dst or len(ordinals) >= MAX_REPEAT_DEPTH or not length:
                    raise ScriptFailure("invalid repeat")
                self.debit(_units(length, 8))
                body = r.span(length)
                for i in range(count):
                    self.run(code, *body, (*ordinals, i), if_depth)
                continue
            elif op == Op.JOIN:
                count, framed = _join_shape(r) if self.packed else (r.byte(), False)
                if self.packed and not framed and count == 1 and r.data[r.pos] < STACK_ITEMS_BASE:
                    result = self.raw(r.byte(), iteration)
                else:
                    parts = self.segments(r, iteration, count, framed=framed)
                    size = sum(map(len, parts))
                    if size > MAX_ITEM:
                        raise ScriptFailure("joined string exceeds 520 bytes")
                    self.debit(_units(size, 8))
                    result = b"".join(parts)
            elif op in (Op.CHAINS, Op.PATH, Op.MAP):
                if op == Op.CHAINS and self.context.leaf_version in (
                    SCALAR_LEAF_VERSION, MAP_LEAF_VERSION, *REGISTER_LEAF_VERSIONS,
                ):
                    raise ScriptFailure("batched chains unavailable in this leaf")
                if op == Op.MAP and self.context.leaf_version != MAP_LEAF_VERSION:
                    raise ScriptFailure("map unavailable in this leaf")
                result = self.index_hash(op, r, iteration)
            elif op == Op.CHAIN and self.context.leaf_version in (
                SCALAR_LEAF_VERSION, MAP_LEAF_VERSION, *REGISTER_LEAF_VERSIONS,
            ):
                state_src, start_src, chain_end = r.take(3)
                width, size = self.read_hash_widths(r)
                count = None
                if self.packed:
                    if 0x80 <= state_src < 0xf0:
                        count = (state_src >> 4) & 7
                        state_src &= 15
                        if state_src == 15:
                            state_src = CHAIN_WITNESS
                    else:
                        count = r.byte()
                        if count <= 6 and (state_src < 15 or state_src == CHAIN_WITNESS):
                            raise ScriptFailure("nonminimal chain")
                state = (self.next_item(size) if self.packed and state_src == CHAIN_WITNESS
                         else self.raw(state_src, iteration))
                if self.packed and CHAIN_BYTE_BASE <= start_src < CHAIN_BYTE_BASE + STACK_DEST:
                    digits = self.registers[start_src - CHAIN_BYTE_BASE]
                    if iteration is None or iteration >= len(digits):
                        raise ScriptFailure("indexed chain start outside register or loop")
                    start = digits[iteration]
                else:
                    value = self.raw(start_src, iteration)
                    if len(value) > 8:
                        raise ScriptFailure("oversized chain start")
                    start = int.from_bytes(value, "big")
                prefix = self.segments(r, iteration, count)
                try:
                    hashed = chain(prefix, state, start, chain_end,
                                   width, size, debit=self.debit,
                                   prepared_prefix=(self.context.leaf_version in REGISTER_LEAF_VERSIONS
                                                    and not self.research),
                                   declared=self.context.leaf_version == DEQUE_LEAF_VERSION)
                except IndexedHashError as error:
                    raise ScriptFailure(str(error)) from error
                self.calls += hashed.calls
                self.blocks += hashed.blocks
                result = hashed.values[0]
            elif op == Op.COLLECT and self.context.leaf_version == SCALAR_LEAF_VERSION:
                if iteration is None or iteration >= MAX_SEGMENTS:
                    raise ScriptFailure("collect requires a bounded loop ordinal")
                item = self.raw(r.byte(), iteration)
                items = () if iteration == 0 else self.registers[dst]
                if not isinstance(items, tuple) or len(items) != iteration:
                    raise ScriptFailure("collection length differs from loop ordinal")
                self.debit(_units(iteration + 1, 8))
                # Copy bounded references to immutable byte strings.
                if sum(map(len, items)) + len(item) > 2048:
                    raise ScriptFailure("register vector exceeds 2048 bytes")
                result = (*items, item)
            elif op == Op.DIGITS:
                value = self.raw(r.byte(), iteration)
                offset, width, count = r.byte(), r.byte(), r.byte()
                if not 1 <= width <= 8 or not 1 <= count <= MAX_SEGMENTS:
                    raise ScriptFailure("invalid digit count or width")
                self.debit(count)
                result = bytes(_bits(value, offset + i * width, width) for i in range(count))
            elif op == Op.SUM_ABS:
                value = self.raw(r.byte(), iteration)
                pivot, width = r.byte(), r.byte()
                if len(value) > MAX_SEGMENTS or not 1 <= width <= 8:
                    raise ScriptFailure("invalid unsigned sum")
                self.debit(len(value))
                total = sum(abs(pivot - x) for x in value)
                if total.bit_length() > width * 8:
                    raise ScriptFailure("unsigned sum overflows")
                result = total.to_bytes(width, "big")
            elif op == Op.VERIFY_EQUAL:
                lhs = self.raw(dst, iteration)
                source = r.byte()
                rhs = r.take(r.byte()) if source == 255 else self.raw(source, iteration)
                self.debit(_units(max(len(lhs), len(rhs)), 8))
                if lhs != rhs:
                    raise ScriptFailure("register equality failed")
                continue
            else:
                raise ScriptFailure("unknown register instruction")
            self.write(dst, result)


class _BankOperations(_Machine):
    def run_routine(self, code, number, ordinals, if_depth):
        routine = self.routines[number]
        if (routine.repeat_depth + len(ordinals) > MAX_REPEAT_DEPTH
                or routine.if_depth + if_depth > MAX_IF_DEPTH):
            raise ScriptFailure("deque routine call exceeds nesting limit")
        self.run(code, routine.start, routine.end, ordinals, if_depth)

    def bank(self, number):
        if number >= len(self.banks):
            raise ScriptFailure("undeclared deque bank")
        return self.banks[number]

    def source(self, selector, iteration):
        if not 0x40 <= selector < 0x80:
            return super().source(selector, iteration)
        value = self.inline_source(selector, iteration)
        self.debit(_units(len(value), 8))
        return value

    def inline_source(self, selector, iteration):
        number, mode = divmod(selector - 0x40, 8)
        bank = self.bank(number)
        if mode < 6:
            age = mode
        elif iteration is None:
            raise ScriptFailure("indexed deque source outside repeat")
        else:
            age = iteration if mode == 6 else bank.count - 1 - iteration
        return bank.peek(age)

    def numeric_source(self, selector, iteration):
        if 0x40 <= selector < 0x80:
            value = self.source(selector, iteration)
            if len(value) != 8:
                raise ScriptFailure("expected an eight-byte word")
            return value
        return super().numeric_source(selector, iteration)

    def age(self, reader, iteration):
        mode = reader.byte()
        if mode < 0x40:
            return mode
        if self.packed and 0xf0 <= mode <= 0xf7:
            return 64 + mode - 0xf0 + 8 * reader.byte()
        if self.packed and mode == CURSOR_AGE:
            selector = reader.routine_uint()
            cursor = _cursor_index(selector, self.directory.cursor_banks)
            return self.cursor_age(cursor, selector, reader.routine_uint())
        if mode == 0xff:
            return reader.routine_uint()
        if 0xc0 <= mode < 0xcf:
            return word_value(self.registers[mode - 0xc0], self.word_order)
        if iteration is None:
            raise ScriptFailure("indexed deque age outside repeat")
        if mode < 0x80:
            return mode - 0x40 + iteration
        if mode < 0xc0:
            return mode - 0x80 - iteration
        if 0xd0 <= mode < 0xf0:
            return mode - 0xd0 + 2 * iteration
        raise ScriptFailure("invalid deque age")

    def write(self, dst, result):
        if dst == STACK_DEST:
            self.bank(0).push(result)
        else:
            self.registers[dst] = result

    def remove_segments(self, count):
        bank = self.bank(0)
        if count > bank.count:
            raise ScriptFailure("deque group underflow")
        values = [bank.peek(age) for age in reversed(range(count))]
        bank.count -= count
        return values

    def policy_value(self, kind, dst, reader, iteration):
        if BankOp.READ <= kind <= BankOp.BWRITE:
            if kind >= EXTENDED:
                number = reader.byte()
                if kind != BankOp.BWRITE:
                    kind = BankOp.READ + 16 * (kind - EXTENDED)
            else:
                number = kind & 15
                kind &= 0xf0
            bank = self.bank(number)
            if kind == BankOp.BWRITE:
                age = self.age(reader, iteration)
                value = self.registers[dst]
                self.debit(_units(len(value), 8))
                bank.replace(age, value)
                return None
            if kind == BankOp.COUNT:
                return word(bank.count, self.word_order)
            if kind in (BankOp.WRITE, BankOp.PUSH):
                value = self.registers[dst]
                self.debit(_units(len(value), 8))
                bank.push(value, overwrite=kind == BankOp.WRITE)
                return None
            if kind == BankOp.READ:
                value = bank.peek(self.age(reader, iteration))
            else:
                value = bank.pop(oldest=kind == BankOp.POPFRONT)
            self.debit(_units(len(value), 8))
            return value

        return super().policy_value(kind, dst, reader, iteration)


_ZERO_STRINGS = tuple(map(bytes, ZERO_LENGTHS))
_SPECIAL_DIGESTS = tuple(sha256(tag).digest() for tag in (
    b"TapLeaf", b"TapBranch", b"TapSighash", b"TapTweak", b"BIP0340/challenge",
    b"RegisterScript/BIP340SCHNORR/expand",
))
_SPECIAL_STRINGS = {
    **dict(enumerate(_SPECIAL_DIGESTS)),
    6: b"\x00\x1eBitcoin/P2MR/SLH-DSA-SHA2-128s",
    16: SHA256_IV,
    **{17 + i: tagged_state(digest) for i, digest in enumerate(_SPECIAL_DIGESTS)},
}


def _reduce_bytes(left, right, mode, width):
    if len(left) != len(right):
        raise ScriptFailure("unequal reduction input lengths")
    pairs = zip(left, right)
    if mode == 0:
        result = sum(abs(x - y) for x, y in pairs)
    elif mode == 1:
        result = sum(x != y for x, y in pairs)
    elif mode == 2:
        result = sum((x - y) ** 2 for x, y in pairs)
    elif mode == 3:
        result = max((abs(x - y) for x, y in pairs), default=0)
    elif mode == 4:
        result = sum(x * y for x, y in pairs)
    elif mode == 5:
        result = sum((x ^ y).bit_count() for x, y in pairs)
    else:
        raise ScriptFailure("unassigned reduction reached execution")
    if result.bit_length() > 8 * width:
        raise ScriptFailure("reduction result overflows")
    return result.to_bytes(width, "little")


class PackedMachine(_BankOperations):
    packed = True
    word_order = "little"

    def execute(self, code, *, tx_inputs=()):
        self.tx_fields = TxFields.for_inputs(self.context, tx_inputs)
        self.debit(_units(len(code), 8))
        self.directory, self.routines, success = scan_program(code, debit=self.debit)
        if success:
            return
        self.banks = self.directory.allocate()
        self.ages = array("I", [0]) * len(self.directory.cursor_banks)
        self.run(code, self.directory.main_start, len(code))
        self.finish()

    def cursor_age(self, cursor, selector, argument):
        age = argument
        if selector & 1:
            age = self.ages[cursor] + ((argument >> 1) ^ -(argument & 1))
        if not 0 <= age < self.bank(self.directory.cursor_banks[cursor]).count:
            raise ScriptFailure("cursor age out of range")
        self.ages[cursor] = age
        return age

    def source(self, selector, iteration):
        if 0x20 <= selector < 0x30:
            return _ZERO_STRINGS[selector - 0x20]
        if 0x40 <= selector < 0x80:
            return self.inline_source(selector, iteration)
        return super().source(selector, iteration)

    def number(self, selector, iteration):
        return word_value(self.numeric_source(selector, iteration))

    def slice_value(self, reader, iteration, op=None):
        flags, start, length, out = _slice_fields(reader, op, executing=True)
        if flags & 64:
            if iteration is None:
                raise ScriptFailure("indexed slice outside loop")
            start += iteration * length
        if not 1 <= out <= MAX_ITEM:
            raise ScriptFailure("invalid slice width")
        self.debit(_units(out, 8))
        if op in (0x16, 0x17) or (op is None and flags in (0x8f, 0xcf)):
            return _Reader(reader.data, start, len(reader.data), reader.page_reads).take(length)
        value = self.raw(flags & (63 if op == 0 else 15), iteration)
        unit = 8 if flags & 128 else 1
        if length * unit > 8 * out:
            raise ScriptFailure("slice width too small")
        return _bits(value, start * unit, length * unit).to_bytes(out, "big")

    def alu_value(self, kind, lhs, rhs, iteration):
        if kind in (PolicyOp.ADD, PolicyOp.SUB, PolicyOp.NUMEQUAL, PolicyOp.LT):
            a, b = self.number(lhs, iteration), self.number(rhs, iteration)
            if kind == PolicyOp.ADD:
                return word(a + b)
            if kind == PolicyOp.SUB:
                return word(a - b)
            return word(a == b if kind == PolicyOp.NUMEQUAL else a < b)
        a, b = self.raw(lhs, iteration), self.raw(rhs, iteration)
        if kind in BYTE_ARITY:
            return byte_op(kind, (a, b))
        if kind == PolicyOp.EQUAL:
            self.debit(_units(max(len(a), len(b)), 8))
            return word(a == b)
        return word((any(a) and any(b)) if kind == PolicyOp.BOOLAND else (any(a) or any(b)))

    def unary(self, reader, position, iteration):
        mode, src = divmod(reader.byte(), 16)
        if mode <= 2:
            if mode == 0:
                if src in (4, 12):
                    raise ScriptFailure("invalid hash type")
                operand = src & 3 | (src & 4) << 5 | (src & 8) << 3
            else:
                if src == STACK_DEST:
                    raise ScriptFailure("invalid hash type register")
                operand = SIGHASH_REGISTER + src | (CODEPOSITION if mode == 2 else 0)
            return self.sighash(operand, position, iteration)
        if mode == 3:
            if src < 8:
                self.debit(4)
            return _SPECIAL_STRINGS[src if src < 8 else src + 8]
        if mode == 4:
            field = TxField(src)
            index = self.number(reader.byte(), iteration) if field.indexed else None
            value = tx_field(self.context, self.tx_fields, field, index)
            if len(value) > MAX_ITEM:
                raise ScriptFailure("TXGET result exceeds 520 bytes")
            return value
        if src == 15:
            src = reader.byte()
            if src < 15:
                raise ScriptFailure("nonminimal unary register")
        if mode == 14 and src == 15:
            return word(len(reader.data))
        value = self.raw(src, iteration)
        if mode < 11:
            return self.convert_word(PolicyOp.PACK if mode < 8 else PolicyOp.UNPACK,
                                     value, (mode - 5) % 3)
        kind = UNARY_OPS[mode - 11]
        if kind == PolicyOp.PACKCOMPACT:
            return self.convert_word(kind, value)
        if kind in (PolicyOp.INVERT, PolicyOp.BYTEREV):
            return byte_op(kind, (value,))
        if kind == PolicyOp.SIZE:
            return word(len(value))
        return word(not any(value))

    def schnorr_verify(self, dst, inputs, iteration):
        fields = [self.raw(src, iteration) for src in inputs]
        valid = check_bip340schnorr(self.curve_register, *fields, debit=self.debit)
        expected = self.registers[dst] if dst < 14 else word(dst - 14)
        if expected != word(valid):
            raise ScriptFailure("Schnorr verification failed")

    def policy_value(self, kind, dst, reader, iteration):
        def number():
            return self.number(reader.byte(), iteration)

        if kind in (0, 0x16, 0x17):
            return self.slice_value(reader, iteration, kind)
        if kind == 12 or 0xb0 <= kind <= 0xbf:
            high = reader.byte() if kind == 12 else kind & 15
            if high > 15:
                raise ScriptFailure("invalid high destination")
            self.debit(2 if kind == 12 else 1)
            total = number() * number()
            if kind == 12:
                total += number() + number()
            self.write(high, word(total >> 64))
            return word(total)
        if kind == 0x24:
            inputs = reader.take(3)
            if max(inputs) < 15:
                raise ScriptFailure("nonminimal Schnorr operands")
            self.schnorr_verify(dst, inputs, iteration)
            return None
        if kind == 0x32:
            node = self.raw(reader.byte(), iteration)
            bank = self.bank(reader.byte())
            depth = number()
            if len(node) != 32 or bank.width != 32 or bank.variable:
                raise ScriptFailure("PATH TAPBRANCH requires a 32-byte node and fixed u256 bank")
            if depth > min(128, bank.count):
                raise ScriptFailure("invalid TapBranch depth")
            self.debit(1 + _units(2 + depth, 8) + 4 * depth)
            for level in range(depth):
                sibling = bank.peek(bank.count - 1 - level)
                node = tagged_hash(b"TapBranch", min(node, sibling) + max(node, sibling))
            bank.trim(depth, 0)
            self.calls += depth
            self.blocks += 3 * depth
            return node
        if kind == 0xa2:
            region = reader.byte()
            if region >= 128:
                raise ScriptFailure("invalid push region")
            value = self.registers[dst]
            self.debit(_units(len(value), 8))
            self.bank(region & 63).push(value, front=bool(region & 64))
            return None
        return super().policy_value(kind, dst, reader, iteration)

    def control(self, header, r, ordinals, if_depth):
        iteration = ordinals[-1] if ordinals else None
        if header == 0x52:
            value = self.raw(r.byte(), iteration)
            if not any(value):
                raise ScriptFailure("verification failed")
        elif header == 0x53:
            condition = self.number(r.byte(), iteration)
            yes, no = r.branches()
            self.run(r.data, *(yes if condition else no), ordinals, if_depth + 1)
        elif header == 0x54:
            x, y = r.take(2)
            self.schnorr_verify(x >> 4, (x & 15, y >> 4, y & 15), iteration)
        elif header == 0x55:
            super().policy_value(PolicyOp.LOADCURVE, 0, r, iteration)
        elif 0x56 <= header <= 0x59:
            mode = tuple(TimelockMode)[header - 0x56]
            super().policy_value(mode, 0, r, iteration)
        elif header in (0x5c, 0x5d, 0x5e):
            # Arguments are writes in the callee's frame. Only main can save one.
            saved = self.registers.copy() if header == 0x5e else None
            for number in _call_records(r, self.directory, header == 0x5d, self):
                self.run_routine(r.data, number, ordinals, if_depth)
                if saved is not None:
                    mask = self.directory.returns[number]
                    for i in range(STACK_DEST):
                        if not (mask >> i) & 1:
                            self.registers[i] = saved[i]
        elif header == 0x5f:
            region = r.byte()
            if region & 0x40:
                raise ScriptFailure("reserved trim flag")
            bank = self.bank(region & 0x3f)
            if region & 0x80:
                bank.trim(0, bank.count)
            else:
                bank.trim(self.number(r.byte(), iteration), self.number(r.byte(), iteration))
        else:
            raise ScriptFailure("unassigned control reached execution")

    def packed_value(self, op, dst, r, iteration):
        if op == 1:
            width, source, framed, count = _hash_shape(r)
            state = SHA256_IV if source == IV_SELECTOR else self.raw(source, iteration)
            parts = self.segments(r, iteration, count, framed=framed)
            if source == IV_SELECTOR and width is not None:
                size = sum(map(len, parts))
                blocks = _units(size + 9, 64)
                self.debit(blocks + _units(len(parts), 8))
                result = sha256(b"".join(parts)).digest()
            else:
                result, blocks = stream(state, parts, width is not None, self.debit)
            self.calls += 1
            self.blocks += blocks
            return result[:width]
        if op == 2:
            return super().policy_value(PolicyOp.CONST, dst, r, iteration)
        if op == 3:
            return self.slice_value(r, iteration)
        if op == 8:
            try:
                inputs = decode_alu(r.byte(), r.byte())
            except ValueError as error:
                raise ScriptFailure(str(error)) from error
            if inputs is None:
                raise ScriptFailure("unassigned ALU group reached execution")
            return self.alu_value(*inputs, iteration)
        if op == 9:
            fields = int.from_bytes(r.take(2), "big")
            src = fields >> 9
            if 0x31 <= src < 0x40:
                src, offset = src - 0x31, 0
            else:
                offset = r.byte()
                if src < 15 and offset == 0:
                    raise ScriptFailure("nonminimal digit offset")
            value = self.raw(src, iteration)
            width, count = (fields & 7) + 1, ((fields >> 3) & 63) + 1
            self.debit(count)
            return bytes(_bits(value, offset + i * width, width) for i in range(count))
        if op == 10:
            lhs, rhs = r.take(2)
            left = self.raw(lhs & 127, iteration)
            if lhs & 128:
                rhs, flags = divmod(rhs, 8)
            else:
                flags = r.byte()
                if flags < 8 and rhs < 32:
                    raise ScriptFailure("nonminimal broadcast reduction")
            right = self.raw(rhs, iteration) if flags & 128 else bytes([rhs]) * len(left)
            return _reduce_bytes(left, right, (flags >> 3) & 15, (flags & 7) + 1)
        if op == 11:
            return self.policy_value(r.byte(), dst, r, iteration)
        if op == 12 and dst == STACK_DEST:
            bank = self.bank(r.byte())
            if bank.width != 32 or bank.variable or bank.capacity < 128:
                raise ScriptFailure("LOADPATH requires at least 128 fixed u256 slots")
            index = self.number(r.byte(), iteration)
            path = selected_path(self.tx_fields.inputs, index).siblings
            self.debit(_units(len(path), 8))
            # Publish only the freshly copied prefix, regardless of the old head.
            bank.storage[:len(path)] = path
            bank.head = 0
            bank.count = len(path) // 32
            return None
        if op == 12:
            source = _equality_source(r)
            rhs = source if isinstance(source, bytes) else self.raw(source, iteration)
            lhs = self.registers[dst]
            self.debit(_units(max(len(lhs), len(rhs)), 8))
            if lhs != rhs:
                raise ScriptFailure("register equality failed")
            return None
        raise ScriptFailure("unknown packed operation")


def _run_routines(vm, program, physical):
    reader = _Reader(program, 0, len(program))
    count = reader.routine_uint()
    if not 1 <= count <= 255:
        raise ScriptFailure("invalid routine table size")
    routines = []
    for _ in range(count):
        vm.debit(1)
        arity, returns = reader.byte(), reader.byte()
        start, end = reader.span(reader.routine_uint())
        routine = _Routine(arity, returns, start, end)
        if (start == end or arity + returns > STACK_DEST
                or _scan_success(program, start, end, routine=routine)):
            raise ScriptFailure("invalid routine definition")
        routines.append(routine)

    reset_work = _units(4 * sum(routine.arity for routine in routines), 8)
    vm.debit(reset_work)
    previous = {}
    tape = []
    used = 0
    capacity = min(MAX_BLOCK_WEIGHT, 16 * physical)
    visits = ordinal = 0

    def earlier(distance):
        if not 1 <= distance <= len(tape):
            raise ScriptFailure("reference outside routine result tape")
        return tape[-distance]

    def append(value):
        nonlocal used
        used += 4 + len(value)
        if used > capacity:
            raise ScriptFailure("routine result tape exhausted")
        vm.debit(_units(len(value), 8))
        tape.append(value)

    while reader.pos < reader.end:
        vm.debit(1)
        token = reader.routine_uint()
        if token == 0:
            if visits:
                raise ScriptFailure("nested schedule loop")
            visits = reader.routine_uint()
            if not 1 <= visits <= 256 or reader.pos == reader.end:
                raise ScriptFailure("invalid schedule loop")
            loop_start = reader.pos
            prefix_count, prefix_used = len(tape), used
        elif token == 1:
            if not visits:
                raise ScriptFailure("selection outside schedule loop")
            vm.debit(visits)
            for i in range(visits):
                candidate = earlier(reader.routine_uint())
                if i == ordinal:
                    selected = candidate
            append(selected)
        else:
            if token - 2 >= len(routines):
                raise ScriptFailure("undefined routine")
            routine = routines[token - 2]
            ordinals = (ordinal,) if visits else ()
            if len(ordinals) + routine.repeat_depth > MAX_REPEAT_DEPTH:
                raise ScriptFailure("routine call exceeds repeat depth")
            for i in range(routine.arity):
                selector = reader.routine_uint()
                if selector == 0:
                    size = reader.routine_uint()
                    if size > MAX_ITEM:
                        raise ScriptFailure("oversize routine literal")
                    value = reader.take(size)
                else:
                    key = (token, i)
                    delta = selector // 2 if selector & 1 else -(selector // 2)
                    distance = previous.get(key, 0) + delta
                    value = earlier(distance)
                    previous[key] = distance
                vm.debit(_units(len(value), 8))
                vm.registers[i] = value
            vm.run(program, routine.start, routine.end, ordinals)
            for value in vm.registers[routine.arity:routine.arity + routine.returns]:
                append(value)
        if visits and reader.pos == reader.end and ordinal + 1 < visits:
            ordinal += 1
            del tape[prefix_count:]
            used = prefix_used
            reader.pos = loop_start
        if visits and reader.pos == loop_start:
            previous.clear()
            vm.debit(reset_work)


def execute_register(program, initial_stack, control_block, *, sighash_context, annex=None, research=False,
                     compute_ticks=None, physical_program_bytes=None, schedule=None, plan=None,
                     tx_inputs=None):
    """Run a single-input spend or one input of an admitted transaction.

    For an admitted input compute_ticks is its own allowance in ticks.
    Low-level meter tests may supply an exact step limit. External transport
    must validate the transmitted item before substituting its decoded bytes
    and supplying the original payload length and authenticated schedule.
    A relay can record page requirements in plan during this same execution.
    A multi-input host supplies a shared TxFields view or authenticated
    tx_inputs in transaction order, including the current selected path.
    Omitting tx_inputs describes a single-input transaction.
    Any failure rejects the transaction.
    """
    c = control_block
    version = sighash_context.leaf_version
    if version in (ROUTINE_LEAF_VERSION, DEQUE_LEAF_VERSION) and research:
        raise ScriptFailure("this leaf requires the current witness format")
    if version not in REGISTER_LEAF_VERSIONS and not (research and version in (
        LEAF_VERSION, STREAM_LEAF_VERSION, PAGE_PRICED_LEAF_VERSION, SCALAR_LEAF_VERSION, MAP_LEAF_VERSION,
    )):
        raise ScriptFailure("invalid register leaf version")
    if (sighash_context.annex != annex
            or (annex is not None and not annex.startswith(b"\x50"))):
        raise ScriptFailure("register leaf context mismatch")
    if research:
        if len(initial_stack) > MAX_PAGES or any(len(item) > MAX_ITEM for item in initial_stack):
            raise ScriptFailure("register leaf exceeds historical witness argument limit")
    elif len(initial_stack) != 1:
        raise ScriptFailure("register witness requires exactly one stream item")
    if compute_ticks is not None and (version != DEQUE_LEAF_VERSION or type(compute_ticks) is not int
                                       or not 0 <= compute_ticks <= BLOCK_COMPUTE_LIMIT * TICKS_PER_CU):
        raise ScriptFailure("invalid input compute balance")
    if physical_program_bytes is None:
        physical_program_bytes = len(program)
    elif compute_ticks is None or type(physical_program_bytes) is not int:
        raise ScriptFailure("transmitted program length requires an admitted input")
    if not 0 <= physical_program_bytes <= MAX_BLOCK_WEIGHT:
        raise ScriptFailure("oversize transmitted program")
    physical = len(compact_size(len(initial_stack) + 2 + (annex is not None)))
    physical += sum(map(_item_size, initial_stack)) + _item_size(c)
    physical += len(compact_size(physical_program_bytes)) + physical_program_bytes
    if annex is not None:
        physical += _item_size(annex)
    if physical > MAX_BLOCK_WEIGHT or len(program) > min(MAX_BLOCK_WEIGHT, 16 * physical):
        raise ScriptFailure("register witness exceeds block weight")
    leaf_hash = sighash_context.authenticate_leaf(program, c)
    annex_hash = None if annex is None else sha256(compact_size(len(annex)) + annex).digest()
    if version == DEQUE_LEAF_VERSION:
        budget = (TICKS_PER_CU * input_allowance(physical, program)
                  if compute_ticks is None else compute_ticks)
    else:
        budget = physical + 50 if research else register_work_budget(physical)
    try:
        machine_type = PackedMachine if version == DEQUE_LEAF_VERSION else _Machine
        machine = machine_type(initial_stack, sighash_context, leaf_hash, annex_hash, budget, research=research)
        if version == DEQUE_LEAF_VERSION:
            machine.page_reads = tuple(t for t in (schedule, plan) if t is not None)
            fields = TxFields.authenticated(sighash_context, leaf_hash, c, tx_inputs)
            machine.execute(program, tx_inputs=fields)
        elif version == ROUTINE_LEAF_VERSION:
            _run_routines(machine, program, physical)
            machine.finish()
        elif research or not _scan_success(program, 0, len(program)):
            machine.run(program, 0, len(program))
            machine.finish()
    except WitnessStreamError as error:
        raise ScriptFailure(str(error)) from error
    return RegisterResult(budget - machine.budget, machine.budget, machine.dispatched,
                          machine.calls, machine.blocks)
