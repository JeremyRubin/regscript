"""Independent instruction blocks for the private streaming leaf study."""
from compressed_vm import pack, unpack
from inline_repeat import MAX_BLOCK_WEIGHT
from script_vm import ScriptFailure


TWO_PASS_LEAF = 0xF0
ONE_PASS_LEAF = 0xF2
STREAM_LEAVES = (TWO_PASS_LEAF, ONE_PASS_LEAF)
STREAM_WORK_RATE = 5
MAX_BLOCK_BYTES = 512 * 1024
RAW_BLOCK = 1 << 31


def pack_blocks(program, ends, block_bytes, *, raw_loops=False):
    """Group whole top-level instructions into independent blocks."""
    encoded = bytearray()

    def append(data, raw=False):
        if not 1 <= len(data) <= MAX_BLOCK_BYTES:
            raise ValueError("one block exceeds the expanded size limit")
        compressed = pack(data) if not raw else data
        if len(compressed) >= len(data):
            encoded.extend((RAW_BLOCK | len(data)).to_bytes(4, "little"))
            encoded.extend(data)
        else:
            encoded.extend(len(compressed).to_bytes(4, "little"))
            encoded.extend(compressed)

    start = previous = 0
    for end in ends:
        raw_loop = raw_loops and program[previous] == 0x51
        if raw_loop or end - start > block_bytes:
            if previous > start:
                append(program[start:previous])
            start = previous
        if raw_loop:
            append(program[start:end], raw=True)
            start = end
        previous = end
    if previous != len(program):
        raise ValueError("instruction boundaries do not cover the program")
    if start < previous:
        append(program[start:previous])
    return bytes(encoded)


def block_frames(program):
    if not program:
        raise ScriptFailure("empty streaming program")
    cursor = expanded = 0
    while cursor < len(program):
        if len(program) - cursor < 4:
            raise ScriptFailure("truncated streaming block header")
        word = int.from_bytes(program[cursor:cursor + 4], "little")
        raw = bool(word & RAW_BLOCK)
        length = word & (RAW_BLOCK - 1)
        cursor += 4
        if not length or length > len(program) - cursor or (not raw and length < 5):
            raise ScriptFailure("invalid streaming block length")
        block = program[cursor:cursor + length]
        cursor += length
        size = length if raw else int.from_bytes(block[:4], "little")
        expanded += size
        if not 1 <= size <= MAX_BLOCK_BYTES or expanded > MAX_BLOCK_WEIGHT:
            raise ScriptFailure("expanded streaming program exceeds size limit")
        yield raw, block, size


def execute_blocks(machine, program, version, scan):
    def decoded_blocks():
        for raw, block, _ in block_frames(program):
            machine.debit(1)
            if not raw:
                block, work = unpack(block, machine.budget)
                machine.debit(work)
            yield block

    if version == TWO_PASS_LEAF:
        success = False
        for block in decoded_blocks():
            if not success:
                success = scan(block, 0, len(block), streaming=True)
        if success:
            return

    for block in decoded_blocks():
        if version == ONE_PASS_LEAF and scan(block, 0, len(block), streaming=True):
            raise ScriptFailure("SUCCESS unavailable in the one-pass leaf")
        machine.run(block, 0, len(block))
    machine.finish()
