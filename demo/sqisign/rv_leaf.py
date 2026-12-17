"""Translate the pinned freestanding SQIsign RV64IM image to a declared-bank leaf."""

import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from register_deque import ARRAY_FLAG, BankOp, bank_op, call_routine, deque_program
from register_fips205 import byte, emit, static_repeat
from register_policy import PolicyOp as P, WordFormat
from register_vm import Op, policy_const, policy_if, policy_op as op
from rv_alu import alu, const


MEMORY = 0x70000
INPUT = 0x100
PC, RUNNING = 14, 13
BRANCHES = {"beq", "bne", "blt", "bltu", "bge", "bgeu"}
LOAD = {"ld": 8, "lw": 4, "lwu": 4, "lh": 2, "lhu": 2, "lb": 1, "lbu": 1}
STORE = {"sd": 8, "sw": 4, "sh": 2, "sb": 1}


def read_image(path):
    image = path.read_bytes()
    if image[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", image, 18)[0] != 243:
        raise ValueError("expected little-endian RV64 ELF")
    entry, phoff = struct.unpack_from("<QQ", image, 24)
    stride, count = struct.unpack_from("<HH", image, 54)
    segments = []
    for i in range(count):
        kind, flags, start, address, _, size, memory_size, _ = struct.unpack_from("<II6Q", image, phoff + i*stride)
        if kind != 1:
            continue
        if address < INPUT + 315 or address + memory_size > MEMORY or start + size > len(image):
            raise ValueError("ELF segment overlaps input or exceeds the guest address space")
        if flags & 1:
            if flags & 2:
                raise ValueError("mutable executable segment")
        elif size:
            segments.append((address, image[start:start+size]))
    return entry, segments


def listing(path):
    objdump = os.getenv("LLVM_OBJDUMP") or shutil.which("llvm-objdump")
    if not objdump:
        raise ValueError("set LLVM_OBJDUMP to the LLVM objdump executable")
    output = subprocess.check_output([objdump, "-d", "-M", "no-aliases,numeric", "--no-show-raw-insn", path],
                                     text=True)
    code, entries = {}, set()
    for line in output.splitlines():
        label = re.fullmatch(r"([a-fA-F0-9]+) <.+>:", line)
        if label:
            entries.add(int(label[1], 16))
            continue
        instruction = re.match(r"^\s*([a-fA-F0-9]+):\s+(\S+)\s*(.*)$", line)
        if instruction:
            pc = int(instruction[1], 16)
            operands = instruction[3].split("<")[0].strip()
            code[pc] = instruction[2], [x.strip() for x in operands.split(",") if x]
    for pc, (name, args) in code.items():
        if name in BRANCHES or name == "jal":
            entries.add(int(args[-1], 0))
        if name in BRANCHES | {"jal", "jalr", "ebreak"} and pc + 4 in code:
            entries.add(pc + 4)
    if set(entries) - code.keys():
        raise ValueError("entry outside the executable section")
    return code, sorted(entries)


def reg(name):
    if not re.fullmatch(r"x([0-9]|[12][0-9]|3[01])", name):
        raise ValueError(f"unknown RV register {name}")
    return int(name[1:])


def get(dst, rv):
    return bank_op(BankOp.READ, 0, dst, reg(rv))


def put(rv, src):
    return bank_op(BankOp.BWRITE, 0, src, reg(rv)) if reg(rv) else b""


def add_const(regno, value):
    if not value:
        return b""
    if abs(value) < 16:
        return op(P.ADD if value > 0 else P.SUB, regno, regno, byte(abs(value)))
    return const(10, value) + op(P.ADD, regno, regno, 10)


def memory_operand(expr):
    match = re.fullmatch(r"(-?(?:0x[0-9a-f]+|[0-9]+))\((x[0-9]+)\)", expr)
    if not match:
        raise ValueError(f"invalid RV address {expr}")
    return match[2], int(match[1], 0)


def store_bytes(src, addr, size):
    # Guest memory is a fixed array of individual bytes. All address
    # checks and reads/writes execute in the VM, including unaligned access.
    return static_repeat(size, emit(Op.SLICE, 3, 0xc0 | src, 0, 1, 1),
                         bank_op(BankOp.BWRITE, 1, 3, 0xc0 | addr),
                         op(P.ADD, addr, addr, byte(1)))


def memory(name, args):
    rv, displacement = memory_operand(args[1])
    code = get(2, rv) + add_const(2, displacement)
    if name in STORE:
        size = STORE[name]
        return code + get(0, args[0]) + op(P.BYTEREV, 0, 0) + store_bytes(0, 2, size)
    size = LOAD[name]
    code += op(P.MOVE, 0, 32)
    code += static_repeat(size, bank_op(BankOp.READ, 1, 3, 0xc2),
                          emit(Op.JOIN, 0, 2, 3, 0), op(P.ADD, 2, 2, byte(1)))
    if size < 8:
        code += op(P.UNPACK, 0, 0, WordFormat.UNSIGNED_BE)
        if not name.endswith("u"):
            code += const(10, 1 << (size*8 - 1)) + op(P.XOR, 0, 0, 10) + op(P.SUB, 0, 0, 10)
    return code + put(args[0], 0)


def lower(pc, name, args):
    if name in LOAD or name in STORE:
        return memory(name, args)
    if name in BRANCHES:
        return (get(0, args[0]) + get(1, args[1]) + alu(name)
                + policy_if(0, const(PC, int(args[2], 0)), const(PC, pc + 4)))
    if name in ("jal", "jalr"):
        if name == "jal":
            code = const(PC, int(args[1], 0))
        else:
            base, displacement = memory_operand(args[1])
            code = get(PC, base) + add_const(PC, displacement) + const(10, -2) + op(P.AND, PC, PC, 10)
        if reg(args[0]):
            code += const(0, pc + 4) + put(args[0], 0)
        return code
    if name == "ebreak":
        return (get(0, "x10") + op(P.NUMEQUAL, 0, 0, byte(1)) + op(P.VERIFY, 0, 0)
                + op(P.MOVE, RUNNING, 32))
    if name in ("lui", "auipc"):
        value = int(args[1], 0) << 12
        if value >= 1 << 31:
            value -= 1 << 32
        if name == "auipc":
            value += pc
        return const(0, value) + put(args[0], 0)
    rd, a, b = args
    if b.startswith("x"):
        body = get(0, a) + get(1, b) + alu(name)
    else:
        body = get(0, a) + alu(name, int(b, 0))
    return body + put(rd, 0)


def dispatcher(blocks):
    if len(blocks) == 1:
        pc, body = blocks[0]
        # A computed JALR must land on an exact instruction entry.
        return const(10, pc) + op(P.NUMEQUAL, 0, PC, 10) + op(P.VERIFY, 0, 0) + body
    split = len(blocks) // 2
    boundary = blocks[split][0]
    return (const(10, boundary) + op(P.LT, 0, PC, 10)
            + policy_if(0, dispatcher(blocks[:split]), dispatcher(blocks[split:])))


def compile_template(image, public_key, digest_instruction):
    """Lower the verifier once and specialize its committed input per leaf."""
    if len(public_key) != 83:
        raise ValueError("expected p324_3 public key")
    entry, segments = read_image(image)
    code, starts = listing(image)
    if starts[0] != entry:
        raise ValueError("unexpected verifier entry")
    blocks = []
    for start, end in zip(starts, starts[1:] + [max(code) + 4]):
        body = bytearray()
        for pc in range(start, end, 4):
            name, operands = code[pc]
            body.extend(lower(pc, name, operands))
        if name not in BRANCHES | {"jal", "jalr", "ebreak"}:
            body.extend(const(PC, end))
        blocks.append((start, bytes(body)))

    init = bytearray()
    for address, data in segments:
        init.extend(const(2, address))
        for pos in range(0, len(data), 256):
            chunk = data[pos:pos+256]
            init.extend(policy_const(0, chunk) + store_bytes(0, 2, len(chunk)))
    init.extend(const(2, INPUT) + policy_const(0, public_key) + store_bytes(0, 2, 83))
    init.extend(emit(Op.READ, 0, 200) + store_bytes(0, 2, 200))
    init.extend(digest_instruction + store_bytes(0, 2, 32))

    # Reserve one loop level for guest instructions implemented with REPEAT.
    # Every level observes EBREAK. Running out the bound rejects.
    steps = call_routine(0)
    for _ in range(3):
        steps = static_repeat(256, policy_if(RUNNING, steps))
    finish = op(P.NOT, 0, RUNNING) + op(P.VERIFY, 0, 0)
    suffix = const(PC, entry) + op(P.MOVE, RUNNING, byte(1)) + steps * 8 + finish
    prefix = deque_program([(ARRAY_FLAG + 8, 32), (ARRAY_FLAG + 1, MEMORY)], bytes(init),
                           routines=[dispatcher(blocks)], contribution=4_000_000)
    image_start = min([entry] + [addr for addr, _ in segments])

    def specialize(checkpoint):
        if INPUT + 315 + len(checkpoint) > image_start:
            raise ValueError("image overlaps verifier inputs")
        data = bytearray()
        for pos in range(0, len(checkpoint), 256):
            chunk = checkpoint[pos:pos+256]
            data.extend(policy_const(0, chunk) + store_bytes(0, 2, len(chunk)))
        return prefix + data + suffix

    return specialize


def compile_leaf(image, public_key):
    specialize = compile_template(image, public_key, emit(Op.SIGHASH, 0, 0))
    return specialize(b"")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("key", type=bytes.fromhex, help="83-byte public key hex")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_bytes(compile_leaf(args.image, args.key))
