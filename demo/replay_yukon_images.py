#!/usr/bin/env python3
"""Replay the three fixed SHRINCSPL-US images with SHA256 as the oracle.

Reproduce the 2,844-byte Bitcoin digest vector from its public test seed.
Pass --upstream with the path to the shrincs.golf checkout at commit
c6b04585b21696b6c6e74b82d114a3bcd08c503d. The replay checks the published
images and their modeled costs for one input. Yukon checks certificates
separately with its Linux harness.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
from typing import NamedTuple

from fips205_spend import make_p2mr_transaction
from script_vm import tagged_hash


IMAGE_SOURCE = Path("submission/ShrincsGolfCandidate/F5_2871/Machine/Images.lean")
SOURCE_HASH = "8389d0899f0b171cd685b55322ea3a3bed4e51ef54e51b3d409b3319fafd1127"
CLAIM_HASH = "c214ba8c95992007d4d35b69ca3d707ff0cca565035eedcc783c36c6b545c48b"
DATA_HASH = "b3cf2d2f39026c50c274075f849ba3adbb1ea07d30f177da76afeb7c21181b5e"
CODE_HASH = {
    "keygen": "3a38c754fb0db8b50df35cd8dce51826017fb92e2efa4dc472cd3cd4b72526fd",
    "sign": "8b80bc1315c9eff23c9fcb3fbf919759ee81366f85547059ef74d1143249a7ed",
    "verify": "167f99f621b16dd3ebf489ecf68ad70e06bf3e535299e2b1ce8b8d076b1bbf0c",
}
MASK = (1 << 64) - 1
MEMORY = 1 << 24
BASE = 0x1000
FIXTURE = Path(__file__).parent / "vectors/studies/yukon_2844.sig"
FIXTURE_HASH = "fdef4e837b9140f2088164d3f2bbb8ed11ec0d250d3c4fc7d8e40f17e566a408"


class Cost(NamedTuple):
    cycles: int
    calls: int
    blocks: int


# One SHA256 instance of the oracle, on the concrete transaction below.
VECTOR_COST = {
    "keygen": Cost(58_835_000, 353_791, 355_071),
    "sign": Cost(596_362_197, 3_523_167, 3_537_252),
    "verify": Cost(463_900, 2_312, 2_332),
}


def literals(source, name, bits):
    body = re.search(rf"^def {name} : [^\n]+ := \[([^\]]+)\]", source, re.M)[1]
    return [int(word, 16) for word in re.findall(rf"0x([0-9a-fA-F]+)#{bits}", body)]


def dense_data(source):
    """Reproduce denseData in Images.lean, including the rank tables."""
    result = bytearray()
    for radix, left, right, target in (
        (36, 11, 12, 444), (43, 11, 11, 517),
        (52, 10, 11, 610), (69, 10, 10, 851),
    ):
        rows = [[1] + [0] * target]
        for _ in range(right):
            previous = rows[-1]
            rows.append([
                sum(previous[max(0, j - radix + 1):j + 1]) for j in range(target + 1)
            ])
        last_column = min(target, right * (radix - 1))
        for row in rows:
            for count in row[:last_column + 1]:
                result.extend((count & MASK).to_bytes(8, "little"))
        cumulative = 0
        for left_sum in range(max(0, target - right * (radix - 1)),
                              min(target, left * (radix - 1)) + 1):
            cumulative += rows[left][left_sum] * rows[right][target - left_sum]
            result.extend((cumulative % (1 << 128)).to_bytes(16, "little"))
    result.extend(bytes(4096))
    result.extend(literals(source, "rodataBytes", 8))
    if len(result) != 235280 or sha256(result).hexdigest() != DATA_HASH:
        raise ValueError("reconstructed image data hash mismatch")
    return result


def signed(value, bits):
    sign = 1 << (bits - 1)
    return (value ^ sign) - sign


def decode(word):
    """Decode only the instructions occurring in the pinned, immutable images."""
    opcode, rd, f3 = word & 127, (word >> 7) & 31, (word >> 12) & 7
    rs1, rs2, f7 = (word >> 15) & 31, (word >> 20) & 31, word >> 25
    imm = signed(word >> 20, 12)
    if opcode == 0x03:
        op = {3: "ld", 4: "lbu", 5: "lhu", 6: "lwu"}[f3]
    elif opcode == 0x23:
        op = {0: "sb", 3: "sd"}[f3]
        imm = signed((f7 << 5) | rd, 12)
    elif opcode == 0x13:
        op = {0: "addi", 1: "slli", 3: "sltiu", 4: "xori",
              5: "srli", 6: "ori", 7: "andi"}[f3]
    elif opcode == 0x33:
        if f7 == 0:
            op = {0: "add", 1: "sll", 3: "sltu", 4: "xor", 5: "srl",
                  6: "or", 7: "and"}[f3]
        elif f7 == 1:
            op = {0: "mul", 5: "divu", 7: "remu"}[f3]
        elif f7 == 32 and f3 == 0:
            op = "sub"
        else:
            raise ValueError("unrecognized arithmetic instruction")
    elif opcode == 0x37:
        op = "lui"
        imm = signed(word & 0xfffff000, 32)
    elif opcode == 0x63:
        op = {0: "beq", 1: "bne", 5: "bge", 6: "bltu", 7: "bgeu"}[f3]
        imm = signed(((word >> 31) << 12) | ((rd & 1) << 11) |
                     ((f7 & 63) << 5) | (rd & 30), 13)
    elif opcode == 0x67:
        op = "jalr"
    elif opcode == 0x6f:
        op = "jal"
        imm = signed(((word >> 31) << 20) | (word & 0xff000) |
                     (((word >> 20) & 1) << 11) | ((word >> 20) & 0x7fe), 21)
    elif word == 0x73:
        op = "ecall"
    else:
        raise ValueError("unrecognized instruction in image")
    return op, rd, rs1, rs2, imm


LOAD = {"lbu": struct.Struct("<B"), "lhu": struct.Struct("<H"),
        "lwu": struct.Struct("<I"), "ld": struct.Struct("<Q")}
STORE = {"sb": struct.Struct("<B"), "sd": struct.Struct("<Q")}


def address_ok(address, length, alignment):
    if address % alignment or address + length > MEMORY:
        raise ValueError("unaligned or out-of-bounds image memory access")


def execute(code, mem, stack_start, limit):
    regs = [0] * 32
    regs[2] = stack_start
    pc = BASE
    cycles = calls = blocks = 0
    while cycles < limit:
        if pc & 3 or not BASE <= pc < BASE + 4 * len(code):
            raise ValueError("image instruction address out of range")
        op, rd, rs1, rs2, imm = code[(pc - BASE) // 4]
        a, b = regs[rs1], regs[rs2]
        next_pc = pc + 4
        cycles += 1
        if op in LOAD:
            fmt = LOAD[op]
            addr = (a + imm) & MASK
            address_ok(addr, fmt.size, fmt.size)
            value = fmt.unpack_from(mem, addr)[0]
        elif op in STORE:
            fmt = STORE[op]
            addr = (a + imm) & MASK
            address_ok(addr, fmt.size, fmt.size)
            fmt.pack_into(mem, addr, b & ((1 << (8 * fmt.size)) - 1))
            pc = next_pc
            continue
        elif op in ("beq", "bne", "bge", "bltu", "bgeu"):
            taken = ((op == "beq" and a == b) or (op == "bne" and a != b) or
                     (op == "bge" and signed(a, 64) >= signed(b, 64)) or
                     (op == "bltu" and a < b) or (op == "bgeu" and a >= b))
            pc = ((pc + imm) & MASK) if taken else next_pc
            continue
        elif op == "ecall":
            if regs[5] == 1:
                return regs[10], Cost(cycles, calls, blocks)
            if regs[5] != 0:
                raise ValueError("unknown image system call")
            src, length, dst = regs[10:13]
            if length == 0 or length % 64:
                raise ValueError("invalid oracle request size")
            address_ok(src, length, 8)
            address_ok(dst, 32, 8)
            mem[dst:dst+32] = sha256(memoryview(mem)[src:src+length]).digest()
            calls += 1
            blocks += length // 64
            cycles += 130 * (length // 64) - 1
            pc = next_pc
            continue
        elif op == "addi":
            value = a + imm
        elif op == "add":
            value = a + b
        elif op == "sub":
            value = a - b
        elif op == "sll":
            value = a << (b & 63)
        elif op == "slli":
            value = a << (imm & 63)
        elif op == "srl":
            value = a >> (b & 63)
        elif op == "srli":
            value = a >> (imm & 63)
        elif op == "sltiu":
            value = int(a < (imm & MASK))
        elif op == "sltu":
            value = int(a < b)
        elif op == "and":
            value = a & b
        elif op == "andi":
            value = a & imm
        elif op == "or":
            value = a | b
        elif op == "ori":
            value = a | imm
        elif op == "xor":
            value = a ^ b
        elif op == "xori":
            value = a ^ imm
        elif op == "lui":
            value = imm
        elif op == "mul":
            value = a * b
            cycles += 3
        elif op == "divu":
            value = a // b if b else MASK
            cycles += 3
        elif op == "remu":
            value = a % b if b else a
            cycles += 3
        elif op == "jal":
            value = next_pc
            next_pc = (pc + imm) & MASK
        elif op == "jalr":
            value = next_pc
            next_pc = (a + imm) & (MASK - 1)
        else:
            raise ValueError(f"unsupported image operation {op}")
        if rd:
            regs[rd] = value & MASK
        pc = next_pc
    raise ValueError("image exceeded its cycle bound")


def pinned_file(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA256 mismatch for {path}")
    return data


def run_stage(stage, source, data, inputs, output=(0, 0)):
    words = literals(source, stage + "Code", 32)
    if sha256(struct.pack(f"<{len(words)}I", *words)).hexdigest() != CODE_HASH[stage]:
        raise ValueError(f"{stage} instruction image hash mismatch")
    code = [decode(word) for word in words]
    stack_start = (MEMORY - len(data)) // 16 * 16
    memory = bytearray(MEMORY)
    memory[stack_start:stack_start + len(data)] = data
    for offset, value in inputs:
        memory[offset:offset + len(value)] = value
    expected = VECTOR_COST[stage]
    status, cost = execute(code, memory, stack_start, expected.cycles)
    if status != 0 or cost != expected:
        raise ValueError(f"{stage} exited with {status} and {cost}, expected 0 and {expected}")
    print(f"{stage}: {cost.cycles:,} cycles, {cost.calls:,} SHA256 calls, "
          f"{cost.blocks:,} modeled blocks", flush=True)
    start, size = output
    return bytes(memory[start:start + size])


def bitcoin_digest(public_key):
    schnorr_key = bytes.fromhex("f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9")
    leaf = b"\x10" + public_key + b"\x75\x20" + schnorr_key + b"\xac"
    sibling = tagged_hash(b"TapLeaf", bytes.fromhex("c0016a"))
    tx = make_p2mr_transaction(leaf, leaf_version=0xc0, sibling_hash=sibling)
    return tx.context.digest(leaf, 0xffffffff)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True,
                        help="pinned shrincs.golf checkout")
    upstream = parser.parse_args().upstream
    source = pinned_file(upstream / IMAGE_SOURCE, SOURCE_HASH).decode("utf-8")
    claim = json.loads(pinned_file(upstream / "submission/claim.json", CLAIM_HASH))
    layout = claim["layout"]
    fixture = pinned_file(FIXTURE, FIXTURE_HASH)
    if len(fixture) != claim["S"]:
        raise ValueError("signature vector length differs from the published claim")

    secret = (layout["secret_key"], bytes(range(32)))
    key = run_stage("keygen", source, b"", [secret], (layout["public_key"], 16))
    if key.hex() != "0b1862d3d9c1a6b6955d4e7683bb2f80":
        raise ValueError("unexpected public key")
    digest = bitcoin_digest(key)
    if digest.hex() != "3b613a28cd54c4fe3cc360ee491a1598ffc93657c32507a5a90638f20e47ab13":
        raise ValueError("unexpected transaction digest")

    data = dense_data(source)
    message = (layout["message"], digest)
    signature = run_stage("sign", source, data, [secret, message],
                          (layout["signature"], claim["S"]))
    if signature != fixture:
        raise ValueError("signature differs from the Bitcoin vector")
    run_stage("verify", source, data,
              [message, (layout["public_key"], key), (layout["signature"], signature)])
    print(f"Verified {len(signature):,}-byte signature with SHA256 {FIXTURE_HASH}")


if __name__ == "__main__":
    main()
