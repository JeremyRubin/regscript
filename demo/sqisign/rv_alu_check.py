"""Exercise the RV64 compiler on boundary values in the actual register VM."""

from random import Random

from fips205_spend import make_p2mr_transaction
from register_deque import deque_program
from register_fips205 import emit
from register_policy import word
from register_vm import DEQUE_LEAF_VERSION, Op, execute_register
from sqisign.rv_alu import alu


def signed(n, width):
    return (n ^ (1 << (width - 1))) - (1 << (width - 1))


def expected(name, a, b, immediate):
    if name in ("lui", "auipc"):
        return word(immediate)
    width = 32 if name.endswith("w") else 64
    mask = (1 << width) - 1
    b = (b if immediate is None else immediate) & mask
    a &= mask
    sa, sb = signed(a, width), signed(b, width)
    kind = name.removesuffix("w").replace("i", "") if name.startswith("s") else name.removesuffix("w").removesuffix("i")
    relations = {"beq": a == b, "bne": a != b, "blt": sa < sb, "bge": sa >= sb,
                 "bltu": a < b, "bgeu": a >= b}
    if kind in relations:
        return b"\x01" if relations[kind] else b""
    if kind.startswith(("div", "rem")):
        n, d = (a, b) if kind.endswith("u") else (sa, sb)
        q = (abs(n) // abs(d)) * (-1 if (n < 0) != (d < 0) else 1) if d else -1
        result = q if kind.startswith("div") else n - q * d
    else:
        shift = b % width
        result = {"add": a + b, "sub": a - b, "and": a & b, "or": a | b, "xor": a ^ b,
                  "slt": sa < sb, "sltu": a < b, "sll": a << shift, "srl": a >> shift,
                  "sra": sa >> shift, "mul": a * b, "mulh": (sa * sb) >> 64,
                  "mulhsu": (sa * b) >> 64, "mulhu": (a * b) >> 64}[kind]
    return word(signed(result & mask, width))


def main():
    ops = ("lui auipc add addi sub mul mulh mulhsu mulhu and andi or ori xor xori "
           "slt slti sltu sltiu sll slli srl srli sra srai beq bne blt bge bltu bgeu "
           "div divu rem remu addw addiw subw mulw sllw slliw srlw srliw sraw sraiw "
           "divw divuw remw remuw").split()
    rng = Random(205)
    cases = ((0, 0), (-1, -1), (1 << 63, -1), (-1, 1 << 63), (1 << 63, 0),
             (0x80000000, -1), (-2, 3), (0x1234567880000000, 1 << 32),
             (1 << 32, 16), (15, 0x8000000000000011),
             *((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(5)))
    for name in ops:
        for a, b in cases:
            base = name.removesuffix("w")
            immediate = None
            if name in ("lui", "auipc"):
                immediate = b
            elif base in ("slli", "srli", "srai"):
                immediate = b % (32 if name.endswith("w") else 64)
            elif base.endswith("i") or base == "sltiu":
                immediate = signed(b & 4095, 12)
            result = expected(name, a, b, immediate)
            main = (emit(Op.READ, 0, 8) + emit(Op.READ, 1, 8) + alu(name, immediate) +
                    emit(Op.VERIFY_EQUAL, 0, 255, len(result)) + result)
            code = deque_program([], main, contribution=1000)
            tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
            execute_register(code, [word(a) + word(b)], tx.control_block, sighash_context=tx.context)
    print(f"{len(ops) * len(cases)} RV64 arithmetic and branch cases passed")


if __name__ == "__main__":
    main()
