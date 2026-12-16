"""Lower RV64IM arithmetic and conditional branches to RegScript word operations.

r0 and r1 carry rs1 and rs2. The result replaces r0, using up to r10 as
scratch. Conditional branches return a VM boolean for the dispatcher's IF.
"""

from register_fips205 import byte, emit, static_repeat
from register_policy import PolicyOp as P, WordFormat, word
from register_vm import Op, policy_const, policy_if, policy_op as op


ZERO = byte(0)
ONE = byte(1)


def const(dst, n):
    return policy_const(dst, word(n))


def bits(dst, src, start, width):
    return emit(Op.SLICE, dst, src, start, width, 8)


def sign_extend32(dst):
    # Bias the sign bit, then undo the bias in full-width arithmetic.
    return (bits(dst, dst, 32, 32) + const(10, 1 << 31) +
            op(P.XOR, dst, dst, 10) + op(P.SUB, dst, dst, 10))


def less_unsigned(dst, a, b):
    return (const(6, 1 << 63) + op(P.XOR, 4, a, 6) +
            op(P.XOR, 5, b, 6) + op(P.LT, dst, 4, 5))


def shift_immediate(kind, amount, width):
    if amount == 0:
        return b""
    if kind == "sll":
        if amount <= 3:
            return op(P.MUL, 0, 3, 0, byte(1 << amount))
        # Keep the lower width-amount bits, then append amount zero bits.
        return (bits(0, 0, 64 - width + amount, width - amount) +
                emit(Op.JOIN_BITS, 0, 0, ZERO, amount, 8))
    logical = bits(0, 0, 64 - width, width - amount)
    if kind == "srl":
        return logical
    # Record the original sign before extracting the remaining low bits.
    fill = ((1 << amount) - 1) << (width - amount)
    return (bits(2, 0, 64 - width, 1) + op(P.TRUTH, 2, 2) + logical +
            policy_if(2, const(3, fill) + op(P.OR, 0, 0, 3)))


def shift(kind, amount, width):
    if amount is not None:
        if not 0 <= amount < width:
            raise ValueError("invalid decoded shift immediate")
        return shift_immediate(kind, amount, width)
    # Register shifts mask rs2 to five or six bits. Barrel-shift in place.
    return b"".join(bits(4, 1, 63 - bit, 1) + op(P.TRUTH, 4, 4) +
                    policy_if(4, shift_immediate(kind, 1 << bit, width))
                    for bit in range(5 if width == 32 else 6))


def divide(remainder, signed, width):
    # Restoring division using unsigned biased comparisons. Each intermediate
    # partial dividend fits in XLEN, even when the divisor has bit 63 set.
    setup = b""
    if width == 32:
        for src in (0, 1):
            setup += sign_extend32(src) if signed else bits(src, src, 32, 32)
    normalize = setup
    setup = b""
    if signed:
        setup += (op(P.LT, 7, 0, ZERO) + op(P.LT, 8, 1, ZERO) +
                  policy_if(7, op(P.SUB, 0, ZERO, 0)) +
                  policy_if(8, op(P.SUB, 1, ZERO, 1)))
    calc = const(2, 0) + const(3, 0) + const(6, 1 << 63) + op(P.XOR, 5, 1, 6)
    if width == 32:
        calc += bits(0, 0, 32, 32) + emit(Op.JOIN_BITS, 0, 0, ZERO, 32, 8)
    calc += static_repeat(width,
        bits(4, 0, 0, 1), op(P.ADD, 0, 0, 0), op(P.ADD, 3, 3, 3),
        op(P.ADD, 3, 3, 4), op(P.ADD, 2, 2, 2), op(P.XOR, 4, 3, 6),
        op(P.LT, 4, 4, 5), policy_if(4, b"", op(P.SUB, 3, 3, 1) + op(P.ADD, 2, 2, ONE)),
    )
    calc += op(P.MOVE, 0, 3 if remainder else 2)
    if signed:
        if not remainder:
            calc += op(P.XOR, 7, 7, 8) + op(P.TRUTH, 7, 7)
        calc += policy_if(7, op(P.SUB, 0, ZERO, 0))
    # Save the original dividend for REM by zero, before taking magnitudes.
    return (normalize + op(P.NUMEQUAL, 9, 1, ZERO) + policy_if(9, b"" if remainder else const(0, -1),
                                                    setup + calc))


def alu(name, imm=None):
    """Compile a decoded instruction. For LUI/AUIPC, pass its full result."""
    name = name.lower()
    if name in ("lui", "auipc"):
        if imm is None:
            raise ValueError("upper-immediate instruction needs a resolved value")
        return const(0, imm)
    wide_suffix = name.endswith("w")
    kind = name[:-1] if wide_suffix else name
    width = 32 if wide_suffix else 64
    immediate = kind.endswith("i")
    if immediate:
        if imm is None:
            raise ValueError("missing decoded immediate")
        kind = kind[:-1]
    elif kind == "sltiu":
        immediate = True
        kind = "sltu"
    if immediate and ((kind in ("add", "or", "xor") and imm == 0) or
                      (kind == "and" and imm == -1)):
        body = b""
    elif kind == "xor" and immediate and imm == -1:
        body = op(P.INVERT, 0, 0)
    elif kind == "sltu" and immediate and imm == 1:
        body = op(P.NUMEQUAL, 0, 0, ZERO) + op(P.UNPACK, 0, 0, WordFormat.UNSIGNED_BE)
    elif kind in ("sll", "srl", "sra"):
        body = shift(kind, imm, width)
    elif kind in ("div", "divu", "rem", "remu"):
        body = divide(kind.startswith("rem"), not kind.endswith("u"), width)
    else:
        value = 1
        body = b""
        if immediate:
            if kind in ("add", "slt") and 0 <= imm <= 15:
                value = byte(imm)
            else:
                body = const(1, imm)
        if kind in ("add", "sub", "xor", "and", "or"):
            body += op(P[kind.upper()], 0, 0, value)
        elif kind in ("mul", "mulh", "mulhu", "mulhsu"):
            if kind == "mul":
                body += op(P.MUL, 0, 2, 0, 1)
            else:
                body += op(P.MUL, 3, 2, 0, 1)
                if kind in ("mulh", "mulhsu"):
                    body += op(P.LT, 4, 0, ZERO) + policy_if(4, op(P.SUB, 2, 2, 1))
                if kind == "mulh":
                    body += op(P.LT, 4, 1, ZERO) + policy_if(4, op(P.SUB, 2, 2, 0))
                body += op(P.MOVE, 0, 2)
        elif kind in ("beq", "bne"):
            body += op(P.NUMEQUAL, 0, 0, value)
            if kind == "bne":
                body += op(P.NOT, 0, 0)
        elif kind in ("slt", "sltu", "blt", "bltu", "bge", "bgeu"):
            body += less_unsigned(0, 0, value) if kind.endswith("u") else op(P.LT, 0, 0, value)
            if kind.startswith("bge"):
                body += op(P.NOT, 0, 0)
            if kind.startswith("slt"):
                body += op(P.UNPACK, 0, 0, WordFormat.UNSIGNED_BE)
        else:
            raise ValueError("unsupported RV64 ALU instruction " + name)
    return body + (sign_extend32(0) if wide_suffix else b"")
