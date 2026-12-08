"""Price an exact 24-bit limb product using the published Register Script VM."""

import argparse
from pathlib import Path
from statistics import median
import sys
from timeit import repeat

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))

from fips205_spend import make_p2mr_transaction
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, emit, static_repeat, zeros
from register_vm import Op, PolicyOp, STACK_LEAF_VERSION, execute_register, policy_if, policy_op
from script_vm import ScriptFailure


# r0..r2 and r3..r5 hold the left and right limbs, least significant first.
LEFT, RIGHT, CLAIM, ACC, PRODUCT, TEMP, BIT, EXPECTED = range(6, 14)


def slice_bytes(dst, src, offset, length):
    return emit(Op.SLICE, dst, BYTE_UNITS | src, offset, length, length)


def unsigned_number(dst, src, size):
    # Reverse a BE field and clear the sign bit for positive ScriptNum arithmetic.
    if size == 1:
        return emit(Op.JOIN, dst, 2, src, zeros(1))
    return policy_op(PolicyOp.BYTEREV, dst, src) + emit(Op.JOIN, dst, 2, dst, zeros(1))


def partial_product(left, right, width, use_mul):
    if use_mul:
        return policy_op(PolicyOp.MUL, PRODUCT, TEMP, left, right)
    # right holds wire bytes here. Horner evaluation visits bits MSB first.
    return policy_op(PolicyOp.MOVE, PRODUCT, zeros(0)) + static_repeat(
        8 * width,
        policy_op(PolicyOp.ADD, PRODUCT, PRODUCT, PRODUCT),
        emit(Op.SLICE, BIT, INDEX_BY_ITERATION | right, 0, 1, 1),
        policy_op(PolicyOp.TRUTH, BIT, BIT),
        policy_if(BIT, policy_op(PolicyOp.ADD, PRODUCT, PRODUCT, left)),
    )


def compile_product(width, use_mul):
    """Verify BE3(a) || BE3(b) || BE6(a*b) with byte or 24-bit limbs."""
    if width not in (1, 3):
        raise ValueError("expected 1- or 3-byte limbs")
    code = bytearray(emit(Op.READ, LEFT, 3) + emit(Op.READ, RIGHT, 3) + emit(Op.READ, CLAIM, 6))
    if width == 3:
        code += unsigned_number(LEFT, LEFT, width)
        if use_mul:
            code += unsigned_number(RIGHT, RIGHT, width)
        code += partial_product(LEFT, RIGHT, width, use_mul)
        code += unsigned_number(EXPECTED, CLAIM, 6)
        code += policy_op(PolicyOp.NUMEQUAL, BIT, PRODUCT, EXPECTED)
        code += policy_op(PolicyOp.VERIFY, 0, BIT)
        return bytes(code)

    # In base 256 each column contains at most three byte products and a
    # carry <= 3*255. The total is below 2^18 and its carry below 2^10.
    count = 3
    for index in range(count):
        left, right = index, count + index
        code += slice_bytes(left, LEFT, count - 1 - index, 1)
        code += unsigned_number(left, left, 1)
        code += slice_bytes(right, RIGHT, count - 1 - index, 1)
        if use_mul:
            code += unsigned_number(right, right, 1)
    code += policy_op(PolicyOp.MOVE, ACC, zeros(0))
    for column in range(2 * count):
        for left in range(count):
            right = column - left
            if 0 <= right < count:
                code += partial_product(left, count + right, width, use_mul)
                code += policy_op(PolicyOp.ADD, ACC, ACC, PRODUCT)
        code += emit(Op.JOIN, TEMP, 2, ACC, zeros(3))
        code += slice_bytes(BIT, TEMP, 0, 1)
        code += slice_bytes(ACC, TEMP, 1, 2)
        code += slice_bytes(EXPECTED, CLAIM, 5 - column, 1)
        code += emit(Op.VERIFY_EQUAL, BIT, EXPECTED)
    return bytes(code)


def measure(width, use_mul, *, timing=False):
    code = compile_product(width, use_mul)
    annex = b"\x50" + bytes(2047)
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)

    def run(a, b, claim):
        page = a.to_bytes(3, "big") + b.to_bytes(3, "big") + claim.to_bytes(6, "big")
        return execute_register(code, [page], tx.control_block, sighash_context=tx.context, annex=annex)

    # Include the sign boundary and reject changes to either end of the result.
    maximum = (1 << 24) - 1
    for a, b in ((0, maximum), (1, 1), (1 << 23, 0x810080), (maximum, maximum)):
        run(a, b, a * b)
        for bit in (0, 47):
            try:
                run(a, b, (a * b) ^ (1 << bit))
            except ScriptFailure:
                continue
            raise AssertionError("incorrect product accepted")
    stream_items = [maximum.to_bytes(3, "big") * 2 + (maximum**2).to_bytes(6, "big")]

    def verify():
        return execute_register(code, stream_items, tx.control_block, sighash_context=tx.context, annex=annex)

    result = verify()
    micros = None
    if timing:
        batch = 100
        micros = median(repeat(verify, number=batch, repeat=7)) * 1_000_000 / batch
    return len(code), result.decoded_positions, result.budget_spent, micros


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", action="store_true", help="also time the complete Python VM invocation")
    timing = parser.parse_args().time
    print("limb bits   partial product   program bytes   dispatches   work units"
          + ("   median us" if timing else ""))
    for width in (1, 3):
        for use_mul in (False, True):
            size, dispatches, work, micros = measure(width, use_mul, timing=timing)
            method = "MUL" if use_mul else "double-and-add"
            print(f"{8 * width:>9}   {method:>15}   {size:>13}   {dispatches:>10}   {work:>10}"
                  + (f"   {micros:>9.1f}" if timing else ""))
