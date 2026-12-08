"""Measure two encodings of the same Finney-384 field-limb conversion."""

from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))

import finney_field
import finney_mul
from finney384 import G, WIDTH, add, encoded
from finney_spend import generate
from fips205_spend import make_p2mr_transaction
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, emit, zeros
from register_vm import Op, PolicyOp, STACK_LEAF_VERSION, execute_register, policy_op
from witness_stream import pack_stream


def reversed_limb(dst, src, offset, size, *, indexed=False):
    """Produce the published compiler's identical, zero-extended ScriptNum bytes."""
    if not 1 <= size <= 4:
        raise ValueError("expected a one- to four-byte Finney limb")
    flags = BYTE_UNITS | src
    if indexed:
        flags |= INDEX_BY_ITERATION
    code = emit(Op.SLICE, dst, flags, offset, size, size)
    if size > 1:
        code += policy_op(PolicyOp.BYTEREV, dst, dst)
    return code + emit(Op.JOIN, dst, 2, dst, zeros(1))


def measure(label):
    chord = finney_field.chord_program()
    code = b"".join(emit(Op.READ, reg, WIDTH) for reg in range(6)) + chord
    right = add(G, G)
    result = add(G, right)
    coordinates = b"".join(encoded(x) for point in (G, right, result) for x in point)
    stream_items = pack_stream(coordinates + finney_field.chord_witness(G, right, result))
    annex = b"\x50" + bytes(8192)
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
    checked = execute_register(code, stream_items, tx.control_block, sighash_context=tx.context, annex=annex)
    spend = generate(16)
    print(f"{label:14} {len(chord):6} {checked.budget_spent:6}"
          f" {spend['program_bytes']:8} {spend['work']:8} {spend['transaction_weight']:8}")


if __name__ == "__main__":
    print("limb encoding   chord B   work  spend B     work    tx WU")
    measure("byte slices")
    with (patch.object(finney_mul, "_be_word", reversed_limb),
          patch.object(finney_field, "_unsigned_word", reversed_limb)):
        measure("BYTEREV")
