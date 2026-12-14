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
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, emit
from register_policy import WordFormat
from register_vm import Op, PolicyOp, STACK_LEAF_VERSION, execute_register, policy_op
from witness_stream import pack_stream


def unpack_limb(dst, src, offset, size, *, indexed=False):
    """Split the fused slice and zero-extension into two instructions."""
    flags = BYTE_UNITS | src | (INDEX_BY_ITERATION if indexed else 0)
    # A stack destination cannot feed the conversion by named register.
    # Leave this case as one SLICE, as in the release compiler.
    if dst == 15:
        return emit(Op.SLICE, dst, flags, offset, size, 8)
    return (emit(Op.SLICE, dst, flags, offset, size, size)
            + policy_op(PolicyOp.UNPACK, dst, dst, WordFormat.UNSIGNED_BE))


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
    measure("word slice")
    with patch.object(finney_mul, "_be_word", unpack_limb):
        measure("slice + unpack")
