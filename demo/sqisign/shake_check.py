"""Check both SQIsign challenge blocks and measure the raw and tagged programs."""

from hashlib import shake_256

from fips205_spend import make_p2mr_transaction
from p2mr_transport import encode_program, resolve_program
from register_vm import DEQUE_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness
from sqisign.shake import challenge_program


def main():
    program = challenge_program()
    tagged = encode_program(program)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)

    def run(stream):
        return execute_register(program, [stream], tx.control_block, sighash_context=tx.context)

    for transcript in (bytes(197), bytes(range(197)), bytes([255]) * 197):
        challenge = shake_256(b"SQI" + transcript).digest(16)
        stream = transcript + challenge
        physical = len(serialize_witness([stream, tagged, tx.control_block]))
        assert resolve_program(tagged, tx.control_block, tx.context, physical) == program
        result = run(stream)

        # Change the absorbed data in each rate block without changing the claim.
        for offset in (0, 133):
            modified = bytearray(stream)
            modified[offset] ^= 1
            try:
                run(bytes(modified))
            except ScriptFailure as exc:
                if "equality" not in str(exc):
                    raise
            else:
                raise AssertionError("SHAKE256 accepted a changed transcript")
    print(f"SHAKE256 challenge: {len(program)} raw program bytes, {len(tagged)} tagged, "
          f"{result.budget_spent} ticks")


if __name__ == "__main__":
    main()
