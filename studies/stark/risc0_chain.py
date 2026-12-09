"""Measure a chained commitment to RISC Zero's DEEP coefficient vector."""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import sys
from unittest.mock import patch

from replay import make_spend
from stwo import EMPTY, repeat, vector
from register_fips205 import LITERAL, emit
from register_vm import STACK_DEST, Op, PolicyOp, execute_register, policy_const, policy_op
from script_vm import ScriptFailure


TAG = b"RISC0:DEEP:sha256-chain:v1\0"
READ_BYTES = 244
CHUNK_BYTES = 4 * READ_BYTES


def seed(length):
    return sha256(TAG + length.to_bytes(4, "little") + CHUNK_BYTES.to_bytes(2, "little")).digest()


def commitment(coefficients):
    state = seed(len(coefficients))
    for offset in range(0, len(coefficients), CHUNK_BYTES):
        state = sha256(state + coefficients[offset:offset + CHUNK_BYTES]).digest()
    return state


def program(length, *, retain=False):
    """Read the vector and leave the digest in r0, optionally retaining its bytes."""
    def hash_chunk(size):
        sizes = [min(READ_BYTES, size - offset) for offset in range(0, size, READ_BYTES)]
        registers = range(1, 1 + len(sizes))
        reads = b"".join(emit(Op.READ, register, width)
                         for register, width in zip(registers, sizes, strict=True))
        code = reads + vector(Op.HASH, 0, 0, *registers)
        if retain:
            code += b"".join(vector(Op.JOIN, STACK_DEST, *registers[offset:offset + 2])
                             for offset in range(0, len(registers), 2))
        return code

    count, tail = divmod(length, CHUNK_BYTES)
    if not 1 <= count <= 255:
        raise ValueError("coefficient vector outside the measured loop profile")
    return (policy_const(0, seed(length)) + repeat(count, hash_chunk(CHUNK_BYTES))
            + (hash_chunk(tail) if tail else b""))


def measure_transcript(reference, receipt, seal, coefficients):
    """Substitute only the DEEP commitment when replaying the existing seal."""
    baseline = {}
    reference.verify_receipt(receipt, seal, baseline)
    old_digest = sha256(coefficients).digest()
    new_digest = commitment(coefficients)
    commit_index, = (i for i, digest in enumerate(baseline["commits"]) if digest == old_digest.hex())
    if old_digest == new_digest:
        raise ValueError("expected the new transcript commitment to differ")

    alternative = {}
    sampled = []
    changed = False

    class RecordingRng(reference.Rng):
        def random_bits(self, bits):
            value = super().random_bits(bits)
            sampled.append(value)
            return value

    class ChainedIOP(reference.ReadIOP):
        def __init__(self, proof, trace):
            super().__init__(proof, trace)
            self.rng = RecordingRng()

        def commit(self, digest):
            nonlocal changed
            if len(self.trace.get("commits", ())) == commit_index:
                if digest != old_digest:
                    raise ValueError("different coefficient commitment at the selected position")
                changed = True
                digest = new_digest
            super().commit(digest)

    with patch.object(reference, "ReadIOP", ChainedIOP):
        try:
            reference.verify_receipt(receipt, seal, alternative)
        except reference.VerifyError as error:
            rejection = str(error)
        else:
            raise ValueError("the old proof passed with the new commitment")
    first_query = baseline["queries"][0]["pos"]
    if (not changed or alternative["z"] != baseline["z"] or alternative["fri_mix"] == baseline["fri_mix"]
            or not sampled or first_query == sampled[0]):
        raise ValueError("unexpected transcript changes")
    return {
        "old_commitment": old_digest.hex(),
        "chained_commitment": new_digest.hex(),
        "first_query_original": first_query,
        "first_query_chained": sampled[0],
        "old_seal_rejected_under_chained_commitment": rejection,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--c-library", type=Path, help="also require C interpreter agreement")
    parser.add_argument("--out", type=Path, help="write the commitment measurement as JSON")
    args = parser.parse_args()

    upstream = args.upstream / "risc0-succinct"
    sys.path.insert(0, str(upstream / "tools"))
    import reference
    from witness import Layout, split_seal

    seal = (upstream / "fixtures/seal.bin").read_bytes()
    receipt = json.loads((upstream / "fixtures/receipt.json").read_text())
    coefficients = split_seal(seal, Layout(reference.TapSet(reference.load_circuit())))["coeff"]
    code = program(len(coefficients))
    check = emit(Op.VERIFY_EQUAL, 0, LITERAL, 32) + commitment(coefficients)
    checked = code + check
    spend = make_spend(checked)
    vm = None
    if args.c_library:
        sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "interpreter"))
        from conformance import Differential

        vm = Differential(args.c_library, use_openssl=False, native_curve=False)
    run = vm.execute if vm else execute_register
    try:
        result = run(checked, [coefficients], spend.control_block, sighash_context=spend.context)

        # A full verifier needs the coefficients again. Preserve them in
        # 488-byte cells while hashing, then drain only for this test leaf.
        retained = program(len(coefficients), retain=True)
        cell_bytes = 2 * READ_BYTES
        cells = [coefficients[offset:offset + cell_bytes]
                 for offset in range(0, len(coefficients), cell_bytes)]
        drain = repeat(len(cells), policy_op(PolicyOp.TAKE, 0, EMPTY))
        retained_check = retained + check + drain
        retained_spend = make_spend(retained_check)
        retained_result = run(retained_check, [coefficients], retained_spend.control_block,
                              sighash_context=retained_spend.context)
        drain_work = 1 + ((3 + 7) // 8) + sum(1 + (len(cell) + 7) // 8 for cell in cells)

        for invalid in (bytes([coefficients[0] ^ 1]) + coefficients[1:],
                        coefficients[:-1], coefficients + b"\0"):
            try:
                run(checked, [invalid], spend.control_block, sighash_context=spend.context)
            except ScriptFailure:
                continue
            raise ValueError("coefficient mutation passed the commitment check")
    finally:
        if vm:
            vm.close()
    report = {
        "coefficient_bytes": len(coefficients),
        "chunk_bytes": CHUNK_BYTES,
        "commitment_program_bytes": len(code),
        "program_bytes_with_digest_check": len(checked),
        "original_sha256_compression_blocks": (len(coefficients) + 9 + 63) // 64,
        **asdict(result),
        "retained": {
            "commitment_program_bytes": len(retained),
            "result_cells": len(cells),
            "commitment_and_check_work": retained_result.budget_spent - drain_work,
        },
        **measure_transcript(reference, receipt, seal, coefficients),
        "interpreters": ["Python", "C"] if vm else ["Python"],
    }
    output = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
