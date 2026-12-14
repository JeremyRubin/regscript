"""Compare static hash reservations with native digest preimages on authenticated inputs."""

import argparse
from contextlib import closing
import ctypes as C
import json
from pathlib import Path
from unittest.mock import patch

from corpus import signed_fixtures
from conformance import Chain, Differential, Digest
from fips205_spend import make_p2mr_transaction
from register_deque import deque_program
from register_fips205 import emit
from register_vm import DEQUE_LEAF_VERSION, Op, PolicyOp, policy_op


def reservation(library, program):
    scan = library.study_hash_work
    scan.restype = C.c_bool
    word = C.POINTER(C.c_uint32)
    scan.argtypes = [C.c_void_p, C.c_size_t, word, word]
    normalized, hash_work = C.c_uint32(), C.c_uint32()
    if not scan(program, len(program), C.byref(normalized), C.byref(hash_work)):
        raise ValueError("static hash analysis rejected the program")
    return normalized.value, hash_work.value


def measure(release, program, stream, tx):
    """Observe script digests. Leaf authentication and transaction sighashes have separate callbacks."""
    algorithms = ("sha256", "sha1", "ripemd160")
    blocks = dict.fromkeys(algorithms, 0)
    calls = 0
    openssl = release.digest

    def counted(user, kind, parts, count, output):
        nonlocal calls
        length = sum(parts[i].len for i in range(count))
        blocks[algorithms[kind]] += (length + 9 + 63) // 64
        calls += 1
        return openssl(user, kind, parts, count, output)

    # Route CHAIN through the release's ordinary digest implementation so
    # the callback sees the complete preimage of every logical round.
    with patch.object(release, "chain", Chain()), patch.object(release, "digest", Digest(counted)):
        receipt = release.execute(program, [stream], tx.control_block,
                                  sighash_context=tx.context, annex=tx.context.annex)
    assert (calls, sum(blocks.values())) == (receipt.hash_calls, receipt.hash_compression_blocks)
    return receipt, blocks


def compare(library, release, program, stream, tx):
    receipt, blocks = measure(release, program, stream, tx)
    normalized, reserved = reservation(library, program)
    observed = blocks["sha256"] + blocks["sha1"] + 7 * blocks["ripemd160"]
    assert observed <= reserved, (blocks, observed, reserved)
    return receipt, dict(blocks=blocks, observed_hash_work=observed, reserved_hash_work=reserved,
                         reserved_normalized_ops=normalized)


def digest_controls(library, release):
    # At 56 bytes the padding spills into a second block. The second
    # stage of either double hash always starts with a fresh 32-byte digest.
    result = {}
    for op, stages in ((PolicyOp.SHA1, ("sha1",)), (PolicyOp.RIPEMD160, ("ripemd160",)),
                       (PolicyOp.HASH256, ("sha256", "sha256")), (PolicyOp.HASH160, ("sha256", "ripemd160"))):
        for size in (55, 56):
            program = deque_program([], emit(Op.READ, 0, size) + policy_op(op, 1, 0))
            tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
            _, row = compare(library, release, program, bytes(size), tx)
            expected = dict(sha256=0, sha1=0, ripemd160=0)
            expected[stages[0]] += 1 if size == 55 else 2
            if len(stages) == 2:
                expected[stages[1]] += 1
            assert row["blocks"] == expected
            result[f"{op.name}-{size}"] = row
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library_dir", type=Path, help="candidate.so and baseline.so from build.py")
    parser.add_argument("--stwo-batch", type=Path)
    parser.add_argument("--stwo-plain-call", type=Path)
    parser.add_argument("--stwo-diagnostic", type=Path)
    parser.add_argument("--finney-file", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    library = C.CDLL(str((args.library_dir / "candidate.so").resolve()))
    cases = signed_fixtures(args.stwo_batch, args.stwo_plain_call, args.stwo_diagnostic, args.finney_file)
    rows = {}
    with closing(Differential(args.library_dir / "baseline.so", True, True)) as release:
        controls = digest_controls(library, release)
        for fixture in cases:
            receipt, row = compare(library, release, fixture.program, fixture.stream, fixture.tx)
            assert (receipt.decoded_positions, receipt.budget_spent) == (fixture.dispatches, fixture.work)
            rows[fixture.name] = row
    print(json.dumps(dict(fixtures=rows, controls=controls), indent=2))


if __name__ == "__main__":
    main()
