"""Replay raw and compressed presentations of one authenticated WIDEREPEAT leaf."""
from argparse import ArgumentParser
from bisect import bisect_left
from contextlib import closing
import ctypes as C
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
from shutil import copy2
import subprocess
import sys
from tempfile import TemporaryDirectory

PROGRAM_HASH = "76c5c0b742f9f982a9c696fae4691a7bd1e1cac68dc92c891ae241e78cc83839"


def build_transport(study, workspace):
    from wide_replay import stage_interpreter

    staged = stage_interpreter(study, workspace, repeat_mode="wide", compressed=False)
    copy2(study / "transport/codec.h", staged)
    subprocess.run(["patch", "-s", "-p1", "-i", str(study / "transport/auth.patch")],
                   cwd=workspace, check=True)
    subprocess.run(["make", "-C", str(staged), "build/libregister.so"], check=True)
    return staged / "build/libregister.so"


def transport_spend(leaf, annex=None):
    from fips205_spend import make_p2mr_transaction
    from register_vm import STACK_LEAF_VERSION

    return make_p2mr_transaction(leaf, annex, leaf_version=STACK_LEAF_VERSION,
                                 sibling_hash=None, output_scriptpubkey=None)


def check_spend(vm, transaction, wire, stream, *, decoded=None):
    from conformance import (Digest, Host, HostServices, Result, Schnorr, Span, StatusAuthenticate,
                             StatusDomain, StatusSighash, python_digest)
    from script_vm import serialize_witness

    host = Host(transaction.context)
    attempts = []

    def authenticate(user, candidate, control, annex):
        attempts.append(candidate.len)
        return host.authenticate(user, candidate, control, annex)

    context = transaction.context
    services = HostServices(user=None, version=context.version, lock_time=context.lock_time,
                            sequence=int.from_bytes(context.input_sequence, "little"),
                            authenticate=host.callback(StatusAuthenticate, authenticate),
                            sighash=host.callback(StatusSighash, host.sighash),
                            domain=host.callback(StatusDomain, host.domain),
                            digest=host.callback(Digest, python_digest),
                            schnorr=host.callback(Schnorr, host.schnorr))
    witness = [stream, wire, transaction.control_block]
    if transaction.context.annex is not None:
        witness.append(transaction.context.annex)
    spans = (Span * len(witness))(*map(Span.of, witness))
    result = Result()
    program = None if decoded is None else Span.of(decoded)
    status = vm.lib.rs_verify_spend(vm.workspace, services, spans, len(witness), program, result)
    if host.error:
        raise host.error
    if status not in (0, 1):
        raise RuntimeError("C verification host error")
    return status == 1, attempts, host.program, result.report(), serialize_witness(witness)


def replay_presentations(vm, tx, program, encoded, proof, out, expected=None):
    from register_vm import register_work_budget
    from transport.stream import decode

    streamed = sha256()
    rule_count = decode(encoded, streamed.update)
    if streamed.digest() != sha256(program).digest():
        raise ValueError("streaming decoder disagrees with the compiled STWO verifier")
    reports = {}
    for name, wire, expected_attempts in (
        ("raw", program, [len(program)]), ("encoded", encoded, [len(encoded), len(program)]),
    ):
        valid, attempts, authenticated, result, witness = check_spend(vm, tx, wire, proof)
        if not valid or attempts != expected_attempts or authenticated != program:
            raise ValueError(f"{name} failed to authenticate and execute the pinned leaf")
        counters = (result.budget_spent, result.decoded_positions, result.hash_calls,
                    result.hash_compression_blocks)
        if expected is None:
            expected = counters
        if counters != expected or counters[2:] != (9_491, 16_278):
            raise ValueError(f"{name} changed STWO execution counters: {counters}")
        if result.budget_spent + result.budget_remaining != register_work_budget(len(witness)):
            raise ValueError(f"{name} used an incorrect physical-witness work budget")

        transaction = tx.serialize(witness)
        reports[name] = {
            "regscript": asdict(result),
            "program_bytes": len(wire), "proof_and_hint_bytes": len(proof),
            "serialized_witness_bytes": len(witness),
            "transaction_weight": 3 * len(tx.serialize()) + len(transaction),
            "authenticated_program_sha256": sha256(program).hexdigest(),
            "output_program": tx.output_program.hex(),
            "sighash_default": tx.context.digest(authenticated, 0xffffffff).hex(),
            "authentication_input_lengths": attempts,
        }
        if name == "encoded":
            reports[name]["grammar_rules"] = rule_count
        dest = out / name
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "spend.hex").write_text(transaction.hex() + "\n")
        (dest / "report.json").write_text(json.dumps(reports[name], indent=2) + "\n")

    return reports


def replay(vm, upstream, encoded, out):
    from query_loop import compile_query_loop
    from replay import upstream_fixture
    from script_vm import serialize_witness

    profile, chunks, _ = upstream_fixture(upstream)
    program = compile_query_loop(profile, page_bytes=128, read_loops=True)[0]
    if sha256(program).hexdigest() != PROGRAM_HASH:
        raise ValueError("unexpected decoded STWO verifier")
    proof = b"".join(chunks)
    tx = transport_spend(program)
    reports = replay_presentations(vm, tx, program, encoded, proof, out,
                                   expected=(990_263, 363_247, 9_491, 16_278))

    # Raw authentication wins even when the initial byte is the codec identifier.
    # This byte is a READ instruction, followed by SUCCESS on an instruction boundary.
    marker = bytes.fromhex("0200f0")
    valid, attempts, _, _, _ = check_spend(vm, transport_spend(marker), marker, b"")
    if not valid or attempts != [len(marker)]:
        raise ValueError("raw leaf resembling the compressed envelope failed")
    for wire, stream, transaction in (
        (encoded[:-1], proof, tx),
        (encoded + b"\0", proof, tx),
        (encoded, proof, transport_spend(marker)),
        (encoded, bytes([proof[0] ^ 1]) + proof[1:], tx),
        (encoded[:1] + (4_000_001).to_bytes(4, "little") + encoded[5:], proof, tx),
    ):
        if check_spend(vm, transaction, wire, stream)[0]:
            raise ValueError("native replay accepted a malformed presentation or incorrect proof")
    # Approach the ratio bound on the actual compressed presentation. The truncated
    # proof cannot execute, but the second TapLeaf authentication exposes admission.
    min_witness = (len(program) + 15) // 16
    proof_prefix = bisect_left(range(len(proof) + 1), min_witness,
                               key=lambda n: len(serialize_witness([proof[:n], encoded, tx.control_block])))
    if proof_prefix > 0:
        if (check_spend(vm, tx, encoded, proof[:proof_prefix])[1] != [len(encoded), len(program)] or
                check_spend(vm, tx, encoded, proof[:proof_prefix - 1])[1] != [len(encoded)]):
            raise ValueError("incorrect 16 W compressed admission boundary")
    print(json.dumps(reports, indent=2))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="the pinned gsr-stark-verifier checkout")
    parser.add_argument("encoded", type=Path, help="complete candidate program item including its header")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    study = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="stwo-transport-") as temp:
        workspace = Path(temp)
        library = build_transport(study, workspace)
        sys.path[:0] = list(map(str, (workspace / "demo", workspace / "interpreter", study.parents[1] / "demo")))
        from conformance import Differential
        with closing(Differential(library, use_openssl=False, native_curve=False)) as vm:
            replay(vm, args.upstream, args.encoded.read_bytes(), args.out)


if __name__ == "__main__":
    main()
