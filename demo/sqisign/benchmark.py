"""Replay a complete SQIsign RegScript spend with a benchmark-only tick budget."""

import argparse
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from rv_runner import build_runner

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fips205_spend import make_p2mr_transaction
from p2mr_transport import FOUR_H, encode_program, wire
from register_validation import RegisterInput
from register_vm import DEQUE_LEAF_VERSION
from script_vm import serialize_witness


def signed_fixture(code, signature):
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    return dict(spent_script_hex=tx.context.input_scriptpubkey.hex(),
                sighash_hex=tx.context.digest(code, 0xffffffff).hex(),
                decoded_sha256=sha256(code).hexdigest(),
                program_item_hex=encode_program(code).hex(),
                signature_hex=signature.hex())


def rebuild(source, directory):
    from rv_image import build
    from rv_leaf import compile_leaf
    from rv_vector import kat_key, sign

    directory.mkdir(parents=True, exist_ok=True)
    elf = directory / "verify.elf"
    build(source.resolve(), elf)
    code = compile_leaf(elf, kat_key(source)[0])
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    digest = tx.context.digest(code, 0xffffffff)
    fixture = signed_fixture(code, sign(source, directory / "signer", digest))
    path = directory / "spend.json"
    path.write_text(json.dumps(fixture, indent=2) + "\n")
    print(f"Wrote {path}", flush=True)
    return fixture


def export_listing(binary, output):
    """Disassemble a benchmark leaf with the playground's canonical grammar."""
    js = """import {disassemble} from './web/editor/assembly.mjs';
            import {readFileSync, writeFileSync} from 'node:fs';
            writeFileSync(process.argv[2], disassemble(readFileSync(process.argv[1]), 0xda));"""
    subprocess.run(["node", "--input-type=module", "-e", js, binary.resolve(), output.resolve()],
                   cwd=HERE.parents[1], check=True)


def benchmark(fixture, runner, directory, args):
    item = bytes.fromhex(fixture["program_item_hex"])
    if item[:1] != FOUR_H:
        raise ValueError("expected a tagged 4HALF program")
    code = wire.decode(item[1:])
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    if (sha256(code).hexdigest() != fixture["decoded_sha256"] or
            tx.context.input_scriptpubkey.hex() != fixture["spent_script_hex"]):
        raise ValueError("fixture program or spent output mismatch")
    signature = bytes.fromhex(fixture["signature_hex"])
    witness = (signature, item, tx.control_block)
    size, resolved = RegisterInput(tx.context, witness).resolve()
    if resolved != code or len(signature) != 200:
        raise ValueError("invalid witness")
    digest = tx.context.digest(code, 0xffffffff)
    if digest.hex() != fixture["sighash_hex"]:
        raise ValueError("fixture digest mismatch")

    print(f"Program {len(code):,} raw bytes, {len(item):,} tagged 4HALF bytes; "
          f"signature {len(signature)} bytes; full witness {size:,} bytes.", flush=True)
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        binary = args.export / "sqisign.regbin"
        binary.write_bytes(code)
        export_listing(binary, args.export / "sqisign.reg")
        (args.export / "sqisign.tx").write_bytes(tx.serialize(serialize_witness(witness)))
    program = directory / "program.bin"
    stream = directory / "signature.bin"
    program.write_bytes(code)

    def run(label, sig, message, limit):
        stream.write_bytes(sig)
        result = subprocess.run([runner, program, stream, message.hex(), str(limit)],
                                stdout=subprocess.PIPE, text=True)
        if result.returncode not in (0, 1):
            raise RuntimeError(f"runner exited {result.returncode}")
        receipt = json.loads(result.stdout)
        if receipt["accepted"] != (result.returncode == 0):
            raise RuntimeError("inconsistent native VM receipt")
        print(f"{label}: {result.stdout.strip()}", flush=True)
        return receipt

    if not run("Signed spend", signature, digest, args.ticks)["accepted"]:
        return False
    if args.checks:
        changed_tx = replace(tx.context, lock_time=tx.context.lock_time + 1)
        changed_sig = bytearray(signature)
        changed_sig[82] ^= 1  # Change the first response scalar, preserving the signature length.
        for label, sig, msg in (("Changed locktime", signature, changed_tx.digest(code, 0xffffffff)),
                                ("Changed signature", changed_sig, digest)):
            receipt = run(label, sig, msg, args.ticks)
            if receipt["accepted"] or receipt["exhausted"]:
                raise RuntimeError(f"{label} did not produce a verified rejection")
        cap = run("Block cap", signature, digest, 16_000_000)
        if cap["accepted"] or not cap["exhausted"]:
            raise RuntimeError("expected exhaustion of the current block budget")
    return True


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--ticks", type=int, default=10_000_000_000, help="VM tick limit (default 10 billion)")
    cli.add_argument("--checks", action="store_true", help="also run changed locktime, changed signature and block cap")
    cli.add_argument("--export", type=Path, help="write assembly, decoded program and serialized transaction (requires Node.js)")
    cli.add_argument("--rebuild-from", type=Path, metavar="SOURCE", help="regenerate and sign from pinned upstream source")
    cli.add_argument("--build-dir", type=Path, default=HERE.parents[1] / "build/sqisign")
    args = cli.parse_args()
    if not 0 < args.ticks < 1 << 64:
        cli.error("--ticks must be a positive uint64")
    directory = args.build_dir.resolve()
    fixture = (rebuild(args.rebuild_from, directory) if args.rebuild_from else
               json.loads((HERE / "rv_fixture/spend.json").read_text()))
    runner = build_runner(directory)
    with TemporaryDirectory(dir=directory) as tmp:
        return 0 if benchmark(fixture, runner, Path(tmp), args) else 1


if __name__ == "__main__":
    sys.exit(main())
