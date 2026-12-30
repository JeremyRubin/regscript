"""Sign for an experimental routine leaf and replay its actual P2MR commitment."""
from argparse import ArgumentParser
import ctypes
from contextlib import closing
import json
from pathlib import Path
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "demo"), str(ROOT / "interpreter")]

from conformance import Authenticate, Differential, Host, Result, Sighash, Span, Verifier
from fips205_adapter import generate_keypair, sign, verify
from fips205_spend import make_p2mr_transaction
from register_stream import witness_stream
from script_vm import serialize_witness


def native_spend(vm, tx, program, stream):
    host = Host(tx.context)
    services = Verifier()
    services.version, services.lock_time = tx.context.version, tx.context.lock_time
    services.sequence = int.from_bytes(tx.context.input_sequence, "little")
    services.authenticate = host.callback(Authenticate, host.authenticate)
    services.sighash = host.callback(Sighash, host.sighash)
    services.chain, services.digest = vm.chain, vm.digest
    items = [stream, program, tx.control_block]
    wire = (Span * len(items))(*map(Span.of, items))
    receipt = Result()
    accepted = vm.verify(services, wire, ctypes.byref(receipt))
    if host.error:
        raise host.error
    return accepted, receipt, serialize_witness(items)


def fresh_spend(variant):
    from hash_routines import VARIANTS, compile_program
    from hash_routines_native import stage

    private, public = generate_keypair()
    version, program = compile_program(public, variant)
    tx = make_p2mr_transaction(program, leaf_version=version,
                               sibling_hash=None, output_scriptpubkey=None)
    message = tx.context.digest(program, 0xffffffff)
    signature = sign(private, message)
    if not verify(public, message, signature):
        raise ValueError("independent FIPS verification rejected the freshly signed transaction")
    stream = witness_stream(public, signature)

    with TemporaryDirectory() as tmp:
        staged = Path(tmp) / "interpreter"
        range_loop = next(v.chain == "range" for v in VARIANTS if v.name == variant)
        stage(staged, range_loop=range_loop)
        flags = check_output(["pkg-config", "--cflags", "--libs", "libcrypto"], text=True).split()
        library = staged / "libprefix.so"
        run(["cc", "-std=c11", "-O2", "-fPIC", "-shared", "-o", str(library),
             "verify.c", "workspace.c", "memory.c", "values.c", "hash.c", "policy.c", "pages.c", "host.c",
             "openssl_hash.c", *flags], cwd=staged, check=True)
        with closing(Differential(library, True, False)) as vm:
            accepted, result, witness = native_spend(vm, tx, program, stream)
            if not accepted or not result.dispatches:
                raise ValueError("experimental C verifier rejected the signed spend")
            altered = stream[:-1] + bytes([stream[-1] ^ 1])
            if native_spend(vm, tx, program, altered)[0]:
                raise ValueError("altered signature accepted")
            changed_tx = make_p2mr_transaction(program, leaf_version=version,
                                                sibling_hash=None, output_scriptpubkey=b"\\x51")
            if (changed_tx.context.digest(program, 0xffffffff) == message
                    or native_spend(vm, changed_tx, program, stream)[0]):
                raise ValueError("signature failed to bind the transaction output")
            if native_spend(vm, tx, program + b"\\x02", stream)[0]:
                raise ValueError("altered program passed commitment authentication")
    return dict(program_bytes=len(program), witness_bytes=len(witness),
                dispatches=result.dispatches, hashes=result.hash_calls,
                work=result.spent, remaining=result.remaining,
                signature_bytes=len(signature))


if __name__ == "__main__":
    from hash_routines import VARIANTS
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=[v.name for v in VARIANTS], default="both_shared", nargs="?")
    print(json.dumps(fresh_spend(parser.parse_args().variant), indent=2))
