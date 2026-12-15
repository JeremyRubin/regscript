"""Compare complete FIPS programs on one proof, then sign each changed leaf."""
from argparse import ArgumentParser
from contextlib import ExitStack
import ctypes as C
import json
from pathlib import Path
import platform
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "demo"), str(ROOT / "interpreter"), str(HERE.parent)]

from conformance import Authenticate, Differential, Host, Result, Sighash, Span, Verifier
from current import compile_program
from fips205_adapter import generate_keypair, sign, verify
from fips205_spend import make_p2mr_transaction
from hash_routines_native import measure
from midstate import build_native, controls
from packing import Encoders
from register_stream import witness_stream
from register_vm import DEQUE_LEAF_VERSION, register_work_budget
from script_vm import witness_size
from transcript import reference_info


def transaction(code, **kwargs):
    return make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, **kwargs)


def receipt(machine, code, stream, tx, *, frozen=None):
    ctx = tx.context
    host = Host(ctx)

    def fixed(_, flag, site, out):
        assert flag == 0 and site == 0xffffffff
        C.memmove(out, frozen, 32)
        return True

    services = Verifier(None, ctx.version, ctx.lock_time, int.from_bytes(ctx.input_sequence, "little"),
                        host.callback(Authenticate, host.authenticate),
                        host.callback(Sighash, fixed if frozen is not None else host.sighash),
                        machine.digest, machine.chain, machine.domain, machine.schnorr)
    items = [stream, code, tx.control_block]
    if ctx.annex is not None:
        items.append(ctx.annex)
    wire = (Span * len(items))(*(Span.of(item) for item in items))
    result = Result()
    ok = machine.verify(services, wire, C.byref(result))
    if host.error is not None:
        raise host.error
    if ok:
        return {key: getattr(result, key) for key, _ in Result._fields_}
    return None


def sign_and_check(machine, code, private, key):
    # These independent positive/negative controls use another message for
    # each changed commitment. Fund them independently of its WOTS digits.
    funding = b"\x50" + bytes(8191)
    tx = transaction(code, annex=funding)
    msg = tx.context.digest(code, 0xffffffff)
    signature = sign(private, msg)
    assert verify(key, msg, signature)
    stream = witness_stream(key, signature)
    assert receipt(machine, code, stream, tx)
    for i in (128, len(stream) - 1):
        changed = stream[:i] + bytes([stream[i] ^ 1]) + stream[i + 1:]
        assert receipt(machine, code, changed, tx) is None
    assert receipt(machine, code + b"\xf0", stream, tx) is None
    other = transaction(code, annex=funding, output_scriptpubkey=b"\x52")
    assert other.context.digest(code, 0xffffffff) != msg
    assert receipt(machine, code, stream, other) is None


def fixture(code, stream, tx, digest, remaining):
    ctx = tx.context
    fields = (code.hex(), stream.hex(), tx.control_block.hex(), "", digest.hex(),
              str(ctx.version), str(ctx.lock_time), str(int.from_bytes(ctx.input_sequence, "little")),
              "normal", str(remaining), "")
    return "\n".join(fields).encode()


def matrix():
    for midstate in (False, True):
        for chain in ("native", "guard", "chunks", "chunks-inline", "tree"):
            for path in ("native", "shared", "inline", "shared-table", "inline-table"):
                yield (("midstate" if midstate else "current") + "/" + chain + "/" + path,
                       dict(midstate=midstate, lower_chain=chain != "native", lower_path=path != "native",
                            chain_strategy="guard" if chain == "native" else chain,
                            path_strategy="shared" if path == "native" else path))


def compare(directory, iterations, batches):
    stock = directory / "stock"
    run(["make", "-s", "-C", ROOT / "interpreter", f"BUILD={stock}", "native", "bench"], check=True)
    mid_bench, mid_lib = build_native(directory / "midstate")
    cached_bench = mid_bench.with_name("midstate-cached-bench")
    for binary in (mid_bench, cached_bench):
        controls(binary)
    encoders = Encoders(directory)
    vector = json.loads((ROOT / "demo/vectors/fips205_deque_spend.json").read_text())
    key = bytes.fromhex(vector["public_key_hex"])
    sample = vector["unpadded"]
    digest = bytes.fromhex(sample["sighash_hex"])
    stream = witness_stream(key, bytes.fromhex(sample["signature_hex"]))
    original = bytes.fromhex(vector["program_hex"])
    assert compile_program(key) == original
    private, fresh_key = generate_keypair()
    rows, fixtures, binaries = {}, {}, {}
    with ExitStack() as stack:
        machines = [Differential(lib, True, True) for lib in (stock / "libregister_native.so", mid_lib)]
        for machine in machines:
            stack.callback(machine.close)
        assert receipt(machines[0], original, stream, transaction(original))["spent"] == sample["work"]
        for name, options in matrix():
            mid = options["midstate"]
            machine = machines[mid]
            code = compile_program(key, **options)
            twin = compile_program(key, semantic_twin=True, **options)
            tx = transaction(code)
            result = receipt(machine, code, stream, tx, frozen=digest)
            assert result is not None, name
            info = reference_info(code, twin, stream, digest)
            for field in ("dispatches", "hash_calls"):
                assert info[field] == result[field], (name, field)
            assert info["release_ticks"] == result["spent"], name
            assert info["logical_blocks"] == result["hash_blocks"], name
            lengths = encoders.sizes(code)
            paper = min(lengths["raw"], lengths["framed_lz4"])
            alt = min(lengths["raw"], lengths["four_h"])
            draft_witness, alternate_witness = (
                witness_size([stream, bytes(n), tx.control_block]) for n in (paper, alt))
            for physical in (draft_witness, alternate_witness):
                assert len(code) <= min(4_000_000, 16 * physical), name
                assert result["spent"] <= register_work_budget(physical), name
            rows[name] = dict(**lengths, draft_item=paper, alternate_item=alt,
                              draft_witness=draft_witness, alternate_witness=alternate_witness,
                              **(result | info))
            fixtures[name] = fixture(code, stream, tx, digest, result["remaining"])
            binaries[name] = mid_bench if mid else stock / "regscript_bench"
            if mid:
                fixtures[name + "/cached"] = fixtures[name]
                binaries[name + "/cached"] = cached_bench
            sign_and_check(machine, compile_program(fresh_key, **options), private, fresh_key)
    assert len({row["transcript_sha256"] for row in rows.values()}) == 1
    timings = measure(fixtures, binaries, iterations, batches)
    for name, row in rows.items():
        row["timing"] = timings[name]
        if name + "/cached" in timings:
            row["cached_timing"] = timings[name + "/cached"]
    return dict(platform=platform.platform(), cpu=platform.machine(), compiler=check_output(
        ["cc", "--version"], text=True).splitlines()[0], openssl=check_output(
        ["pkg-config", "--modversion", "libcrypto"], text=True).strip(),
        batches=batches, iterations=iterations, rows=rows)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "fips-results.json")
    parser.add_argument("--iterations", type=int, default=128)
    parser.add_argument("--batches", type=int, default=9)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        data = compare(Path(tmp), args.iterations, args.batches)
    args.output.write_text(json.dumps(data, indent=2) + "\n")
