"""Measure raw and LZ4 encodings of small RegScript leaves."""
from contextlib import closing
import ctypes as C
import json
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

from wide_replay import build_interpreter


STUDY = Path(__file__).resolve().parent
sys.path[:0] = [str(STUDY.parents[1] / name) for name in ("demo", "interpreter")]

from compressed_vm import COMPRESSED_LEAF_VERSION, pack
from conformance import Authenticate, Differential, Digest, Host, Result, Sighash, Span
from conformance import Verifier, python_digest
from fips205_adapter import generate_keypair, sign
from fips205_reference import XMSS_LAYERS, trace_verify
from fips205_spend import make_p2mr_transaction
from lookback_replay import LOOKBACK_LEAF
from register_fips205 import stack_program
from register_stream import FIPS_FIXED_WORK, witness_stream
from register_vm import STACK_LEAF_VERSION, PolicyOp, policy_op
from script_vm import ScriptFailure, serialize_witness


class Encoder(C.Structure):
    _fields_ = [("positions", C.c_uint32 * 8192), ("previous", C.c_uint16 * 16384)]


def frame(lib, code):
    """Encode one frame using the experiment's wallet encoder."""
    output = C.create_string_buffer(len(code) + 4)
    encode = lib.rs_lookback_frame
    encode.argtypes = [C.POINTER(Encoder), Span, C.c_void_p, C.c_size_t]
    encode.restype = C.c_size_t
    used = encode(C.byref(Encoder()), Span.of(code), output, len(output))
    if not used:
        raise ValueError("could not encode frame")
    return struct.pack("<IB", len(code), 14) + output.raw[:used]


def execute(vm, tx, code, stream):
    host = Host(tx.context)

    def authenticate(_, program, control, annex):
        if annex.len:
            return False
        host.program = program.bytes()
        try:
            tx.context.authenticate_leaf(host.program, control.bytes())
        except ScriptFailure:
            return False
        return True

    verifier = Verifier(None, tx.context.version, tx.context.lock_time,
                        int.from_bytes(tx.context.input_sequence, "little"),
                        host.callback(Authenticate, authenticate), host.callback(Sighash, host.sighash),
                        host.callback(Digest, python_digest))
    items = [stream, code, tx.control_block]
    spans = (Span * len(items))(*map(Span.of, items))
    result = Result()
    valid = vm.verify(verifier, spans, C.byref(result))
    if host.error:
        raise host.error
    if not valid:
        raise ValueError("native verifier rejected the spend")
    return result.report(), serialize_witness(items)


def compare(raw, compressed):
    key, public = generate_keypair()
    check = policy_op(PolicyOp.VERIFY, 0, 0x11)
    programs = {"slh_dsa_128s": stack_program(public), "one_verify": check,
                "six_verifies": check * 6, "thirty_two_verifies": check * 32}
    report = {}
    with (
        closing(Differential(raw, use_openssl=False, native_curve=False)) as plain,
        closing(Differential(compressed, use_openssl=False, native_curve=False)) as lz4,
    ):
        for name, code in programs.items():
            cases = (("raw", plain, STACK_LEAF_VERSION, code),
                     ("whole_lz4", lz4, COMPRESSED_LEAF_VERSION, pack(code)),
                     ("framed_lz4", lz4, LOOKBACK_LEAF, frame(lz4.lib, code)))
            rows = {}
            for mode, vm, leaf, wire in cases:
                tx = make_p2mr_transaction(wire, leaf_version=leaf)
                stream, signature_work = b"", 0
                if name == "slh_dsa_128s":
                    message = tx.context.digest(wire, 0xffffffff)
                    signature = sign(key, message)
                    trace = trace_verify(public, message, signature)
                    if not trace.valid:
                        raise ValueError("invalid SLH-DSA signature")
                    rounds, active = trace.wots_chain_counts(XMSS_LAYERS)
                    signature_work = rounds + active
                    stream = witness_stream(public, signature)
                result, witness = execute(vm, tx, wire, stream)
                work = result.budget_spent - signature_work
                if mode == "raw":
                    execution_work = work
                    positions = result.decoded_positions
                    if signature_work and execution_work != FIPS_FIXED_WORK:
                        raise ValueError("raw SLH-DSA work differs from the published leaf")
                elif result.decoded_positions != positions or work < execution_work:
                    raise ValueError(f"{name} execution differs in {mode}")
                rows[mode] = {"program_bytes": len(wire),
                              "weight": 3 * len(tx.serialize()) + len(tx.serialize(witness)),
                              "budget_spent": result.budget_spent,
                              "budget_remaining": result.budget_remaining,
                              "encoding_work": work - execution_work}
                if mode == "framed_lz4":
                    rows[mode]["raw_frame"] = bool(wire[8] & 0x80)
            report[name] = rows
    return report


def main():
    with TemporaryDirectory(prefix="regscript-compression-tradeoff-") as directory:
        workspace = Path(directory)
        raw_dir, lz4_dir = workspace / "raw", workspace / "lz4"
        raw_dir.mkdir()
        lz4_dir.mkdir()
        raw = build_interpreter(STUDY, raw_dir, repeat_mode="short", compressed=False)
        lz4 = build_interpreter(STUDY, lz4_dir, repeat_mode="wide", compressed=True, lookback=True)
        print(json.dumps(compare(raw, lz4), indent=2))


if __name__ == "__main__":
    main()
