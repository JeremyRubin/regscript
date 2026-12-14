"""Time the saved Stwo spends in the two native interpreters on one machine."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

GSR_COMMIT = "d2799052604eb138c5a79acf88514a0c8b07f4ef"
MACRO_NODE = "1ef816318a879fa3ef0746ad89460789c658d9e2"
MACRO_OPT_NODE = "8d5890cc87ea4fa5cf28d080e87f9c1a91232883"
MACRO_COMPARISON = "25e9c3d67e4e99d47406d2f9e215657fa7353718"
CORE_LIBRARIES = (
    "lib/libbitcoin_common.a",
    "lib/libbitcoin_consensus.a",
    "lib/libbitcoin_util.a",
    "lib/libbitcoin_clientversion.a",
    "lib/libbitcoin_crypto.a",
    "src/secp256k1/lib/libsecp256k1.a",
    "src/univalue/libunivalue.a",
)


def check_commit(source, *allowed):
    actual = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
    if actual not in allowed:
        raise ValueError(f"expected {source} at one of {allowed}")
    return actual


def macro_spend(mined_spend, comparison, node, out, p2mr=None):
    check_commit(comparison, MACRO_COMPARISON)
    sys.path[:0] = [str(comparison / "risc0-succinct/tools"), str(node / "test/functional")]
    from compress import compress
    from test_framework.messages import tx_from_hex
    from test_framework.script import CScript, OP_2, taproot_construct

    profile = json.loads((comparison / "recursive-stwo/profiles/bws-v1.json").read_bytes())
    script, _ = compress(bytes.fromhex(profile["compiled"]["script"]))
    if sha256(script).hexdigest() != "52c2294a60dd9309036e0c448fd33e8832605eadd391546a03918b34bd40b950":
        raise ValueError("unexpected macro STWO program")
    tx = tx_from_hex(mined_spend.read_text().strip())
    witness = tx.wit.vtxinwit[0].scriptWitness.stack
    internal_key = witness[-1][1:]
    output = taproot_construct(internal_key, [("verifier", CScript(script), 0xc2)])
    witness[-2:] = [script, bytes([0xc2 | output.negflag]) + internal_key]
    if tx.get_weight() != 269_825:
        raise ValueError("unexpected macro STWO transaction weight")
    out.write_text(tx.serialize().hex() + "\n")
    if p2mr:
        from routines.replay import build_encoder, encode_program
        wire = encode_program(script, build_encoder(out.parent), out.parent)
        tx.vout[0].scriptPubKey = CScript([OP_2, output.merkle_root])
        witness[-2:] = [wire, b"\xc3"]
        if tx.get_weight() != 250_067:
            raise ValueError("unexpected P2MR macro STWO transaction weight")
        p2mr.write_text(tx.serialize().hex() + "\n")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="checkout containing the GSR Stwo spend")
    parser.add_argument("gsr_source", type=Path, help="pinned GSR Bitcoin source")
    parser.add_argument("gsr_build", type=Path, help="CMake build with bitcoin-util built")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--macro-reference", type=Path,
                        help="use the public macro GSR node and its pinned regscript-comparison checkout")
    parser.add_argument("--gsr-p2mr", action="store_true",
                        help="also verify the macro GSR proof under the same experimental P2MR transport")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--streaming", type=Path, help="include the spends from streaming_replay.py")
    mode.add_argument("--lookback", type=Path, help="time the spends from lookback_replay.py")
    mode.add_argument("--transport", type=Path, help="time the spends from transport_replay.py")
    mode.add_argument("--routines", type=Path, help="time the spends from routines/replay.py")
    mode.add_argument("--release", type=Path, help="time the routine spend from routines/release_replay.py")
    args = parser.parse_args()

    nodes = (MACRO_NODE, MACRO_OPT_NODE) if args.macro_reference else (GSR_COMMIT,)
    commit = check_commit(args.gsr_source, *nodes)
    if args.gsr_p2mr and (not args.routines or commit != MACRO_OPT_NODE):
        parser.error("--gsr-p2mr requires --routines and --macro-reference with the optimized GSR pin")
    study = Path(__file__).resolve().parent
    repository = study.parents[1]
    build = repository / "build"
    fixtures = {"regscript_wide": build / "stwo-compressed", "regscript_flat": build / "stwo-flat-long"}
    if args.streaming:
        streaming = {path.parent.name: path.parent for path in sorted(args.streaming.glob("*/report.json"))}
        if not streaming:
            raise ValueError("streaming directory contains no replay reports")
        fixtures.update(streaming)
    saved = args.lookback or args.transport or args.routines
    if args.release:
        fixtures = {"routine_release": args.release}
    elif saved:
        fixtures = {path.parent.name: path.parent for path in sorted(saved.glob("*/report.json"))}
        if not fixtures:
            raise ValueError(f"{saved} contains no replay reports")
    with TemporaryDirectory(prefix="stwo-native-bench-") as directory:
        workspace = Path(directory)
        if args.release:
            library = workspace / "libregister.so"
            subprocess.run(["make", "-C", str(repository / "interpreter"), f"BUILD={workspace}", str(library)],
                           check=True)
        elif args.routines:
            from routines.build import build_routines
            library = build_routines(study, workspace)
        elif args.transport:
            from transport_replay import build_transport
            library = build_transport(study, workspace)
        else:
            from wide_replay import build_interpreter
            library = build_interpreter(study, workspace, repeat_mode="wide", compressed=True,
                                        streaming=args.streaming is not None, lookback=args.lookback is not None)
        includes = (repository / "interpreter", args.gsr_source / "src", args.gsr_build / "src",
                    args.gsr_source / "src/univalue/include")
        linker = ["-ldl"] if sys.platform.startswith("linux") else []
        defines = ["-DRS_BENCH_GSR_P2MR"] if args.gsr_p2mr else []
        binary = workspace / "native_bench"
        subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++20", "-O2",
                        *shlex.split(os.environ.get("CXXFLAGS", "")),
                        *defines, *(f"-I{path}" for path in includes),
                        str(study / "native_bench.cpp"),
                        *(str(args.gsr_build / path) for path in CORE_LIBRARIES),
                        *linker, *shlex.split(os.environ.get("LDFLAGS", "")), "-o", str(binary)], check=True)
        spend = args.upstream / "recursive-stwo/reports/spend.hex"
        p2mr = workspace / "macro-p2mr.hex" if args.gsr_p2mr else None
        if args.macro_reference:
            macro = workspace / "macro.hex"
            macro_spend(spend, args.macro_reference, args.gsr_source, macro, p2mr)
            spend = macro
        output = subprocess.check_output([str(binary), str(spend), str(library), *([str(p2mr)] if p2mr else []),
                                         *(arg for name, path in fixtures.items()
                                           for arg in (name, str(path / "spend.hex")))], text=True)
        report = json.loads(output)
    if report["gsr"]["work"] != (1_327_381_156 if args.macro_reference else 1_399_895_948):
        raise ValueError("GSR replay does not match the published varops count")
    if args.macro_reference:
        report["gsr_macro"] = report.pop("gsr")
        report["gsr_comparison_commit"] = MACRO_COMPARISON
    if args.gsr_p2mr:
        macro = report["gsr_p2mr"]
        if macro["work"] != report["gsr_macro"]["work"] or macro["program_bytes"] != 24_619:
            raise ValueError("P2MR macro GSR differs from the pinned comparison")
        encoded = report["encoded"]
        if encoded["program_bytes"] >= macro["program_bytes"] or encoded["transaction_weight"] >= macro["transaction_weight"]:
            raise ValueError("routine spend missed its program size or transaction weight target")
    for name, fixture in fixtures.items():
        metrics = json.loads((fixture / "report.json").read_text())
        expected = metrics["work"] if args.release else metrics["regscript"]["budget_spent"]
        if report[name]["work"] != expected:
            raise ValueError(f"{name} replay does not match its work count")
    report["gsr_commit"] = commit
    formatted = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(formatted)
    print(formatted, end="")


if __name__ == "__main__":
    main()
