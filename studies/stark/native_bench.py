"""Time the saved Stwo spends in the two native interpreters on one machine."""
from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from wide_replay import build_interpreter
from transport_replay import build_transport


GSR_COMMIT = "d2799052604eb138c5a79acf88514a0c8b07f4ef"
CORE_LIBRARIES = (
    "lib/libbitcoin_common.a",
    "lib/libbitcoin_consensus.a",
    "lib/libbitcoin_util.a",
    "lib/libbitcoin_clientversion.a",
    "lib/libbitcoin_crypto.a",
    "src/secp256k1/lib/libsecp256k1.a",
    "src/univalue/libunivalue.a",
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="checkout containing the GSR Stwo spend")
    parser.add_argument("gsr_source", type=Path, help="pinned GSR Bitcoin source")
    parser.add_argument("gsr_build", type=Path, help="CMake build with bitcoin-util built")
    parser.add_argument("--out", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--streaming", type=Path, help="include the spends from streaming_replay.py")
    mode.add_argument("--lookback", type=Path, help="time the spends from lookback_replay.py")
    mode.add_argument("--transport", type=Path, help="time the spends from transport_replay.py")
    args = parser.parse_args()

    commit = subprocess.check_output(["git", "-C", str(args.gsr_source), "rev-parse", "HEAD"],
                                     text=True).strip()
    if commit != GSR_COMMIT:
        raise ValueError(f"expected GSR Bitcoin at {GSR_COMMIT}")
    study = Path(__file__).resolve().parent
    repository = study.parents[1]
    build = repository / "build"
    fixtures = {"regscript_wide": build / "stwo-compressed", "regscript_flat": build / "stwo-flat-long"}
    if args.streaming:
        streaming = {path.parent.name: path.parent for path in sorted(args.streaming.glob("*/report.json"))}
        if not streaming:
            raise ValueError("streaming directory contains no replay reports")
        fixtures.update(streaming)
    saved = args.lookback or args.transport
    if saved:
        fixtures = {path.parent.name: path.parent for path in sorted(saved.glob("*/report.json"))}
        if not fixtures:
            raise ValueError(f"{saved} contains no replay reports")
    with TemporaryDirectory(prefix="stwo-native-bench-") as directory:
        workspace = Path(directory)
        if args.transport:
            library = build_transport(study, workspace)
        else:
            library = build_interpreter(study, workspace, repeat_mode="wide", compressed=True,
                                        streaming=args.streaming is not None, lookback=args.lookback is not None)
        includes = (repository / "interpreter", args.gsr_source / "src", args.gsr_build / "src",
                    args.gsr_source / "src/univalue/include")
        linker = ["-ldl"] if sys.platform.startswith("linux") else []
        binary = workspace / "native_bench"
        subprocess.run(["c++", "-std=c++20", "-O2", *(f"-I{path}" for path in includes),
                        str(study / "native_bench.cpp"),
                        *(str(args.gsr_build / path) for path in CORE_LIBRARIES),
                        *linker, "-o", str(binary)], check=True)
        output = subprocess.check_output([str(binary),
                                         str(args.upstream / "recursive-stwo/reports/spend.hex"),
                                         str(library),
                                         *(arg for name, path in fixtures.items()
                                           for arg in (name, str(path / "spend.hex")))], text=True)
        report = json.loads(output)
    if report["gsr"]["work"] != 1_399_895_948:
        raise ValueError("GSR replay does not match the published varops count")
    for name, fixture in fixtures.items():
        expected = json.loads((fixture / "report.json").read_text())["regscript"]["budget_spent"]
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
