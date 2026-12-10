"""Build and replay an experimental RegScript leaf in a temporary tree."""
from argparse import ArgumentParser
import os
from pathlib import Path
from shutil import copy2, copytree, ignore_patterns
import subprocess
import sys
from tempfile import TemporaryDirectory


def change(path, original, replacement):
    source = path.read_text()
    if source.count(original) != 1:
        raise ValueError(f"unexpected verifier source while staging {path.name}")
    path.write_text(source.replace(original, replacement))


def stage_interpreter(study, workspace, *, repeat_mode, compressed, minimum_repeat=2,
                      copy_records=False, streaming=False, lookback=False):
    if streaming and (repeat_mode != "wide" or not compressed or copy_records):
        raise ValueError("the streaming study requires the wide LZ4 interpreter")
    if lookback and (repeat_mode != "wide" or not compressed or copy_records or streaming):
        raise ValueError("the lookback study requires the wide LZ4 interpreter")
    repository = study.parents[1]
    demo = workspace / "demo"
    demo.mkdir()
    copy2(repository / "demo/register_vm.py", demo)
    interpreter = workspace / "interpreter"
    copytree(repository / "interpreter", interpreter,
             ignore=ignore_patterns("build", "__pycache__"))
    reference_vm = demo / "register_vm.py"
    native_vm = interpreter / "verify.c"
    if repeat_mode == "wide":
        subprocess.run(["patch", "-s", "-p1", "-i", str(study / "wide-repeat.patch")],
                       cwd=workspace, check=True)
    if compressed:
        copy2(study / "compressed_vm.inc", interpreter)
        subprocess.run(["patch", "-s", "-p1", "-i", str(study / "compressed.patch")],
                       cwd=workspace, check=True)
        if copy_records:
            change(reference_vm, "import COMPRESSED_LEAF_VERSION,", "import COPY_LEAF_VERSION,")
            change(reference_vm, "STACK_LEAF_VERSION = COMPRESSED_LEAF_VERSION",
                   "STACK_LEAF_VERSION = COPY_LEAF_VERSION")
            change(reference_vm, "unpack(program, machine.budget)",
                   "unpack(program, machine.budget, copy_records=True)")
            change(native_vm, "control.data[0] != 0xed", "control.data[0] != 0xef")
            change(native_vm, '#include "compressed_vm.inc"',
                   '#define RS_COPY_RECORDS\n#include "compressed_vm.inc"')
        if streaming:
            copy2(study / "streaming_vm.inc", interpreter)
            subprocess.run(["patch", "-s", "-p1", "-i", str(study / "streaming.patch")],
                           cwd=workspace, check=True)
            change(interpreter / "conformance.py", "self.context.leaf_version != register_vm.STACK_LEAF_VERSION",
                   "self.context.leaf_version not in register_vm.STACK_LEAF_VERSIONS")
    elif repeat_mode == "wide":
        change(reference_vm, "STACK_LEAF_VERSION = 0xE8", "STACK_LEAF_VERSION = 0xEA")
        change(native_vm, "control.data[0] != 0xe9", "control.data[0] != 0xeb")
    if repeat_mode == "flat":
        change(reference_vm, "        op = header >> 4\n",
               "        op = header >> 4\n        if op == Op.REPEAT:\n"
               "            raise ScriptFailure(\"REPEAT unavailable in the flat leaf\")\n")
        change(native_vm, "    unsigned op = header >> 4, dst = header & 15;\n",
               "    unsigned op = header >> 4, dst = header & 15;\n"
               "    if (op == OP_REPEAT) return INVALID;\n")
    elif minimum_repeat > 2:
        change(reference_vm, "or len(ordinals) >= MAX_REPEAT_DEPTH or not length",
               f"or len(ordinals) >= MAX_REPEAT_DEPTH or count < {minimum_repeat} or not length")
        change(native_vm, "        if (!scan && !charge_repeat",
               f"        if (!scan && last_ordinal < {minimum_repeat - 1}) return INVALID;\n"
               "        if (!scan && !charge_repeat")
    if lookback:
        codec = study / "lookback"
        for name in ("lz4.c", "lz4.h", "lz4_window.h", "lookback.h", "lookback_vm.inc"):
            copy2(codec / name, interpreter)
        subprocess.run(["patch", "-s", "-p1", "-i", str(codec / "lookback.patch")],
                       cwd=workspace, check=True)
        change(interpreter / "verify.c", ".stream = {items[0], 0}", ".stream = {items[0], 0, NULL}")
        inc = interpreter / "compressed_vm.inc"
        inc.write_text(inc.read_text().replace("Reader input = {encoded, 4}", "Reader input = {encoded, 4, NULL}"))
    return interpreter


def build_interpreter(study, workspace, **options):
    interpreter = stage_interpreter(study, workspace, **options)
    subprocess.run(["make", "-C", str(interpreter), "build/libregister.so"], check=True)
    return interpreter / "build/libregister.so"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--page-bytes", type=int, default=128)
    parser.add_argument("--compressed", action="store_true", help="use the private compressed leaf and work tariff")
    parser.add_argument("--repeat-mode", choices=("wide", "short", "flat"), default="wide")
    parser.add_argument("--minimum-repeat", type=int, default=2, metavar="COUNT")
    codec = parser.add_mutually_exclusive_group()
    codec.add_argument("--long-matches", action="store_true", help="use 24-bit compression matches")
    codec.add_argument("--copy-records", action="store_true", help="use fixed-width literal and copy records")
    parser.add_argument("--diagnostic", type=Path, help="upstream native diagnostic bundle")
    parser.add_argument("--out", type=Path, help="write experimental leaf and measurement files")
    args = parser.parse_args()
    if (args.long_matches or args.copy_records) and not args.compressed:
        parser.error("selecting a compression format requires --compressed")
    if not 2 <= args.minimum_repeat <= 256:
        parser.error("--minimum-repeat must be between 2 and 256")

    study = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="regscript-wide-repeat-") as temporary:
        workspace = Path(temporary)
        library = build_interpreter(study, workspace, repeat_mode=args.repeat_mode,
                                    compressed=args.compressed, minimum_repeat=args.minimum_repeat,
                                    copy_records=args.copy_records)

        env = dict(os.environ, PYTHONPATH=os.pathsep.join(map(str, (workspace / "demo", study, study.parents[1] / "demo"))))
        command = [sys.executable, "-B", "-c", "import register_vm; from replay import main; main()",
                   str(args.upstream), "--query-loop", "--read-loops", "--page-bytes", str(args.page_bytes),
                   "--c-library", str(library),
                   "--repeat-mode", args.repeat_mode, "--minimum-repeat", str(args.minimum_repeat)]
        if args.compressed:
            command.append("--compressed")
        if args.long_matches:
            command.append("--long-matches")
        if args.copy_records:
            command.append("--copy-records")
        if args.diagnostic:
            command.extend(["--diagnostic", str(args.diagnostic)])
        if args.out:
            command.extend(["--out", str(args.out)])
        subprocess.run(command, env=env, check=True)


if __name__ == "__main__":
    main()
