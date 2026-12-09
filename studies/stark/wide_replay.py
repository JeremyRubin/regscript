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


def build_interpreter(study, workspace, *, repeat_mode, compressed, minimum_repeat=2):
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
        change(reference_vm, "or count < 2 or not length",
               f"or count < {minimum_repeat} or not length")
        change(native_vm, "return count >= 2 && length", f"return count >= {minimum_repeat} && length")
    subprocess.run(["make", "-C", str(interpreter), "build/libregister.so"], check=True)
    return interpreter / "build/libregister.so"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--page-bytes", type=int, default=128)
    parser.add_argument("--compressed", action="store_true", help="use the private compressed leaf and work tariff")
    parser.add_argument("--repeat-mode", choices=("wide", "short", "flat"), default="wide")
    parser.add_argument("--minimum-repeat", type=int, default=2, metavar="COUNT")
    parser.add_argument("--long-matches", action="store_true", help="use 24-bit compression matches")
    parser.add_argument("--diagnostic", type=Path, help="upstream native diagnostic bundle")
    parser.add_argument("--out", type=Path, help="write experimental leaf and measurement files")
    args = parser.parse_args()
    if args.long_matches and not args.compressed:
        parser.error("--long-matches requires --compressed")
    if not 2 <= args.minimum_repeat <= 255:
        parser.error("--minimum-repeat must be between 2 and 255")

    study = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="regscript-wide-repeat-") as temporary:
        workspace = Path(temporary)
        library = build_interpreter(study, workspace, repeat_mode=args.repeat_mode,
                                    compressed=args.compressed, minimum_repeat=args.minimum_repeat)

        env = dict(os.environ, PYTHONPATH=os.pathsep.join(map(str, (workspace / "demo", study, study.parents[1] / "demo"))))
        command = [sys.executable, "-B", "-c", "import register_vm; from replay import main; main()",
                   str(args.upstream), "--query-loop", "--read-loops", "--page-bytes", str(args.page_bytes),
                   "--c-library", str(library),
                   "--repeat-mode", args.repeat_mode, "--minimum-repeat", str(args.minimum_repeat)]
        if args.compressed:
            command.append("--compressed")
        if args.long_matches:
            command.append("--long-matches")
        if args.diagnostic:
            command.extend(["--diagnostic", str(args.diagnostic)])
        if args.out:
            command.extend(["--out", str(args.out)])
        subprocess.run(command, env=env, check=True)


if __name__ == "__main__":
    main()
