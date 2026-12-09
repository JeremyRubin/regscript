"""Build and replay the private wide-REPEAT experiment in a temporary tree."""
from argparse import ArgumentParser
import os
from pathlib import Path
from shutil import copy2, copytree, ignore_patterns
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--page-bytes", type=int, default=128)
    parser.add_argument("--compressed", action="store_true", help="use the private compressed leaf and work tariff")
    parser.add_argument("--diagnostic", type=Path, help="upstream native diagnostic bundle")
    parser.add_argument("--out", type=Path, help="write experimental leaf and measurement files")
    args = parser.parse_args()

    study = Path(__file__).resolve().parent
    repository = study.parents[1]
    with TemporaryDirectory(prefix="regscript-wide-repeat-") as temporary:
        workspace = Path(temporary)
        demo = workspace / "demo"
        demo.mkdir()
        copy2(repository / "demo/register_vm.py", demo)
        interpreter = workspace / "interpreter"
        copytree(repository / "interpreter", interpreter,
                 ignore=ignore_patterns("build", "__pycache__"))
        subprocess.run(["patch", "-s", "-p1", "-i", str(study / "wide-repeat.patch")],
                       cwd=workspace, check=True)
        if args.compressed:
            copy2(study / "compressed_vm.inc", interpreter)
            subprocess.run(["patch", "-s", "-p1", "-i", str(study / "compressed.patch")],
                           cwd=workspace, check=True)
        subprocess.run(["make", "-C", str(interpreter), "build/libregister.so"], check=True)

        env = dict(os.environ, PYTHONPATH=os.pathsep.join(map(str, (demo, study, repository / "demo"))))
        command = [sys.executable, "-B", "-c", "import register_vm; from replay import main; main()",
                   str(args.upstream), "--query-loop", "--read-loops", "--page-bytes", str(args.page_bytes),
                   "--c-library", str(interpreter / "build/libregister.so")]
        if args.compressed:
            command.append("--compressed")
        if args.diagnostic:
            command.extend(["--diagnostic", str(args.diagnostic)])
        if args.out:
            command.extend(["--out", str(args.out)])
        subprocess.run(command, env=env, check=True)


if __name__ == "__main__":
    main()
