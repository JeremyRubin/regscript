"""Check the RV64 instruction and image proofs with the project's Lean toolchain."""

from argparse import ArgumentParser
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile

LEAN = Path(__file__).resolve().parents[1]
BUILD = LEAN.parent / "build" / "sail"
# The Sail runtime revision comes from LeanRV64D's lake-manifest.json.
SOURCES = {
    "LeanRV64D": ("https://github.com/opencompl/sail-riscv-lean.git",
                  "11d8fa212a60c05dcc9fe5db925dd4d06dad65b5"),
    "Sail": ("https://github.com/rems-project/lean-sail.git",
             "079463134b9c50450b8393e1566a09fc492a34d9"),
}


def fetch():
    for package, (url, rev) in SOURCES.items():
        repo = BUILD / package
        if not repo.exists():
            subprocess.run(["git", "init", "--bare", "-q", repo], check=True)
        if subprocess.run(["git", "cat-file", "-e", rev], cwd=repo).returncode:
            subprocess.run(["git", "fetch", "--no-tags", "--depth=1", url, rev],
                           cwd=repo, check=True)


def source(module):
    package = module.split(".")[0]
    rev = SOURCES[package][1]
    path = module.replace(".", "/") + ".lean"
    return subprocess.check_output(["git", "--no-replace-objects", "cat-file",
                                    "blob", f"{rev}:{path}"], cwd=BUILD / package)


def slice_instructions(src, *, memory=False):
    """Retain whole generated declarations and their original namespace opens."""
    start = src.index(b"set_option maxHeartbeats")
    stop = src.index(b"noncomputable def encdec_backwards ")
    result = b"import LeanRV64D.Arithmetic\nimport LeanRV64D.BaseInsts\n\n" + src[start:stop]
    families = ("UTYPE", "SHIFTIWOP", "SHIFTIOP", "RTYPEW", "RTYPE", "MUL",
                "JALR", "JAL", "ITYPE", "DIV", "DIVW", "BTYPE", "ADDIW")
    if memory:
        families = ("LOAD", "STORE")
        result = b"import Execution.Flat\n" + src[start:stop] + b"\nnamespace Flat\n"
    for op in families:
        start = src.index(b"\ndef execute_" + op.encode() + b" ") + 1
        stop = src.index(b"\n\n", start)
        result += src[start:stop + 2]

    # Keep the operand order from the upstream dispatcher. Fail closed
    # if an arm moves, spans lines or no longer calls its own handler.
    start = src.index(b"\ndef execute (merge_var : instruction)") + 1
    dispatch = src[start:src.index(b"\n\n", start)].splitlines()
    name = b"execute_flat" if memory else b"execute_subset"
    result += b"def " + name + b" (merge_var : instruction) : SailM ExecutionResult := do\n"
    result += b"  match merge_var with\n"
    for op in families:
        name = op.encode()
        arm, = (line for line in dispatch if line.startswith(b"  | ." + name + b" "))
        if b"=> (execute_" + name + b" " not in arm or not arm.endswith(b")"):
            raise ValueError(f"unexpected Sail dispatcher arm for {op}")
        result += arm + b"\n"
    if memory:
        return result + b"  | other => execute_subset other\n"
    return result + b"  | _ => throw Error.Exit\n"


def decoder_prefix(src):
    """Retain every test in order through DIVW, with an arbitrary fallback."""
    imports = ("BaseInsts", "MextInsts", "ZaamoInsts", "ZicbopInsts", "ZihintntlTypes")
    header = b"".join(b"import LeanRV64D." + name.encode() + b"\n" for name in imports)
    start = src.index(b"set_option maxHeartbeats")
    decl = src.index(b"noncomputable def encdec_backwards (arg_ : (BitVec 32)) : SailM instruction := do\n")
    body = src.index(b"\n", decl) + 1
    end = src.index(b"| none =>", src.index(b"(DIVW\n", body)) + len(b"| none =>")
    prefix = src[body:end]
    if not src[end:].lstrip().startswith(b"(do\n") or not re.search(
            rb"\| \.some result =>\s+\(pure result\)\s+\| none =>$", prefix):
        raise ValueError("expected the fallback after the Sail DIVW decoder")

    # Expose the extension query for specialization proofs. The statement
    # of Decodes supplies the actual upstream function. Only the final
    # none arm is replaced, closing the enclosing do blocks.
    depth = prefix.count(b"(") - prefix.count(b")")
    return (header + src[start:decl] +
            b"noncomputable def decode_through_divw (currentlyEnabled : extension -> SailM Bool) "
            b"(arg_ : BitVec 32) (rest : SailM instruction) : SailM instruction := do\n" +
            prefix + b" rest" + b")" * depth + b"\n")


def block_checks(image, reference=None):
    """A matching block suggests a projection from the checked release proof.

    WordsChecked.reuse checks explicit equality of both the starting
    PC and the word list. A wrong projection fails Lean type checking.
    """
    def blocks(src):
        return re.findall(r"^def (text[0-9a-f]+) : List Nat := (\[[^]]*\])", src, re.MULTILINE)

    indices = {block: i for i, block in enumerate(blocks(reference or ""))}
    checks = ["set_option maxRecDepth 65536", "set_option maxHeartbeats 10000000"]
    proof = "True.intro"
    for name, words in reversed(blocks(image)):
        pc = int(name[4:], 16)
        index = indices.get((name, words))
        if index is None:
            term = "by\n  roundTrip\n  all_goals decide +kernel"
        else:
            projection = "SailProof.checked" + ".2" * index + ".1"
            term = f"by\n  apply WordsChecked.reuse {projection} <;> rfl"
        checks.append(f"private theorem check_{name} : WordsChecked {pc} {name} := {term}")
        proof = f"And.intro check_{name} ({proof})"
    checks.append(f"theorem checked : BlocksChecked 0 blocks := {proof}")
    checks.append("run_cmd auditExecution (allowPlatform := true)")
    return "\n".join(checks) + "\n"


def verifier_checks(image):
    return ("import Verifier\nnamespace RegScript.RV64.SailProof\nopen Verifier\n" +
            block_checks(image) + "end RegScript.RV64.SailProof\n").encode()


def model_key():
    """Bind the external modules to both pins, compilation recipe and Lean build."""
    digest = sha256(Path(__file__).read_bytes())
    digest.update((LEAN / "lean-toolchain").read_bytes())
    for flag in ("--version", "--githash"):
        digest.update(subprocess.check_output(["lean", flag], cwd=LEAN))
    return f"{platform.system()}-{platform.machine()}-{digest.hexdigest()}"


def check(work, release, jobs=1, model_cache=None):
    # Elaborate local files in place so Clang imports can find the
    # translation unit relative to lean-toolchain.
    sail = LEAN / "sail"
    image = Path("RegScript/RV/Verifier/Image.lean")
    if (release / image).read_bytes() != (LEAN / image).read_bytes():
        raise ValueError("Sail model and address-specific proofs target different images")
    generated = source("LeanRV64D.InstsEnd")
    special = {
        "SailSlice": slice_instructions(generated),
        "FlatSlice": slice_instructions(generated, memory=True),
        "SailDecoder": decoder_prefix(generated),
        "VerifierChecks": verifier_checks((release / image).read_text()),
    }
    graph = {}
    roots = {}

    def collect(name):
        if name in graph:
            return
        relative = Path(name.replace(".", "/") + ".lean")
        (work / relative).parent.mkdir(parents=True, exist_ok=True)
        package = name.split(".")[0]
        if package in SOURCES or name in special:
            root = work
            path = root / relative
            data = source(name) if package in SOURCES else special[name]
            path.write_bytes(data)
        else:
            root = release if package == "RegScript" else sail
            path = root / relative
            data = path.read_bytes()
        roots[name] = root
        graph[name] = []
        for dep in re.findall(rb"^import ([\w.]+)", data, re.MULTILINE):
            module = dep.decode()
            if module.split(".")[0] not in ("Lean", "Init", "Std"):
                if package in SOURCES and module.split(".")[0] not in SOURCES:
                    raise ValueError(f"external module {name} imports {module}")
                graph[name].append(module)
                collect(module)

    for path in sorted(sail.rglob("*.lean")):
        collect(".".join(path.relative_to(sail).with_suffix("").parts))

    if model_cache is not None:
        model_cache = model_cache / model_key()

    def compile_module(name):
        root = roots[name]
        relative = Path(name.replace(".", "/") + ".lean")
        output = (work / relative).with_suffix(".olean")
        cached = None
        if model_cache is not None and name.split(".")[0] in SOURCES:
            # Import only the expected upstream files. The cache directory
            # itself never appears on LEAN_PATH.
            cached = (model_cache / relative).with_suffix(".olean")
            if cached.is_file():
                print(f"Reusing {name}", flush=True)
                shutil.copyfile(cached, output)
                return
        print(f"Checking {name}", flush=True)
        subprocess.run(["lean", "-j2", "--tstack=400000", f"--root={root}",
                        "-o", output, root / relative], cwd=release,
                       env={**os.environ, "LEAN_PATH": str(work)}, check=True)
        if cached is not None:
            cached.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(output, cached)

    # Release each dependent as soon as all of its imports succeed.
    order = TopologicalSorter(graph)
    order.prepare()
    ready = deque()
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order:
            ready.extend(order.get_ready())
            while ready and len(running) < jobs:
                name = ready.popleft()
                running[pool.submit(compile_module, name)] = name
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in completed:
                task.result()
                order.done(running.pop(task))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--release", type=Path, help="lean directory of the address-specific verifier")
    parser.add_argument("--output", type=Path, help="keep the checked modules in a new directory")
    parser.add_argument("--jobs", type=int, default=1, help="maximum concurrent Lean processes")
    parser.add_argument("--model-cache", type=Path, help="trusted cache of upstream Lean modules")
    parser.add_argument("--model-key", action="store_true", help="print the model cache key and exit")
    args = parser.parse_args()
    if args.model_key:
        print(model_key())
        raise SystemExit
    if not args.release:
        parser.error("--release must point to the lean directory at ab2b8ee1")
    release = args.release.resolve()
    BUILD.mkdir(parents=True, exist_ok=True)
    fetch()
    if args.output:
        work = args.output.resolve()
        work.mkdir(parents=True)
        check(work, release, args.jobs, args.model_cache)
    else:
        with tempfile.TemporaryDirectory(dir=BUILD) as temp:
            check(Path(temp), release, args.jobs, args.model_cache)
