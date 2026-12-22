"""Check the RV64 instruction and image proofs with the project's Lean toolchain."""

import os
from pathlib import Path
import re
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


def slice_instructions(src):
    """Retain whole generated declarations and their original namespace opens."""
    start = src.index(b"set_option maxHeartbeats")
    stop = src.index(b"noncomputable def encdec_backwards ")
    result = b"import LeanRV64D.Arithmetic\nimport LeanRV64D.BaseInsts\n\n" + src[start:stop]
    families = ("UTYPE", "SHIFTIWOP", "SHIFTIOP", "RTYPEW", "RTYPE", "MUL",
                "JALR", "JAL", "ITYPE", "DIV", "BTYPE", "ADDIW")
    for op in families:
        start = src.index(b"\ndef execute_" + op.encode() + b" ") + 1
        stop = src.index(b"\n\n", start)
        result += src[start:stop + 2]

    # Keep the operand order from the upstream dispatcher. Fail closed
    # if an arm moves, spans lines or no longer calls its own handler.
    start = src.index(b"\ndef execute (merge_var : instruction)") + 1
    dispatch = src[start:src.index(b"\n\n", start)].splitlines()
    result += b"def execute_subset (merge_var : instruction) : SailM ExecutionResult := do\n"
    result += b"  match merge_var with\n"
    for op in families:
        name = op.encode()
        arm, = (line for line in dispatch if line.startswith(b"  | ." + name + b" "))
        if b"=> (execute_" + name + b" " not in arm or not arm.endswith(b")"):
            raise ValueError(f"unexpected Sail dispatcher arm for {op}")
        result += arm + b"\n"
    return result + b"  | _ => throw Error.Exit\n"


def decoder_prefix(src):
    """Retain every test in order through DIV, with an arbitrary fallback."""
    imports = ("BaseInsts", "MextInsts", "ZaamoInsts", "ZicbopInsts", "ZihintntlTypes")
    header = b"".join(b"import LeanRV64D." + name.encode() + b"\n" for name in imports)
    start = src.index(b"set_option maxHeartbeats")
    decl = src.index(b"noncomputable def encdec_backwards (arg_ : (BitVec 32)) : SailM instruction := do\n")
    body = src.index(b"\n", decl) + 1
    end = src.index(b"| none =>", src.index(b"(DIV\n", body)) + len(b"| none =>")
    prefix = src[body:end]
    if not src[end:].lstrip().startswith(b"(do\n") or not re.search(
            rb"\| \.some result =>\s+\(pure result\)\s+\| none =>$", prefix):
        raise ValueError("expected the fallback after the Sail DIV decoder")

    # Expose the extension query for specialization proofs. The statement
    # of Decodes supplies the actual upstream function. Only the final
    # none arm is replaced, closing the enclosing do blocks.
    depth = prefix.count(b"(") - prefix.count(b")")
    return (header + src[start:decl] +
            b"noncomputable def decode_through_div (currentlyEnabled : extension -> SailM Bool) "
            b"(arg_ : BitVec 32) (rest : SailM instruction) : SailM instruction := do\n" +
            prefix + b" rest" + b")" * depth + b"\n")


def check(work):
    # Lean sees only these freshly built modules and its standard library.
    def compile_module(name, data):
        path = work / (name.replace(".", "/") + ".lean")
        if path.with_suffix(".olean").exists():
            return
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        for dep in re.findall(rb"^import ((?:Sail|LeanRV64D)\b[\w.]*)", data, re.MULTILINE):
            module = dep.decode()
            compile_module(module, source(module))
        print(f"Checking {name}", flush=True)
        subprocess.run(["lean", "-j2", "--tstack=400000", f"--root={work}",
                        "-o", path.with_suffix(".olean"), path], cwd=LEAN,
                       env={**os.environ, "LEAN_PATH": str(work)}, check=True)

    compile_module("RegScript.RV64", (LEAN / "RegScript/RV64.lean").read_bytes())
    compile_module("RegScript.RVLinked", (LEAN / "RegScript/RVLinked.lean").read_bytes())
    generated = source("LeanRV64D.InstsEnd")
    compile_module("SailSlice", slice_instructions(generated))
    compile_module("SailDecoder", decoder_prefix(generated))
    compile_module("SailBridge", (LEAN / "sail/SailBridge.lean").read_bytes())

    for module in ("RVImage", "RVLeaves", "RVLinkedImages"):
        compile_module(f"RegScript.{module}", (LEAN / f"RegScript/{module}.lean").read_bytes())
    for folder in ("Load", "Reserve"):
        compile_module(f"RegScript.RV.{folder}.Image",
                       (LEAN / f"RegScript/RV/{folder}/Image.lean").read_bytes())
    for module in ("Audit", "Registers", "Control", "Decode"):
        compile_module(f"Execution.{module}", (LEAN / f"sail/Execution/{module}.lean").read_bytes())
    compile_module("SailImages", (LEAN / "sail/SailImages.lean").read_bytes())
    compile_module("RegScript.ChargePrograms", (LEAN / "RegScript/ChargePrograms.lean").read_bytes())
    compile_module("RegScript.RV.Charge.Units", (LEAN / "RegScript/RV/Charge/Units.lean").read_bytes())
    for module in ("Run", "Rules", "Branches", "Leaves"):
        compile_module(f"Execution.{module}", (LEAN / f"sail/Execution/{module}.lean").read_bytes())


if __name__ == "__main__":
    BUILD.mkdir(parents=True, exist_ok=True)
    fetch()
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        check(Path(temp))
