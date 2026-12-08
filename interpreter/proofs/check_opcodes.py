"""Compare decoded and executed opcode fixtures with the production C walks."""
from pathlib import Path
import os
import re
import shlex
import subprocess
import tempfile

PROOFS = Path(__file__).resolve().parent
INTERPRETER = PROOFS.parent
LEAN = INTERPRETER.parent / "lean"


# Adding a fixture for a new opcode also requires assigning its symbolic job.
# Several groups use separate jobs for shared codecs, loops or cell access.
HANDLER_JOBS = {
    "read": "OP_READ",
    "value_ops": "OP_SLICE OP_JOIN_BITS OP_JOIN OP_DIGITS OP_SUM_ABS OP_VERIFY_EQUAL",
    "hash_vector": "OP_HASH",
    "chain_dispatch": "OP_CHAIN",
    "hash_path": "OP_PATH",
    "hash_ops": "OP_SIGHASH P_RIPEMD160 P_SHA1 P_HASH256 P_HASH160",
    "curve_ops": "P_LOADCURVE P_BIP340SCHNORR",
    "policy_compact": "P_CONST P_ARG",
    "policy_scalar": "P_EQUAL P_TRUTH P_BOOLAND P_BOOLOR P_NOT P_SIZE P_VERIFY P_MOVE P_DEPTH",
    "policy_bytes": "P_XOR P_AND P_OR P_INVERT P_BYTEREV",
    "policy_arithmetic": "P_ADD P_SUB P_NUMEQUAL P_LT P_MUL",
    "policy_stack": "P_PEEK P_TAKE P_TOALT P_FROMALT",
    "timelock": "P_ABS_HEIGHT P_ABS_TIME P_REL_BLOCKS P_REL_TIME512",
    "policy_reserved": "P_RES1 P_RES2",
    "control": "P_IF OP_REPEAT",
    "sigsite": "P_SIGSITE",
}


def check_handler_jobs(defined):
    assigned = set()
    for job, names in HANDLER_JOBS.items():
        if not (PROOFS / f"check_{job}.sh").is_file():
            raise ValueError(f"missing symbolic check for {names}")
        for name in names.split():
            if name in assigned:
                raise ValueError(f"duplicate handler assignment: {name}")
            assigned.add(name)
    if assigned != defined.keys():
        raise ValueError(f"opcode and symbolic job rosters differ: {sorted(assigned ^ defined.keys())}")


def main():
    subprocess.run(["lake", "build", "+RegScript.Execute"], cwd=LEAN, check=True)
    generator = ["lake", "env", "lean", "--run", str(PROOFS / "Opcodes.lean")]
    roster = subprocess.check_output([*generator, "roster"], cwd=LEAN, text=True)
    enums = (INTERPRETER / "internal.h").read_text() + (INTERPRETER / "policy.h").read_text()
    defined = dict((name, int(value, 0)) for name, value in re.findall(
        r"\b((?:OP_|P_)[A-Z0-9_]+)\s*=\s*(0x[0-9a-fA-F]+|[0-9]+)", enums))
    policy = defined.pop("OP_POLICY")
    check_handler_jobs(defined)
    seen = set()
    for entry in roster.splitlines():
        _, name, head, secondary = entry.split()
        family = int(head) >> 4
        policy_op = name.startswith("P_")
        if ((family == policy) != policy_op or
                defined[name] != (int(secondary) if policy_op else family)):
            raise ValueError(f"wrong wire encoding for {name}")
        seen.add(name)
    if seen != defined.keys():
        raise ValueError(f"missing opcode cases: {sorted(defined.keys() - seen)}")

    with tempfile.TemporaryDirectory() as path:
        directory = Path(path)
        with (directory / "opcode_cases.h").open("w") as header:
            subprocess.run(generator, cwd=LEAN, check=True, stdout=header)
        sources = ["memory.c", "workspace.c", "hash.c", "values.c", "policy.c"]
        exe = directory / "check"
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-std=c11", "-Wall",
                        "-Wextra", "-Werror", "-I", path, str(PROOFS / "opcodes.c"),
                        *(str(INTERPRETER / s) for s in sources), "-o", str(exe)], check=True)
        subprocess.run([str(exe)], check=True)
    print(f"{len(seen)} defined opcodes matched across {len(roster.splitlines())} programs")


if __name__ == "__main__":
    main()
