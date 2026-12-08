#!/usr/bin/env python3
"""Check the projection and termination of the production range-copy loops."""

import json
import pathlib
import subprocess
import sys
import tempfile

PROOFS = pathlib.Path(__file__).resolve().parent


def run(*args, capture=False):
    return subprocess.run(args, cwd=PROOFS, check=True, stdout=subprocess.PIPE if capture else None,
                          text=True).stdout


def prove_properties(program):
    # Enumerate after materializing unwinding assertions. Separate SMT
    # queries keep the disjunction of unrelated safety obligations small.
    base = ["cbmc", "--64", "--z3", "--unsigned-overflow-check", "--unwinding-assertions",
            "--slice-formula", "--drop-unused-functions"]
    if "Loop " in run("goto-instrument", "--show-loops", program, capture=True):
        raise RuntimeError("proof partitioning requires a fully unwound program")
    records = json.loads(run(*base, "--json-ui", "--show-properties", program, capture=True))
    groups = {}
    for record in records:
        for prop in record.get("properties", []):
            kind = prop["class"]
            if kind in ("assertion", ""):
                kind = prop["name"]
            groups.setdefault(kind, []).extend(["--property", prop["name"]])
    if not groups:
        raise RuntimeError("CBMC reported no properties")
    for flags in groups.values():
        run(*base, *flags, program)


def check(op, directory):
    raw = directory / "raw.gb"
    model = directory / "model.gb"
    induction = directory / "induction.gb"
    finite = directory / "finite.gb"
    if op == "slice":
        run("goto-cc", "--64", "value_ops_slice.c", "../memory.c", "-o", raw)
        run("goto-instrument", "--replace-calls", "field:projected_field", raw, model)
    else:
        run("goto-cc", "--64", "value_ops_join.c", "-o", model)
    run("goto-instrument", "--apply-loop-contracts", "--loop-contracts-file", f"value_ops_{op}.json",
        model, induction)
    run("goto-instrument", "--unwind", "2", "--unwinding-assertions", induction, finite)
    prove_properties(finite)


if __name__ == "__main__":
    op = sys.argv[1]
    if op not in ("slice", "join"):
        raise SystemExit("usage: value_ops_geometry.py slice|join")
    with tempfile.TemporaryDirectory() as tmp:
        check(op, pathlib.Path(tmp))
