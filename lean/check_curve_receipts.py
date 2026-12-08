"""Check the published Schnorr script receipts against Lean's concrete VM.

Run with python3 check_curve_receipts.py in the lean directory after lake build.
"""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "demo"))

from curves.curve_registry import REGISTRY, SECP256K1, P521
from curves.run import HERE, compile_program, descriptor


def literal(value):
    return f"(bytes {len(value)} 0x{value.hex()})" if value else "[]"


def main():
    named = json.loads((HERE / "named_receipts.json").read_text())
    explicit = json.loads((HERE / "receipts.json").read_text())
    domains = {
        "default-p521": None,
        "named-p521": P521,
        "named-secp256k1": SECP256K1,
        "explicit-secp256k1": REGISTRY[SECP256K1],
        **{name: descriptor(name) for name in explicit},
    }
    source = ['''import RegScript.Execute
import RegScript.Hash
import RegScript.Schnorr
open RegScript RegScript.VM

def bytes (width n : Nat) : Bytes :=
  (List.range width).reverse.map fun i => (n >>> (8*i)).toUInt8

def context (message : Bytes) : Context :=
  ⟨Hash.sha256, Hash.sha1, Hash.ripemd160, Schnorr.verify Hash.sha256,
   fun site t => if site = 0xffffffff && t = 0 then some message else none,
   0, 0, 2⟩''']
    for i, (name, record) in enumerate((named | explicit).items()):
        key = bytes.fromhex(record["public_key"])
        program = compile_program(domains[name], key)
        signature = bytes.fromhex(record["signature"])
        message = bytes.fromhex(record["sighash"])
        cost = record["work"]
        run = f"evalLeaf (context {literal(message)}) program{i}"
        source.extend([
            f"-- {name}",
            f"def program{i} : Bytes := {literal(program)}",
            f"#guard {run} {literal(signature)} {cost} == some (.normal 0)",
            f"#guard ({run} {literal(signature)} {cost - 1}).isNone",
            f"#guard ({run} {literal(signature[:-1] + bytes([signature[-1] ^ 1]))} {cost}).isNone",
        ])
    with TemporaryDirectory() as tmp:
        test = Path(tmp) / "CurveReceipts.lean"
        test.write_text("\n".join(source) + "\n")
        subprocess.run(["lake", "env", "lean", str(test)], cwd=ROOT, check=True)
    print(f"Checked {len(named) + len(explicit)} signed receipts and work charges.")


if __name__ == "__main__":
    main()
