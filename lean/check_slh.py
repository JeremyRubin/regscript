"""Replay Pure SHA2-128s verification against the NIST and Bitcoin vectors."""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
VECTORS = ROOT.parent / "demo" / "vectors"


def literal(hex_bytes):
    data = bytes.fromhex(hex_bytes)
    return f"(VM.bigEndian 0x{data.hex()} {len(data)})" if data else "[]"


def main():
    source = ["import RegScript.SLHSpec", "open RegScript SLH128s"]
    acvp = json.loads((VECTORS / "fips205_acvp_sha2_128s.json").read_text())
    for case in acvp["tests"]:
        inputs = " ".join(literal(case[key]) for key in ("context", "pk", "message", "signature"))
        source.append(f"#guard verifyPure {inputs} == {str(case['expected']).lower()}")

    spend = json.loads((VECTORS / "fips205_scalar_199_spend.json").read_text())
    for name in ("funded", "unpadded"):
        case = spend[name]
        pk = literal(case.get("public_key_hex", spend["public_key_hex"]))
        msg = literal(case["sighash_hex"])
        sig = literal(case["signature_hex"])
        source += [f"#guard verify {pk} {msg} {sig}",
                   f"#guard !(verify {pk} ({msg}.set 0 ({msg}[0]! ^^^ 1)) {sig})"]
    subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(source),
                   cwd=ROOT, text=True, check=True)
    print("SLH-DSA verified both NIST ACVP outcomes, both Bitcoin signatures and digest mutations.")


if __name__ == "__main__":
    main()
