"""Extract the signed transaction and scope cases directly from the delegation BIP."""

import re

from sample_common import DEMO
from delegation import check_delegations, input_authorization
from script_vm import ScriptFailure
from test_delegation import P2MR, VERSION, branch, leaf, parse_fixture, published_vector


def export():
    raw, spent, digest = published_vector()
    version, lock_time, prevouts, sequences, output, witnesses = parse_fixture(raw)
    source = witnesses[0][1]
    leaves = {"B": (0xc0, source), "D": (VERSION, b"\x00"), "A": (VERSION, b"\x01"),
              "E": (VERSION, b""), "F": (VERSION, b"\xff\x42"), "T": (0xc0, b"\x51")}
    hashes = {name: leaf(*fields) for name, fields in leaves.items()}
    hashes["R"] = branch(hashes["D"], hashes["B"])

    draft = (DEMO.parent / "scoped-authorization-delegation.md").read_text()
    cases = []
    for notation, result, reason in re.findall(r"^\| `([^`]+)` \| (Accept|Reject) \| (.+?) \|$", draft, re.M):
        proofs = []
        for term in notation.split(", "):
            name, path = re.fullmatch(r"([A-Z])\(([A-Z,]*)\)", term).groups()
            siblings = [hashes[n] for n in path.split(",")] if path else []
            leaf_version, script = leaves[name]
            root = hashes[name]
            for sibling in siblings:
                root = branch(root, sibling)
            witness = [script, bytes([leaf_version | 1]) + b"".join(siblings)]
            proofs.append((P2MR + root, witness))
        try:
            check_delegations([input_authorization(spent_script, witness, VERSION) for spent_script, witness in proofs])
            valid = True
        except ScriptFailure:
            valid = False
        assert valid == (result == "Accept"), notation
        inputs = [{"spentScriptHex": spent_script.hex(), "witness": [w.hex() for w in witness]}
                  for spent_script, witness in proofs]
        cases.append({"notation": notation, "inputs": inputs, "valid": valid, "reason": reason.replace("`", "")})
    assert cases, "missing published scope cases"
    return {
        "versionHex": version.to_bytes(4, "little").hex(), "lockTimeHex": lock_time.to_bytes(4, "little").hex(),
        "prevouts": [p.hex() for p in prevouts], "sequences": [s.hex() for s in sequences],
        "outputHex": output.hex(), "spentOutputs": [s.hex() for s in spent],
        "witnesses": [[w.hex() for w in witness] for witness in witnesses],
        "sighashHex": digest.hex(), "transactionHex": raw.hex(), "scopeCases": cases,
    }
