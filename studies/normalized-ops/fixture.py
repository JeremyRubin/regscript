"""Load signed, decoded 0xda benchmark inputs from the public fixture data."""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "demo"))
from fips205_spend import P2mrTransaction, make_p2mr_transaction
from inline_repeat import compact_size
from register_stream import witness_stream
from script_vm import serialize_witness


@dataclass
class Fixture:
    name: str
    program: bytes
    stream: bytes
    tx: P2mrTransaction
    work: int
    dispatches: int
    # Physical size of the program item, including its transport byte if encoded.
    item_bytes: int

    def weight(self):
        sizes = [len(self.stream), self.item_bytes, len(self.tx.control_block)]
        if self.tx.context.annex is not None:
            sizes.append(len(self.tx.context.annex))
        if self.tx.context.annex is not None:
            sizes.append(len(self.tx.context.annex))
        witness_bytes = len(compact_size(len(sizes))) + sum(len(compact_size(n)) + n for n in sizes)
        return 4 * len(self.tx.serialize()) + 2 + witness_bytes


def fips_fixture():
    fips = json.loads((ROOT / "demo/vectors" / "fips205_deque_spend.json").read_bytes())
    case = fips["unpadded"]
    code = bytes.fromhex(fips["program_hex"])
    proof = witness_stream(bytes.fromhex(fips["public_key_hex"]), bytes.fromhex(case["signature_hex"]))
    tx = make_p2mr_transaction(code, leaf_version=0xda)
    assert tx.context.digest(code, 0xffffffff).hex() == case["sighash_hex"]
    assert sha256(serialize_witness([proof, code, tx.control_block])).hexdigest() == case["witness_sha256"]
    return Fixture("fips", code, proof, tx, case["work"], case["dispatches"], len(code))


def finney_fixture(finney_file):
    study = json.loads((ROOT / "studies/declared-deque-results.json").read_bytes())
    case = next(v for v in study["finney"]["16"] if (v["roots"], v["layout"]) == ("blocks", "fused"))
    if finney_file is None:
        # The public table builder trades time for a small peak memory footprint.
        sys.path.insert(0, str(ROOT / "studies/finney-ring"))
        from deque_replay import TEST_SECRET, compile_deque, curve, finney
        tables = finney.PublicTables(curve.public_key(TEST_SECRET), 16)
        code, _ = compile_deque(tables, "fused", "blocks")
        tx = make_p2mr_transaction(code, leaf_version=0xda, output_scriptpubkey=None)
        digest = tx.context.digest(code, 0xffffffff)
        proof = finney.witness_stream(tables, digest, curve.sign(TEST_SECRET, digest))
    else:
        # The cached benchmark bundle is seven length-prefixed byte strings.
        with finney_file.open("rb") as source:
            def field():
                length = source.read(4)
                if len(length) != 4:
                    raise ValueError("truncated Finney fixture")
                return source.read(int.from_bytes(length, "little"))
            code, proof, control, root, message, digest, counts = (field() for _ in range(7))
            assert not source.read(1)
        tx = make_p2mr_transaction(code, leaf_version=0xda, output_scriptpubkey=None)
        assert (control, root, message, digest) == (tx.control_block, tx.output_program,
                tx.context.sigmsg(), tx.context.digest(code, 0xffffffff))
        assert int.from_bytes(counts[:4], "little") == case["dispatches"]
    assert sha256(code).hexdigest() == case["program_sha256"]
    return Fixture("finney", code, proof, tx, case["work"], case["dispatches"], 1 + case["stream_bytes"])


def stwo_fixture(stwo_dir, variant="batch"):
    study = json.loads((ROOT / "studies/declared-deque-results.json").read_bytes())
    case = study["stwo"][variant]
    code = (stwo_dir / "program.bin").read_bytes()
    assert sha256(code).hexdigest() == case["program_sha256"]
    assert sha256((stwo_dir / "program.4h").read_bytes()).hexdigest() == case["stream_sha256"]
    raw = bytes.fromhex((stwo_dir / "spend.hex").read_text())
    tx = make_p2mr_transaction(code, leaf_version=0xda, sibling_hash=None, output_scriptpubkey=None)
    start = len(tx.serialize(b"")) - 4 + 1 + len(compact_size(case["proof_bytes"]))
    proof = raw[start:start + case["proof_bytes"]]
    assert sha256(proof).hexdigest() == case["proof_sha256"]
    assert tx.serialize(serialize_witness([proof, code, tx.control_block])) == raw
    name = "stwo" if variant == "batch" else f"stwo-{variant}"
    stwo = Fixture(name, code, proof, tx, case["work"], case["dispatches"], 1 + case["stream_bytes"])
    assert stwo.weight() == case["external_weight"]
    return stwo


def application_fixture(path, name=None):
    from deque_signatures import replay
    code, proof, tx, receipt = replay(json.loads(path.read_bytes()))
    return Fixture(name or path.stem, code, proof, tx, receipt.budget_spent, receipt.decoded_positions, len(code))


def load_fixtures(stwo_dir, finney_file):
    yield fips_fixture()
    yield finney_fixture(finney_file)
    yield stwo_fixture(stwo_dir)
    yield application_fixture(ROOT / "demo/vectors/deque/shrincs-stateful.json", "shrincs")
