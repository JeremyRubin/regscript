"""Generate or replay the application signature examples on the declared-bank leaf."""

import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path

import compact_slh_signatures as slh
import compact_wots
import golf_wots
import layered_ring
import layered_ring_packed
import shrincs_packed
import wct_compact
import wct_fast
import yukon_packed
import yukon_portable
import yukon_register
import yukon_wct
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from p2mr_hybrid_signatures import tapleaf
from p2mr_transport import WHOLE_LIMIT, relay_programs
from register_deque import deque_program
from register_validation import RegisterInput, verify_register_transaction
from register_vm import BLOCK_COMPUTE_LIMIT, DEQUE_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness, witness_size

DIRECTORY = Path(__file__).parent / "vectors" / "deque"
# Width codes above 520 reserve a two-byte length plus the maximum payload.
# The RING challenge uses 2- and 5-byte groups before its 16-byte chain tips.
TREES = {
    "wct": ("wct_compact_radix128_spend", [(16, 19)]),
    "wct-radix64": ("wct_compact_spend", [(16, 22)]),
    "wct5": ("yukon_wct_spend", [(16, 26)]),
    "wct-fast": ("wct_fast_spend", [(16, 33)]),
    "wct-cold": ("wct_cold_sign_spend", [(16, 26)]),
    "ring": ("layered_ring_spend", [(536, 43), (5, 1)]),
    "yukon-graph": ("yukon_register_spend", [(16, 22), (4, 12)]),
    "yukon-fors": ("yukon_portable_spend", [(16, 22)]),
}


def transaction(program, sibling, annex_size, self_transfer):
    annex = b"\x50" + bytes(annex_size - 1) if annex_size else None
    return make_p2mr_transaction(program, annex, leaf_version=DEQUE_LEAF_VERSION,
                                 sibling_hash=sibling, output_scriptpubkey=None if self_transfer else b"\x51")


def replay(record):
    program = bytes.fromhex(record["program"])
    stream = bytes.fromhex(record["stream"])
    tx = transaction(program, bytes.fromhex(record["sibling"]), record["annex_bytes"], record["self_transfer"])
    items = [stream, program, tx.control_block]
    if tx.context.annex:
        items.append(tx.context.annex)
    witness = serialize_witness(items)
    if sha256(witness).hexdigest() != record["witness_sha256"]:
        raise ValueError("witness differs from the signed vector")
    if "top_certificate" in record:
        slh.expand_signature(stream[64:96], tx.context.digest(program, 0xffffffff), program[-32:],
                             stream[128:], bytes.fromhex(record["top_certificate"]))
    return program, stream, tx, execute_register(program, [stream], tx.control_block,
                                                sighash_context=tx.context, annex=tx.context.annex)


def transport_report(program, stream, tx, raw):
    """Validate the relay-selected physical witness of this one-input spend."""
    suffix = (tx.control_block,) + ((tx.context.annex,) if tx.context.annex is not None else ())

    def physical(_, item):
        return witness_size((stream, item, *suffix))

    plans = {}
    if len(program) > WHOLE_LIMIT:
        entry = RegisterInput(tx.context, (stream, program, *suffix))
        verify_register_transaction((entry,), BLOCK_COMPUTE_LIMIT, plans=plans)

    def accepts(items):
        entry = RegisterInput(tx.context, (stream, items[0], *suffix))
        try:
            _, (receipt,) = verify_register_transaction((entry,), BLOCK_COMPUTE_LIMIT)
        except ScriptFailure:
            return False
        if receipt.budget_spent != raw.budget_spent:
            raise ValueError("program presentation changed the executed ticks")
        return True

    item, = relay_programs(((tx.context.leaf_version, program),), physical, accepts, plans=plans)
    codec = "raw" if item == program else "zstd-p2" if len(program) > WHOLE_LIMIT else "zstd"
    return codec, len(item), physical(0, item)


def record_spend(program, sibling, annex_size, self_transfer, sign_stream):
    tx = transaction(program, sibling, annex_size, self_transfer)
    stream = sign_stream(tx.context.digest(program, 0xffffffff))
    items = [stream, program, tx.control_block] + ([tx.context.annex] if tx.context.annex else [])
    record = dict(program=program.hex(), stream=stream.hex(), sibling=sibling.hex(),
                  annex_bytes=annex_size, self_transfer=self_transfer,
                  witness_sha256=sha256(serialize_witness(items)).hexdigest())
    replay(record)
    return record


def tree_spend(name, builder):
    filename, banks = TREES[name]
    old = load_vector(filename + ".json")
    def field(key):
        return bytes.fromhex(old[key])
    if name in ("wct", "wct-radix64"):
        profile = wct_compact.RADIX128 if name == "wct" else wct_compact.TREE
        main = wct_compact.program(field("public_seed_hex"), field("public_root_hex"), profile, packed=True)
    elif name in ("wct-fast", "wct-cold"):
        profile = wct_fast.GROUPED if name == "wct-fast" else wct_fast.COLD_SIGN
        main = wct_fast.program(field("public_key_hex"), profile, packed=True)
    elif name == "wct5":
        main = yukon_wct.program(field("commitment_hex"), packed=True)
    elif name == "ring":
        main = layered_ring_packed.program(field("ring_seed_hex"), field("upper_seed_hex"),
                                            field("upper_root_hex"))
    elif name in ("yukon-graph", "yukon-fors"):
        main = yukon_packed.program(field("commitment_hex"), graph=name == "yukon-graph")
    else:
        main = field("program_hex")
    program = deque_program(banks, main)
    if name in ("wct", "wct-radix64"):
        key, seed = wct_compact.keys(field("test_master_hex"), profile)
        heap = wct_compact.build_tree(builder, key, seed, 1, 0, "all", profile)
        if heap[16:32] != field("public_root_hex"):
            raise ValueError("WCT funding key mismatch")
        def sign(message):
            return wct_compact.sign(builder, key, seed, heap, message, profile)
    elif name in ("wct-fast", "wct-cold"):
        def sign(message):
            return wct_fast.sign(field("test_master_hex"), message, profile,
                                 builder=builder if name == "wct-fast" else None)
    elif name == "ring":
        def sign(message):
            return layered_ring.sign(field("test_master_hex"), field("ring_seed_hex"),
                                     field("upper_seed_hex"), message)
    else:
        if name == "wct5":
            module = yukon_wct
            key, seed = module.keys(field("test_master_hex"))
        elif name == "yukon-graph":
            module = yukon_register
            key, seed = module.keys(field("test_master_hex"))
        else:
            module = yukon_portable
            key, seed = field("test_secret_hex"), field("public_seed_hex")
        def sign(message):
            return seed + module.sign(key, seed, message)
    return record_spend(program, field("control_block_hex")[1:], 0,
                        name not in ("yukon-graph", "yukon-fors"), sign)


def one_time(name, nonce_search):
    if name in ("wots-27", "wots-28", "wots-29"):
        profile = {"wots-27": golf_wots.FULL_SUM_27, "wots-28": golf_wots.FULL_SUM_28,
                   "wots-29": golf_wots.EXPLICIT_TAIL}[name]
        key = golf_wots.OneTimeKey(profile)
        program = deque_program([(16, profile.lanes)], golf_wots.packed_program(key.commitment, profile))
        def sign(message):
            return key.public_seed + key.sign_once(message, nonce_search=nonce_search)
        old = load_vector("golf_wots" + (f"_{profile.lanes}" if profile.lanes != 29 else "") + "_spend.json")
    else:
        profile = int(name[5:], 16)
        key = compact_wots.CompactKey(profile)
        program = compact_wots.deque_verifier(profile, key.commitment)
        def sign(message):
            return key.public_seed + key.sign_once(message, nonce_search=nonce_search)
        old = next(r for r in load_vector("compact_wots_spends.json").values() if r["profile"] == profile)
    return record_spend(program, bytes.fromhex(old["sibling_hex"]),
                        0, False, sign)


def certified_directory():
    from compact_fips205 import key_fields
    from fips205_adapter import generate_keypair, sign, verify
    from fips205_spend import SIBLING_HASH
    from register_fips205 import declared_verifier
    private, public = generate_keypair()
    directory = slh.Directory.enroll_screened(private, public)
    program = declared_verifier(public, opening="witness", directory_root=directory.root)
    certificate = None
    def sign_stream(digest):
        nonlocal certificate
        signature = sign(private, digest)
        compact = directory.compress(digest, signature)
        certificate = signature[-slh.CERT_BYTES:]
        if slh.expand_signature(public, digest, directory.root, compact, certificate) != signature:
            raise ValueError("FIPS signature expansion mismatch")
        if not verify(public, digest, signature):
            raise ValueError("invalid SLH-DSA signature")
        return b"".join(key_fields(public)) + compact
    record = record_spend(program, SIBLING_HASH, 0, False, sign_stream)
    record["top_certificate"] = certificate.hex()
    return record


def shrincs(reference_path):
    spec = importlib.util.spec_from_file_location("shrincs_reference", reference_path)
    reference = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reference)
    # A separate fixture key keeps the stateful leaf index unique to this spend.
    seed = (sha256(b"RegScript SHRINCS bitcoin0 grouped ALU fixture / secret").digest()
            + sha256(b"RegScript SHRINCS bitcoin0 grouped ALU fixture / seed").digest()[:16])
    secret, public = reference.shrincs_keygen(seed, bytes([1, 8]))
    policies = [shrincs_packed.stateful_program(public), shrincs_packed.stateless_program(public)]
    for i, (name, position, indicator) in enumerate((
        ("shrincs-stateful", 143, 0xf7),
        ("shrincs-stateless", None, 0xff),
    )):
        sibling = tapleaf(policies[1 - i])
        def sign(message):
            signature = reference.shrincs_sign(message, shrincs_packed.CONTEXT, secret, position, bytes(16))
            if isinstance(signature, reference.Err) or not reference.shrincs_verify(
                    message, signature, shrincs_packed.CONTEXT, public):
                raise ValueError("invalid SHRINCS signature")
            # The committed leaf fixes the indicator. Never drop a different one.
            if signature[0] != indicator:
                raise ValueError("unexpected SHRINCS indicator")
            return signature[1:]
        yield name, record_spend(policies[i], sibling, 0, True, sign)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", nargs="*", help="signed example names to replay (default: all)")
    parser.add_argument("--transport", action="store_true", help="also verify and report the selected raw or compact Zstd witness")
    parser.add_argument("--generate", help="sign the named example; shrincs produces both paths")
    parser.add_argument("--tree-builder", type=Path)
    parser.add_argument("--nonce-search", type=Path)
    parser.add_argument("--shrincs-reference", type=Path)
    options = parser.parse_args()
    name = options.generate
    if name:
        if options.examples or options.transport:
            parser.error("choose replay or generation")
        if name == "shrincs":
            records = shrincs(options.shrincs_reference)
        elif name in TREES:
            records = [(name, tree_spend(name, options.tree_builder))]
        elif name == "compact-slh":
            records = [(name, certified_directory())]
        elif name.startswith("wots-"):
            records = [(name, one_time(name, options.nonce_search))]
        else:
            parser.error("unknown signature example")
        for example, record in records:
            (DIRECTORY / (example + ".json")).write_text(json.dumps(record, indent=2) + "\n")
    else:
        paths = {path.stem: path for path in DIRECTORY.glob("*.json")}
        if options.transport:
            print("name decoded_bytes stream_bytes ticks transport item_bytes witness_bytes")
        for name in options.examples or sorted(paths):
            if name not in paths:
                parser.error(f"unknown signed example: {name}")
            path = paths[name]
            program, stream, tx, result = replay(json.loads(path.read_text()))
            row = (path.stem, len(program), len(stream), result.budget_spent)
            if options.transport:
                row += transport_report(program, stream, tx, result)
            print(*row)
