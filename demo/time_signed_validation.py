"""Time one scalar VM pass over each published spend, with a prepared transaction."""

import platform
from statistics import median
from timeit import repeat

from compact_slh_signatures import key_fields
from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import stack_program
from register_stream import witness_stream
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import witness_size
from witness_stream import pack_stream


def measure(name, vector, args, annex_length=0, sibling=SIBLING_HASH):
    code = bytes.fromhex(vector["program_hex"])
    annex = b"\x50" + bytes(annex_length - 1) if annex_length else None
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION, sibling_hash=sibling)
    if tx.context.digest(code, 0xffffffff).hex() != vector["sighash_hex"]:
        raise ValueError("fixture transaction digest mismatch")
    items = [*args, code, tx.control_block]
    if annex is not None:
        items.append(annex)
    w = witness_size(items)

    def run():
        return execute_register(code, args, tx.control_block, sighash_context=tx.context, annex=annex)

    result = run()
    ms = 1000 * median(repeat(run, repeat=9, number=25)) / 25
    print(f"{name}: witness={w} work={result.budget_spent} "
          f"dispatches={result.decoded_positions} explicit_sha_blocks={result.hash_compression_blocks} "
          f"median_ms={ms:.3f}")


if __name__ == "__main__":
    print(platform.python_implementation(), platform.python_version(), platform.system(), platform.machine())
    v = load_vector("golf_wots_27_spend.json")
    measure("27-chain WOTS", v, pack_stream(bytes.fromhex(v["public_seed_hex"] + v["signature_hex"])),
            sibling=bytes.fromhex(v["sibling_hex"]))
    v = load_vector("fips205_scalar_199_spend.json")
    for name in ("funded", "unpadded"):
        sample = v[name]
        public_key = bytes.fromhex(sample.get("public_key_hex", v["public_key_hex"]))
        args = pack_stream(witness_stream(public_key, bytes.fromhex(sample["signature_hex"])))
        measure(f"FIPS 205 ({name})", {**sample, "program_hex": stack_program(public_key).hex()},
                args, sample["annex_bytes"])
    v = load_vector("compact_slh_spend.json")
    fields = b"".join(key_fields(bytes.fromhex(v["public_key_hex"])))
    measure("subtree directory", v, pack_stream(fields + bytes.fromhex(v["compact_signature_hex"])),
            v["annex_bytes"])
