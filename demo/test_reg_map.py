"""Exercise the page-priced register MAP leaf and both bounded kernels."""

from hashlib import sha256
import unittest

from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import emit, LITERAL, zeros
from register_stream import replay
from register_vm import MAP_LEAF_VERSION, Op, PAGE_PRICED_LEAF_VERSION, execute_register
from script_vm import ScriptFailure
from witness_stream import pack_pages


class RegisterMapTests(unittest.TestCase):
    def execute(self, code, payload=b"", *, version=MAP_LEAF_VERSION):
        tx = make_p2mr_transaction(code, leaf_version=version)
        return execute_register(code, pack_pages(payload), tx.control_block, research=True, sighash_context=tx.context)

    def test_signed_map_chain_spends(self):
        vector = load_vector("studies/register_map_spends.json")
        key = bytes.fromhex(vector["public_key_hex"])
        for name, expected_size in (("natural", 8254), ("funded", 13061)):
            with self.subTest(vector=name):
                report = replay(key, vector[name], leaf_version=MAP_LEAF_VERSION)
                self.assertEqual(report["program_bytes"], 200)
                self.assertEqual(report["witness_bytes"], expected_size)
                self.assertEqual(report["dispatches"], 151)
                self.assertEqual(report["work"], 2401 + 3 * report["rounds"])
                if name == "funded":
                    self.assertEqual(report["remaining"], 3 * (3570 - report["rounds"]))

    def test_hash_kernel_names_each_lane(self):
        # A zero-round chain map loads two identical states into the vector.
        # Distinct lane ordinals alone must distinguish the resulting hashes.
        expected = b"".join(sha256(i.to_bytes(2, "big") + b"A").digest()[:7] for i in (0, 1))
        code = b"".join((
            emit(Op.READ, 0, 2),
            emit(Op.MAP, 1, Op.CHAIN, zeros(0), 0, 0, 1, 1),
            emit(Op.MAP, 2, Op.HASH, zeros(0), 1, 2, 7),
            emit(Op.JOIN, 3, 1, 2),
            emit(Op.VERIFY_EQUAL, 3, LITERAL, len(expected)) + expected,
        ))
        self.assertEqual(self.execute(code, b"\x00\x00AA").hash_calls, 2)

    def test_kernel_and_leaf_activation(self):
        for kernel in (Op.PATH, Op.MAP, 255):
            with self.subTest(kernel=kernel), self.assertRaisesRegex(ScriptFailure, "unsupported.*kernel"):
                self.execute(emit(Op.MAP, 0, kernel))
        with self.assertRaisesRegex(ScriptFailure, "batched chains unavailable"):
            self.execute(emit(Op.CHAINS, 0))
        with self.assertRaisesRegex(ScriptFailure, "map unavailable"):
            self.execute(emit(Op.MAP, 0), version=PAGE_PRICED_LEAF_VERSION)
        with self.assertRaisesRegex(ScriptFailure, "vector input"):
            self.execute(emit(Op.MAP, 0, Op.HASH, zeros(0), zeros(0), 1, 16))
