"""Check the fast WCT funding key, public verifier and signed P2MR spend."""

from dataclasses import replace
from hashlib import sha256
import hmac
import os
from pathlib import Path
import re
from unittest import TestCase, skipUnless
from unittest.mock import patch

from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness, tagged_hash
from wct_reference import recover_root
from witness_stream import pack_stream
import wct_fast as wct
import yukon_portable
import yukon_wct


class FastSpendTest(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = load_vector(wct.GROUPED.vector_file)
        cls.public_key = bytes.fromhex(cls.record["public_key_hex"])
        cls.seed = bytes.fromhex(cls.record["public_seed_hex"])
        cls.signature = bytes.fromhex(cls.record["signature_hex"])
        cls.program = wct.program(cls.public_key)
        sibling = tagged_hash(b"TapLeaf", bytes.fromhex("c0016a"))
        cls.tx = make_p2mr_transaction(cls.program, leaf_version=STACK_LEAF_VERSION,
                                       sibling_hash=sibling, output_scriptpubkey=None)

    def test_specified_program(self):
        draft = Path(__file__).resolve().parents[1] / "fast-wct-signatures.md"
        prefix, = re.findall(r"```text\n([0-9a-f\n]+)<public_key>\n```", draft.read_text())
        body = bytes.fromhex(prefix) + self.public_key
        self.assertEqual(body, wct.program(self.public_key, packed=True))
        self.assertEqual(bytes.fromhex("01 10 21") + body, bytes.fromhex(load_vector("deque/wct-fast.json")["program"]))

    def test_keygen_compressions(self):
        blocks = 0

        def counted_sha256(data):
            nonlocal blocks
            blocks += (len(data) + 9 + 63) // 64
            return sha256(data)

        def counted_hmac(key, message, digestmod):
            # Charge both padded SHA messages without sharing a cached key prefix.
            self.assertEqual(len(key), 32)
            pad = key + bytes(64 - len(key))
            inner = counted_sha256(bytes(x ^ 0x36 for x in pad) + message).digest()
            return counted_sha256(bytes(x ^ 0x5c for x in pad) + inner).digest()

        for profile, expected in ((wct.GROUPED, 326_153), (wct.COLD_SIGN, 235_017)):
            record = load_vector(profile.vector_file)
            master = bytes.fromhex(record["test_master_hex"])
            blocks = 0
            with (self.subTest(profile=profile.domain),
                  patch.object(wct, "sha256", counted_sha256),
                  patch.object(yukon_wct, "sha256", counted_sha256),
                  patch.object(yukon_portable, "sha256", counted_sha256),
                  patch.object(hmac, "digest", counted_hmac)):
                self.assertEqual(wct.public_key(master, profile).hex(), record["public_key_hex"])
                self.assertEqual(blocks, record["measurements"]["keygen_compressions"])
                self.assertEqual(blocks, expected)

    def public_verify(self, signature, context):
        seed, opening = signature[:16], signature[16:]
        message = context.digest(self.program, 0xffffffff)
        root = recover_root(seed, message, opening, layers=3, height=15, top_height=9, graft_height=6,
                            lanes=33, bits=4, digit_sum=260, hashed_addresses=True)
        return root is not None and sha256(b"\x07" + seed + root).digest()[:16] == self.public_key

    def test_first_graft_sibling_from_master(self):
        master = bytes.fromhex(self.record["test_master_hex"])
        key = hmac.digest(master, b"Bitcoin/P2MR/WCT-fast/v2/secret", "sha256")
        seed = hmac.digest(master, b"Bitcoin/P2MR/WCT-fast/v2/public", "sha256")[:16]
        self.assertEqual(seed, self.signature[:16])
        message = self.tx.context.digest(self.program, 0xffffffff)
        digest = sha256(b"\x00" + seed + self.signature[16:32] + message).digest()
        position = (int.from_bytes(digest, "big") >> (256 - 152 - 45)) % (1 << 45)

        # The first graft sibling is an entire independently addressed forest.
        address = seed + (position ^ 1).to_bytes(8, "big")
        roots = []
        for tree in range(5):
            context = sha256(b"\x0d" + address + bytes([tree])).digest()[:17]
            root, _ = yukon_wct._subtree(key, context, 0, bottom=True, hashed_context=True)
            roots.append(root)
        sibling = sha256(b"\x0c" + address + b"".join(roots)).digest()[:16]
        offset = 32 + 5 * (5 + 9) * 16
        self.assertEqual(self.signature[offset:offset + 16], sibling)

    @skipUnless(os.environ.get("WCT_TREE"), "set WCT_TREE to the compiled tree builder")
    def test_sign_from_master(self):
        master = bytes.fromhex(self.record["test_master_hex"])
        message = self.tx.context.digest(self.program, 0xffffffff)
        self.assertEqual(wct.sign(master, message, builder=os.environ["WCT_TREE"]), self.signature)

    def test_signed_self_transfer(self):
        self.assertTrue(self.public_verify(self.signature, self.tx.context))
        self.assertEqual(len(self.signature), 3468)
        self.assertEqual(self.signature[:16], self.seed)
        self.assertIsNone(self.tx.context.annex)
        self.assertEqual(self.tx.serialized_output[9:], self.tx.context.input_scriptpubkey)
        self.assertEqual(len(self.tx.control_block), 33)

        arguments = pack_stream(self.signature)
        witness = serialize_witness([*arguments, self.program, self.tx.control_block])
        wire = self.tx.serialize(witness)
        self.assertLessEqual(len(wire), 3891)
        self.assertEqual(self.record["signed_transaction_hex"], wire.hex())
        self.assertEqual(self.record["wtxid"], sha256(sha256(wire).digest()).digest()[::-1].hex())
        replay = wct.replay(self.record)
        self.assertEqual(replay, {k: self.record[k] for k in replay})
        self.assertGreaterEqual(replay["measurements"]["remaining_work"], 0)

    def test_cold_sign_profile(self):
        profile = wct.COLD_SIGN
        record = load_vector(profile.vector_file)
        self.assertEqual(wct.make_vector(profile=profile), record)
        signature = bytes.fromhex(record["signature_hex"])
        seed, opening = signature[:16], signature[16:]
        digest = bytes.fromhex(record["sighash_hex"])
        key, derived_seed = wct.derive_keys(bytes.fromhex(record["test_master_hex"]), profile.domain)
        self.assertEqual(derived_seed, seed)
        with self.assertRaisesRegex(ValueError, "forest salt search exhausted"):
            yukon_wct.sign_forest(key, seed, digest, max_trials=1)

        def recover(data):
            return recover_root(seed, digest, data, layers=5, height=9, top_height=8,
                                graft_height=1, lanes=26, bits=5, digit_sum=480,
                                hashed_addresses=True, counter_bytes=2)

        public_key = bytes.fromhex(record["public_key_hex"])
        self.assertEqual(sha256(b"\x07" + seed + recover(opening)).digest()[:16], public_key)
        damaged = opening[:-1] + bytes([opening[-1] ^ 1])
        self.assertNotEqual(sha256(b"\x07" + seed + recover(damaged)).digest()[:16], public_key)
        with self.assertRaises(ScriptFailure):
            wct.replay({**record, "signature_hex": (seed + damaged).hex()}, profile)
        metrics = record["measurements"]
        self.assertEqual((len(signature), metrics["transaction_bytes"], metrics["remaining_work"]),
                         (3962, 4342, 13608))
        self.assertEqual(metrics["cold_sign_compressions"], 3_208_761)

    def test_invalid_spends(self):
        def reject(signature, context):
            self.assertFalse(self.public_verify(signature, context))
            with self.assertRaises(ScriptFailure):
                execute_register(self.program, pack_stream(signature), self.tx.control_block,
                                 sighash_context=context)

        first_graft = 32 + 5 * (5 + 9) * 16
        first_upper = first_graft + 6 * 16
        middle_upper = first_upper + 4 + (33 + 15) * 16
        last_upper = middle_upper + 4 + (33 + 15) * 16
        for offset in (0, 16, 32, 32 + 5 * 16, first_graft, first_upper - 1,
                       first_upper, first_upper + 4, middle_upper, last_upper, len(self.signature) - 1):
            with self.subTest(offset=offset):
                changed = bytearray(self.signature)
                changed[offset] ^= 1
                reject(bytes(changed), self.tx.context)
        reject(self.signature[:-1], self.tx.context)
        reject(self.signature + b"\x00", self.tx.context)
        reject(self.signature, replace(self.tx.context, sha_outputs=bytes(32)))
