"""Public verification and transaction sizing for the two-layer WCT5 spend."""

from dataclasses import replace
from hashlib import sha256
import hmac
import os
from pathlib import Path
import re
import subprocess
from unittest import TestCase, skipUnless

from fips205_spend import make_p2mr_transaction, verify_p2mr_commitment
from fixtures import load_vector
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness, tagged_hash
from wct_reference import chain_end, recover_root
from witness_stream import pack_stream
import wct_compact as wct


class CompactSpendTest(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = load_vector(wct.VECTOR)
        cls.seed = bytes.fromhex(cls.record["public_seed_hex"])
        cls.root = bytes.fromhex(cls.record["public_root_hex"])
        cls.signature = bytes.fromhex(cls.record["signature_hex"])
        cls.program = wct.program(cls.seed, cls.root)
        # The other leaf is an unspendable Tapscript OP_RETURN.
        sibling = tagged_hash(b"TapLeaf", bytes.fromhex("c0016a"))
        cls.tx = make_p2mr_transaction(cls.program, leaf_version=STACK_LEAF_VERSION,
                                       sibling_hash=sibling, output_scriptpubkey=None)

    def recover(self, signature, context):
        message = context.digest(self.program, 0xffffffff)
        return recover_root(self.seed, message, signature, layers=2, height=21, lanes=22,
                            bits=6, digit_sum=wct.TARGET, hashed_addresses=True)

    def test_bip_program_template(self):
        draft = Path(__file__).resolve().parents[1] / "yukon-register-signatures.md"
        template, = re.findall(r"```text\n([0-9a-f]+\n<s>\n[0-9a-f\n]+<top_root>)\n```", draft.read_text())
        script = template.replace("<s>", self.seed.hex()).replace("<top_root>", self.root.hex())
        body = bytes.fromhex(script)
        self.assertEqual(body, wct.program(self.seed, self.root, packed=True))
        self.assertEqual(bytes.fromhex("01 10 16") + body, bytes.fromhex(load_vector("deque/wct-radix64.json")["program"]))

    def test_radix128_signed_profile(self):
        record = load_vector(wct.RADIX128_VECTOR)
        seed = bytes.fromhex(record["public_seed_hex"])
        root = bytes.fromhex(record["public_root_hex"])
        signature = bytes.fromhex(record["signature_hex"])
        code = wct.program(seed, root, wct.RADIX128)

        draft = (Path(__file__).resolve().parents[1] / "yukon-register-signatures.md").read_text()
        offsets, = re.findall(r"^\| Zero-based byte offset \| (.*) \|$", draft, re.M)
        replacements, = re.findall(r"^\| Radix-128 byte \(hex\) \| (.*) \|$", draft, re.M)
        expected = bytearray(wct.program(seed, root, packed=True))
        for offset, value in zip(offsets.split(" | "), replacements.split(" | "), strict=True):
            expected[int(offset)] = int(value, 16)
        self.assertEqual(wct.program(seed, root, wct.RADIX128, packed=True), expected)
        self.assertEqual(bytes.fromhex("01 10 13") + expected, bytes.fromhex(load_vector("deque/wct.json")["program"]))
        master = bytes.fromhex(record["test_master_hex"])
        self.assertEqual(seed, hmac.digest(master, b"Bitcoin/P2MR/WCT-compact/radix128/v2/public", "sha256")[:16])

        result = wct.replay(record, wct.RADIX128)
        self.assertEqual(result, {key: record[key] for key in result})
        sizes = result["measurements"]
        self.assertEqual((len(signature), sizes["witness_bytes"], sizes["transaction_bytes"],
                          sizes["consumed_work"], sizes["remaining_work"]), (2424, 2682, 2778, 2609, 8775))
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=wct.SIBLING,
                                   output_scriptpubkey=None)
        message = tx.context.digest(code, 0xffffffff)

        def recover(sig):
            return recover_root(seed, message, sig, layers=2, height=21, lanes=19, bits=7,
                                digit_sum=1755, hashed_addresses=True)

        self.assertEqual(recover(signature), root)
        changed = bytearray(signature)
        changed[16 + 5 * (5 + 9) * 16] ^= 1  # First upper counter.
        self.assertNotEqual(recover(changed), root)
        with self.assertRaises(ScriptFailure):
            execute_register(code, pack_stream(changed), tx.control_block, sighash_context=tx.context)

    def test_key_derivation_and_signer_salt(self):
        master = bytes.fromhex(self.record["test_master_hex"])
        key = hmac.digest(master, b"Bitcoin/P2MR/WCT-compact/v1/secret", "sha256")
        public = hmac.digest(master, b"Bitcoin/P2MR/WCT-compact/v1/public", "sha256")[:16]
        self.assertEqual(public, self.seed)
        message = self.tx.context.digest(self.program, 0xffffffff)
        salt_prefix = hmac.digest(key, b"\x0a" + self.seed + message, "sha256")[:12]
        self.assertEqual(salt_prefix, self.signature[:12])

    def test_signed_p2mr_transfer(self):
        tx = self.tx
        self.assertEqual(len(self.signature), 2520)
        self.assertEqual(self.recover(self.signature, tx.context), self.root)
        self.assertTrue(verify_p2mr_commitment(self.program, tx.control_block, tx.output_program,
                                               expected_leaf_version=STACK_LEAF_VERSION))
        self.assertEqual(tx.serialized_output[9:], tx.context.input_scriptpubkey)
        self.assertEqual(len(tx.control_block), 33)
        self.assertIsNone(tx.context.annex)

        arguments = pack_stream(self.signature)
        result = execute_register(self.program, arguments, tx.control_block, sighash_context=tx.context)
        self.assertGreaterEqual(result.budget_remaining, 0)
        self.assertEqual(arguments, (self.signature,))
        witness = serialize_witness([*arguments, self.program, tx.control_block])
        full = tx.serialize(witness)
        self.assertEqual(len(full), len(tx.serialize()) + 2 + len(witness))
        self.assertEqual(len(full), 2874)
        self.assertEqual(self.record["signed_transaction_hex"], full.hex())
        self.assertEqual(self.record["wtxid"], sha256(sha256(full).digest()).digest()[::-1].hex())
        replayed = wct.replay(self.record)
        self.assertEqual(replayed, {key: self.record[key] for key in replayed})

    def test_witness_and_transaction_binding(self):
        def reject(signature, context):
            self.assertNotEqual(self.recover(signature, context), self.root)
            with self.assertRaises(ScriptFailure):
                execute_register(self.program, pack_stream(signature), self.tx.control_block,
                                 sighash_context=context)

        first_upper = 16 + 5 * (5 + 9) * 16
        upper_bytes = 4 + (22 + 21) * 16
        offsets = {
            "salt": 0,
            "first bottom chain": 16,
            "first bottom path": 16 + 5 * 16,
            "first upper counter": first_upper,
            "first upper chain": first_upper + 4,
            "second upper counter": first_upper + upper_bytes,
            "last upper sibling": len(self.signature) - 1,
        }
        for name, offset in offsets.items():
            with self.subTest(component=name):
                damaged = bytearray(self.signature)
                damaged[offset] ^= 1
                reject(bytes(damaged), self.tx.context)
        reject(self.signature[:-1], self.tx.context)
        reject(self.signature + b"\0", self.tx.context)
        reject(self.signature, replace(self.tx.context, sha_outputs=bytes(32)))


@skipUnless(os.environ.get("WCT_TREE"), "set WCT_TREE to the compiled offline tree helper")
class NativeTreeTest(TestCase):
    def test_private_key_authentication_path(self):
        key = bytes(range(32))
        seed = bytes(range(32, 48))
        tree, leaf, height = 0x10203, 5, 3
        base = sha256(b"\x0e" + seed + b"\x00" + tree.to_bytes(8, "big")).digest()[:17]
        nodes = []
        for index in range(1 << height):
            address = b"\x04" + base + index.to_bytes(3, "big")
            ends = []
            for lane in range(22):
                state = hmac.digest(key, b"\x09" + address + bytes([lane]), "sha256")[:16]
                ends.append(chain_end(address, lane, 0, state, 63))
            nodes.append(sha256(b"\x05" + address + b"".join(ends)).digest()[:16])

        path = []
        index = leaf
        for level in range(1, height + 1):
            path.append(nodes[index ^ 1])
            index //= 2
            prefix = base + level.to_bytes(3, "big")
            nodes = [sha256(prefix + (i // 2).to_bytes(3, "big") + nodes[i] + nodes[i + 1]).digest()[:16]
                     for i in range(0, len(nodes), 2)]

        for workers in (1, 3):
            with self.subTest(workers=workers):
                output = subprocess.run(
                    [os.environ["WCT_TREE"], str(height), "0", str(tree), str(leaf), str(workers)],
                    input=key + seed, capture_output=True, check=True,
                ).stdout
                self.assertEqual(output, nodes[0] + b"".join(path))
