"""Spend validation for the guarded graph and its fixed-sum hypertree."""

from dataclasses import replace
from pathlib import Path
import re
import unittest

from compare_fips205 import funding_annex
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_vm import register_witness_for_work, STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness
from witness_stream import pack_stream
import yukon_packed
import yukon_portable as fors
import yukon_register as graph
import yukon_wct as wct


class YukonGraphTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector(graph.VECTOR)
        cls.program = graph.program(bytes.fromhex(cls.vector["commitment_hex"]))
        cls.stream = bytes.fromhex(cls.vector["public_seed_hex"] + cls.vector["signature_hex"])
        cls.annex = b"\x50" + bytes(cls.vector["annex_bytes"] - 1)
        cls.tx = make_p2mr_transaction(cls.program, cls.annex, leaf_version=STACK_LEAF_VERSION,
                                       sibling_hash=graph.SIBLING)

    def test_bip_program_listings(self):
        draft = Path(__file__).resolve().parents[1] / "yukon-register-signatures.md"
        prefixes = re.findall(r"```text\n([0-9a-f\n]+)```", draft.read_text())
        self.assertEqual(len(prefixes), 3)
        profiles = (("wct5", wct, "01 10 1a"), ("yukon-fors", fors, "01 10 16"),
                    ("yukon-graph", graph, "02 10 16 04 0c"))
        for prefix, (name, profile, directory) in zip(prefixes, profiles, strict=True):
            commitment = bytes.fromhex(load_vector(profile.VECTOR)["commitment_hex"])
            body = bytes.fromhex(prefix) + commitment
            compiled = (wct.program(commitment, packed=True) if profile is wct else
                        yukon_packed.program(commitment, graph=profile is graph))
            self.assertEqual(body, compiled)
            self.assertEqual(bytes.fromhex(directory) + body, bytes.fromhex(load_vector(f"deque/{name}.json")["program"]))

    def test_signed_transaction(self):
        checked = graph.replay(self.vector)
        self.assertEqual({field: self.vector[field] for field in checked}, checked)
        self.assertEqual(checked["measurements"]["work"], graph.VERIFICATION_WORK)
        items = [*pack_stream(self.stream), self.program, self.tx.control_block]
        minimum_witness = register_witness_for_work(graph.VERIFICATION_WORK)
        annex = funding_annex(items, minimum_witness)
        self.assertIsNone(annex)
        self.assertGreaterEqual(len(serialize_witness(items)), minimum_witness)

    def test_rejects_changed_authorization(self):
        def run(stream, context, annex):
            return execute_register(self.program, pack_stream(stream), self.tx.control_block,
                                    sighash_context=context, annex=annex)

        with self.assertRaises(ScriptFailure):
            run(self.stream, replace(self.tx.context, sha_outputs=bytes(32)), self.annex)
        for offset in (32, 48, 32 + graph.BOTTOM_BYTES - 1, len(self.stream) - 1):
            with self.subTest(offset=offset):
                changed = bytearray(self.stream)
                changed[offset] ^= 1
                with self.assertRaises(ScriptFailure):
                    run(changed, self.tx.context, self.annex)
        with self.assertRaises(ScriptFailure):
            run(self.stream, replace(self.tx.context, annex=None), None)
