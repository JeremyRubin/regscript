"""Cross-check the specified SHRINCS byte templates and both signed payment paths."""

from pathlib import Path
import unittest

from deque_signatures import replay as replay_packed
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from p2mr_hybrid_signatures import tapleaf
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness
from shrincs_spend import branches, replay
from shrincs_packed import stateful_program, stateless_program
from witness_stream import pack_stream


class ShrincsSpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector("shrincs_spend.json")
        cls.public_key = bytes.fromhex(cls.vector["public_key_hex"])

    def test_published_signed_spends(self):
        report = replay(self.vector)
        self.assertEqual(report["stateful"]["work"], 892)
        self.assertEqual(report["stateless"]["work"], 4478)

    def test_specified_byte_templates(self):
        draft = (Path(__file__).resolve().parents[1] / "shrincs-signatures.md").read_text()
        policies = (("stateful", stateful_program(self.public_key)),
                    ("stateless", stateless_program(self.public_key)))
        for name, code in policies:
            section = draft.split(f"**{name.capitalize()} program ", 1)[1]
            template = section.split("```text\n", 1)[1].split("```", 1)[0]
            for i, part in enumerate(("<seed>", "<sl_root>", "<sf_root>")):
                template = template.replace(part, self.public_key[16 * i:16 * (i + 1)].hex())
            self.assertEqual(bytes.fromhex(template), code)

    def test_packed_spends(self):
        spends = [replay_packed(load_vector(f"deque/shrincs-{path}.json"))
                  for path in ("stateful", "stateless")]
        for i, (indicator, weight) in enumerate(((b"\xf7", 1269), (b"\xff", 6390))):
            program, stream, tx, _ = spends[i]
            self.assertEqual(tx.control_block[1:], tapleaf(spends[1 - i][0]))
            witness = serialize_witness([stream, program, tx.control_block])
            self.assertEqual(3 * len(tx.serialize()) + len(tx.serialize(witness)), weight)
            # A second encoding with the upstream indicator must fail.
            with self.assertRaises(ScriptFailure):
                execute_register(program, [indicator + stream], tx.control_block, sighash_context=tx.context)

    def test_branch_proofs_and_signature_binding(self):
        cases = list(branches(self.public_key))
        for i, (name, code, tx) in enumerate(cases):
            with self.subTest(path=name):
                sibling_tx = cases[1 - i][2]
                self.assertEqual(tx.context.input_scriptpubkey, sibling_tx.context.input_scriptpubkey)
                with self.assertRaisesRegex(ScriptFailure, "commitment mismatch"):
                    tx.context.authenticate_leaf(code, sibling_tx.control_block)

                signature = bytes.fromhex(self.vector[name]["signature_hex"])
                args = pack_stream(signature)
                changed = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION,
                                                sibling_hash=tx.control_block[1:], output_scriptpubkey=b"\x51")
                with self.assertRaises(ScriptFailure):
                    execute_register(code, args, tx.control_block, sighash_context=changed.context)
                damaged = signature[:-1] + bytes([signature[-1] ^ 1])
                with self.assertRaises(ScriptFailure):
                    execute_register(code, pack_stream(damaged), tx.control_block, sighash_context=tx.context)


if __name__ == "__main__":
    unittest.main()
