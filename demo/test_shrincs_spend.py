"""Cross-check the specified SHRINCS byte templates and both signed payment paths."""

from dataclasses import replace
from pathlib import Path
import re
import unittest

from deque_signatures import replay as replay_packed
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from p2mr_hybrid_signatures import tapleaf
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness
from shrincs_spend import branches, replay
from shrincs_packed import CONTEXT, stateful_program, stateless_program
from witness_stream import pack_stream


class ShrincsSpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector("shrincs_spend.json")
        cls.public_key = bytes.fromhex(cls.vector["public_key_hex"])

    def test_historical_flat_spends(self):
        report = replay(self.vector)
        self.assertEqual(report["stateful"]["work"], 892)
        self.assertEqual(report["stateless"]["work"], 4478)

    def test_specified_byte_templates(self):
        draft = (Path(__file__).resolve().parents[1] / "shrincs-signatures.md").read_text()
        key_hex, = re.findall(r"`([0-9a-f]{96})`", draft)
        key = bytes.fromhex(key_hex)
        self.assertNotEqual(key, self.public_key)
        self.assertEqual(CONTEXT, b"bitcoin0")
        for name, compile_leaf in (("stateful", stateful_program), ("stateless", stateless_program)):
            section = draft.split(f"**{name.capitalize()} program ", 1)[1]
            template = section.split("```text\n", 1)[1].split("```", 1)[0]
            for i, part in enumerate(("<seed>", "<sl_root>", "<sf_root>")):
                template = template.replace(part, key[16 * i:16 * (i + 1)].hex())
            code = compile_leaf(key)
            self.assertEqual(bytes.fromhex(template), code)
            self.assertEqual(load_vector(f"deque/shrincs-{name}.json")["program"], code.hex())
            self.assertIn(b"\x00\x08bitcoin0", code)

    def test_packed_spends(self):
        spends = [replay_packed(load_vector(f"deque/shrincs-{path}.json"))
                  for path in ("stateful", "stateless")]
        self.assertEqual(spends[0][2].serialize(), spends[1][2].serialize())
        self.assertEqual(spends[0][1][16], 143)
        cases = ((b"\xf7", 181, 659, 879, 1257, 114), (b"\xff", 183, 5776, 5998, 6376, 284))
        for i, (indicator, size, payload, total, weight, dispatches) in enumerate(cases):
            program, stream, tx, result = spends[i]
            self.assertEqual(tx.control_block[1:], tapleaf(spends[1 - i][0]))
            witness = serialize_witness([stream, program, tx.control_block])
            self.assertEqual((len(program), len(stream), len(witness)), (size, payload, total))
            self.assertEqual(result.decoded_positions, dispatches)
            self.assertEqual(3 * len(tx.serialize()) + len(tx.serialize(witness)), weight)
            # The selected leaf already fixes the signature indicator.
            for damaged in (indicator + stream, stream[:-1], stream + b"\0",
                            stream[:-1] + bytes([stream[-1] ^ 1])):
                with self.subTest(path=i, length=len(damaged)), self.assertRaises(ScriptFailure):
                    execute_register(program, [damaged], tx.control_block, sighash_context=tx.context)
            with self.assertRaises(ScriptFailure):
                execute_register(program, [stream], tx.control_block,
                                 sighash_context=replace(tx.context, lock_time=1))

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
