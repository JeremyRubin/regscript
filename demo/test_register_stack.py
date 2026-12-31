"""Exercise the scalar register verifier with a main stack of hash operands."""

from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import re
import unittest

from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import LITERAL, deque_verifier, emit, stack_program, static_repeat
from register_stream import FIPS_FIXED_WORK, FIPS_MAX_WORK, replay, replay_bip
from register_vm import (
    register_work_budget, DEQUE_LEAF_VERSION, Op, STACK_DEST, STACK_LEAF_VERSION, STREAM_LEAF_VERSION,
    execute_register, indexed_byte, stack_items,
)
from script_vm import ScriptFailure
from witness_stream import pack_pages, pack_stream


class RegisterStackTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        vector = load_vector("studies/register_stack_spend.json")
        cls.key = bytes.fromhex(vector["public_key_hex"])
        cls.sample = vector["funded"]

    def execute(self, code, payload=b"", *, research=False):
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION)
        items = pack_pages(payload) if research else pack_stream(payload)
        return execute_register(code, items, tx.control_block, sighash_context=tx.context,
                                research=research)

    def test_signed_scalar_program(self):
        report = replay(self.key, self.sample, leaf_version=STACK_LEAF_VERSION)
        self.assertEqual(report["program_bytes"], 194)
        self.assertEqual(len(stack_program(self.key, indexed_digits=False)), 199)
        for field in ("witness_bytes", "rounds", "work", "dispatches"):
            self.assertEqual(report[field], self.sample[field])
        self.assertEqual(report["remaining"], 3 * (3570 - report["rounds"]))

    def test_exact_bip_script_and_key_substitution(self):
        directory = Path(__file__).parent
        vector = load_vector("fips205_deque_spend.json")
        draft = (directory.parent / "slh-dsa-sha2-128s-script.md").read_text()
        _, section = draft.split("\n### Script\n")
        section = re.split(r"(?m)^#{2,3} ", section, maxsplit=1)[0]
        listing, = re.findall(r"(?ms)^```text\n(.*?)^```$", section)
        code = bytes.fromhex(" ".join(line.partition("#")[0] for line in listing.splitlines()))
        self.assertEqual(code, bytes.fromhex(vector["program_hex"]))
        self.assertEqual(replay_bip(vector)["program_bytes"], 167)

        other_key = bytes(range(32))
        expected = code[:3] + other_key[:16] + code[19:21] + other_key[16:] + code[37:]
        self.assertEqual(deque_verifier(other_key), expected)
        for size in (31, 33):
            with self.subTest(size=size), self.assertRaises(ValueError):
                deque_verifier(bytes(size))

    def test_pure_signature_binds_key_message_and_every_component(self):
        fixture = load_vector("fips205_deque_spend.json")
        key = bytes.fromhex(fixture["public_key_hex"])
        code = deque_verifier(key)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        sig = bytes.fromhex(fixture["unpadded"]["signature_hex"])

        def spend(stream, context=tx.context, **kwargs):
            return execute_register(code, [stream], tx.control_block, sighash_context=context, **kwargs)

        for offset in (0, 16):
            changed = bytearray(key)
            changed[offset] ^= 1
            with self.subTest(key_offset=offset), self.assertRaisesRegex(ScriptFailure, "commitment mismatch"):
                tx.context.authenticate_leaf(deque_verifier(bytes(changed)), tx.control_block)
        with self.assertRaisesRegex(ScriptFailure, "equality"):
            spend(sig, replace(tx.context, lock_time=tx.context.lock_time + 1))
        # R, FORS secret and sibling, WOTS+ message and checksum chains,
        # first XMSS sibling and the last sibling in the top layer.
        wots = 1 + 14 * 13
        for index in (0, 1, 2, wots, wots + 32, wots + 34, wots + 35, 490):
            changed = bytearray(sig)
            changed[16 * index] ^= 1
            with self.subTest(index=index), self.assertRaisesRegex(ScriptFailure, "equality"):
                spend(bytes(changed))
        with self.assertRaisesRegex(ScriptFailure, "stream exhausted"):
            spend(sig[:-1])
        with self.assertRaisesRegex(ScriptFailure, "unconsumed witness"):
            spend(sig + b"\x00")

        work = fixture["unpadded"]["work"]
        self.assertEqual(spend(sig, compute_ticks=work).budget_remaining, 0)
        with self.assertRaisesRegex(ScriptFailure, "budget exhausted"):
            spend(sig, compute_ticks=work - 1)

    def test_unpadded_standard_signature(self):
        vector = load_vector("fips205_deque_spend.json")
        self.assertEqual(vector["unpadded"]["annex_bytes"], 0)
        result = replay_bip(vector, "unpadded")
        self.assertEqual((result["stream_bytes"], result["witness_bytes"], result["dispatches"]),
                         (7856, 8062, 392))
        sample = vector["unpadded"]
        trace = trace_verify(bytes.fromhex(vector["public_key_hex"]), bytes.fromhex(sample["sighash_hex"]),
                             bytes.fromhex(sample["signature_hex"]))
        fragments = sum((5 * max(14 - digit, 0) + 7) // 8
                        for layer in trace.wots_digits for digit in layer)
        self.assertEqual(result["work"], FIPS_FIXED_WORK + 2 * result["rounds"] + fragments)
        self.assertEqual(result["remaining"], register_work_budget(result["witness_bytes"]) - result["work"])
        self.assertLessEqual(FIPS_MAX_WORK, register_work_budget(result["witness_bytes"]))

    def test_candidate_excludes_archived_instruction_sets(self):
        code = emit(Op.READ, 0, 2) + static_repeat(2, emit(Op.HASH, 1, 16, 1, indexed_byte(0)))
        with self.assertRaisesRegex(ScriptFailure, "selector"):
            self.execute(code, b"xy")
        tx = make_p2mr_transaction(b"", leaf_version=STREAM_LEAF_VERSION)
        with self.assertRaisesRegex(ScriptFailure, "leaf version"):
            execute_register(b"", (), tx.control_block, sighash_context=tx.context)

    def test_partial_stack_drain_preserves_output_order(self):
        # Drain the two newest outputs, leaving the first for the next hash.
        push = emit(Op.READ, STACK_DEST, 1)
        digest = sha256(b"bc").digest()
        expected = sha256(b"a" + digest).digest()
        code = b"".join((
            push, static_repeat(2, push),
            emit(Op.HASH, 1, 32, 1, stack_items(2)),
            emit(Op.HASH, 1, 32, 2, stack_items(1), 1),
            emit(Op.VERIFY_EQUAL, 1, LITERAL, 32), expected,
        ))
        self.execute(code, b"abc")

    def test_stack_and_ordinal_bounds(self):
        invalid = (
            (emit(Op.HASH, 1, 16, 1, stack_items(1)), b""),
            (emit(Op.READ, STACK_DEST, 1), b"x"),
            (emit(Op.HASH, 1, 16, 1, indexed_byte(0)), b""),
            (emit(Op.READ, 0, 1) + static_repeat(2, emit(Op.HASH, 1, 16, 1, indexed_byte(0))), b"x"),
        )
        for code, payload in invalid:
            with self.subTest(code=code.hex()), self.assertRaises(ScriptFailure):
                self.execute(code, payload)

    def test_candidate_reserves_archived_vector_headers(self):
        # These bytes encode SUCCESS in the candidate. The historical stack
        # profile rejected the vector operations of the earlier study leaves.
        for op in (Op.CHAINS, Op.MAP, Op.COLLECT):
            with self.subTest(op=op):
                code = emit(op, 1)
                self.assertEqual(self.execute(code).decoded_positions, 0)
                with self.assertRaisesRegex(ScriptFailure, "unavailable|unknown"):
                    self.execute(code, research=True)


if __name__ == "__main__":
    unittest.main()
