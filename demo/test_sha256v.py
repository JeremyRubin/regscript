"""Exact raw SHA256 vectors for the candidate stack-vector hash opcode."""

from hashlib import sha256
import unittest

from fips205_spend import make_p2mr_transaction
from script_vm import (
    CostSchedule, ScriptFailure, decode_script_num, encode_script, execute,
)


CONTROL = bytes([0xC2]) + bytes(32)
SEED = bytes(range(16))
LEFT = bytes(range(16, 32))
RIGHT = bytes(range(32, 48))
R = bytes(range(48, 64))
ROOT = bytes(range(64, 80))
CONTEXT = b"Bitcoin/P2MR/SLH-DSA-SHA2-128s"


def address_fields(kind: int) -> list[bytes]:
    return [
        bytes([2]), bytes.fromhex("0102030405060708"), bytes([kind]),
        (7).to_bytes(4, "big"), (1).to_bytes(4, "big"),
        (3).to_bytes(4, "big"),
    ]


def run(parts: list[bytes], result_length: int, *, schedule=None):
    script = encode_script([len(parts), result_length, "SHA256V"])
    return execute(
        script, parts, witness_items=[*parts, script, CONTROL],
        require_cleanstack=False,
        cost_schedule=schedule or CostSchedule(),
    )


class Sha256VTests(unittest.TestCase):
    def test_exact_fips_addressed_hash_inputs(self):
        cases = [
            (0, [LEFT], 102, 2),       # F
            (2, [LEFT, RIGHT], 118, 2),  # H
            (4, [LEFT] * 14, 310, 5),  # FORS roots T_14
            (1, [LEFT] * 35, 646, 11), # WOTS+ public key T_35
        ]
        for kind, children, length, blocks in cases:
            with self.subTest(kind=kind):
                parts = [SEED, bytes(48), *address_fields(kind), *children]
                self.assertTrue(all(len(part) <= 520 for part in parts))
                self.assertEqual(sum(map(len, parts)), length)
                result = run(parts, 16)
                self.assertEqual(
                    result.stack, (sha256(b"".join(parts)).digest()[:16],)
                )
                self.assertEqual(result.hash_calls, 1)
                self.assertEqual(result.hash_compression_blocks, blocks)
                self.assertEqual(result.budget_spent, blocks + (len(parts) + 7) // 8)

        t35_parts = [SEED, bytes(48), *address_fields(1), *([LEFT] * 35)]
        self.assertEqual(len(t35_parts), 43)
        self.assertEqual(run(t35_parts, 16).stack[0].hex(),
                         "fea0ea89ea46ef6974d69a1751579f93")
        packed_address = b"".join(address_fields(1))
        packed_parts = [SEED, bytes(48), packed_address, *([LEFT] * 35)]
        self.assertEqual(len(packed_parts), 38)
        self.assertEqual(run(packed_parts, 16).stack, run(t35_parts, 16).stack)

    def test_exact_pure_h_msg_hash_inputs(self):
        sighash = bytes(range(32))
        pure_prefix = bytes([0, len(CONTEXT)]) + CONTEXT
        self.assertEqual(len(pure_prefix), 32)
        inner_parts = [R, SEED, ROOT, pure_prefix, sighash]
        inner = run(inner_parts, 32)
        self.assertEqual(inner.stack,
                         (sha256(b"".join(inner_parts)).digest(),))
        self.assertEqual(inner.hash_compression_blocks, 2)

        outer_parts = [R, SEED, inner.stack[0], bytes(4)]
        outer = run(outer_parts, 30)
        self.assertEqual(outer.stack[0].hex(),
                         "1a5c4fb448caed30af0be6700704d6b13389889181a7518e0b31e6699367")
        self.assertEqual(outer.hash_compression_blocks, 2)

    def test_h_msg_inner_uses_the_transaction_sighash(self):
        pure_prefix = bytes([0, len(CONTEXT)]) + CONTEXT
        script = encode_script([0, "PUSHSIGHASH", 5, 32, "SHA256V"])
        transaction = make_p2mr_transaction(script)
        parts = [R, SEED, ROOT, pure_prefix]
        result = execute(
            script, parts,
            witness_items=[*parts, script, transaction.control_block],
            sighash_context=transaction.context, require_cleanstack=False,
        )
        sighash = transaction.context.digest(script, 0xFFFFFFFF)
        self.assertEqual(
            result.stack,
            (sha256(R + SEED + ROOT + pure_prefix + sighash).digest(),),
        )

    def test_fips_h_msg_hash_and_fors_parse_compose_in_script(self):
        sighash = bytes(range(32))
        pure_prefix = bytes([0, len(CONTEXT)]) + CONTEXT
        inner = sha256(R + SEED + ROOT + pure_prefix + sighash).digest()
        parts = [R, SEED, inner, bytes(4)]
        script = encode_script([
            4, 30, "SHA256V", 0, 12, 14, 0, "UNPACK",
        ])
        result = execute(
            script, parts, witness_items=[*parts, script, CONTROL],
            require_cleanstack=False,
        )
        digest = sha256(b"".join(parts)).digest()[:30]
        self.assertEqual(
            tuple(map(decode_script_num, result.stack)),
            tuple(
                (int.from_bytes(digest[:21], "big") >> (168 - 12 * (i + 1)))
                & 0xFFF for i in range(14)
            ),
        )

    def test_segment_boundaries_do_not_change_digest(self):
        self.assertEqual(run([b"a", b"bc"], 32).stack,
                         run([b"ab", b"c"], 32).stack)
        self.assertEqual(run([b""], 32).stack, (sha256(b"").digest(),))

    def test_invalid_counts_lengths_and_aggregate_size(self):
        for parts, count, result_length, message in [
            ([], 0, 32, "out of range"),
            ([b"x"] * 65, 65, 32, "out of range"),
            ([b"x"], 1, 0, "out of range"),
            ([b"x"], 1, 33, "out of range"),
            ([b"x"], 2, 32, "stack underflow"),
            ([bytes(520), bytes(505)], 2, 32, "exceeds 1024"),
        ]:
            with self.subTest(count=count, result_length=result_length,
                              message=message):
                script = encode_script([count, result_length, "SHA256V"])
                with self.assertRaisesRegex(ScriptFailure, message):
                    execute(script, parts,
                            witness_items=[*parts, script, CONTROL])

        for bad_number in (b"\x01\x00", b"\x80", b"\x00"):
            with self.subTest(bad_number=bad_number):
                script = encode_script([bad_number, 32, "SHA256V"])
                with self.assertRaisesRegex(ScriptFailure,
                                            "Script number exceeds length limit|nonminimal"):
                    execute(script, [b"x"],
                            witness_items=[b"x", script, CONTROL])

        script = encode_script([1, 32, "SHA256V"])
        with self.assertRaisesRegex(ScriptFailure,
                                    "SHA256V segment exceeds 520 bytes"):
            execute(script, [bytes(521)],
                    witness_items=[bytes(521), script, CONTROL],
                    max_stack_element_size=1024)

    def test_skipped_call_and_budget_failure(self):
        skipped = encode_script([0, "IF", 1, 16, "SHA256V", "ENDIF", 1])
        result = execute(skipped, (), witness_items=[skipped, CONTROL])
        self.assertEqual(result.hash_calls, 0)
        self.assertEqual(result.budget_spent, 0)

        class ExpensiveSchedule(CostSchedule):
            def sha256v(self, item_count: int, total_length: int) -> int:
                return 1_000_000

        script = encode_script([1, 16, "SHA256V"])
        with self.assertRaisesRegex(ScriptFailure, "validation budget exhausted"):
            execute(script, [b"x"], witness_items=[b"x", script, CONTROL],
                    cost_schedule=ExpensiveSchedule())


if __name__ == "__main__":
    unittest.main()
