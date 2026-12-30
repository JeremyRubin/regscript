"""Common P2MR transport, compact Zstd and deterministic relay."""
from pathlib import Path
import unittest

from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from page_schedule import PAGE_BYTES, PagePlan
from p2mr_transport import (
    LIMIT, WHOLE_LIMIT, decode_program, decoded_size, encode_program,
    execution_schedule, relay_programs, resolve_program,
)
from script_vm import ScriptFailure, witness_size


# The first byte above 128 KiB requires one six-bit slot choice.
BOUNDARY = bytes.fromhex("04 fe01000200 00 44000008410100fc9f0742"
                         " 02000241 02000241 02000241 02000241 02000241 02000241 02000241 0900005a")


class TransportTests(unittest.TestCase):
    def test_wire_and_commitments(self):
        for program, item in (
            (bytes.fromhex("767e") * 20 + b"\x51", bytes.fromhex("042918767e5101007b1c16")),
            (b"\x61" * 31 + b"\x51", bytes.fromhex("04201061510100221002")),
        ):
            with self.subTest(program_bytes=len(program)):
                self.assertEqual(encode_program(program), item)
                for sibling in (None, bytes(range(32))):
                    for version in (0xc0, 0xda, 0xce):  # Tapscript, RegScript, unassigned
                        tx = make_p2mr_transaction(program, leaf_version=version, sibling_hash=sibling)
                        control = tx.control_block
                        size = witness_size([program, control])
                        self.assertEqual(resolve_program(program, control, tx.context, size), program)
                        physical = witness_size([item, control])
                        if version == 0xc0:
                            with self.assertRaisesRegex(ScriptFailure, "raw P2MR commitment"):
                                resolve_program(item, control, tx.context, physical)
                        else:
                            self.assertEqual(resolve_program(item, control, tx.context, physical), program)
                    self.assertEqual(decoded_size(item, physical), len(program))
                    self.assertEqual(decode_program(item, physical), program)
        tx = make_p2mr_transaction(b"\x61" * 31 + b"\x51", leaf_version=0xc0, sibling_hash=None)
        self.assertEqual(tx.output_program.hex(), "93479595b5c48351c9bb1d9aa446c427cfb7024400e4de5aa25f3075519b1d1a")
        tx = make_p2mr_transaction(b"\x61" * 31 + b"\x51", leaf_version=0xce, sibling_hash=None)
        self.assertEqual(tx.output_program.hex(), "05a17d3e6249552271eaba1c5246badefe478f9b0552b219087e930ecb978df3")
        for raw in (b"", b"\x04", b"\x05", item):
            tx = make_p2mr_transaction(raw, leaf_version=0xc0)
            self.assertEqual(resolve_program(raw, tx.control_block, tx.context,
                                             witness_size([raw, tx.control_block])), raw)

    def test_reject_streams_before_dispatch(self):
        published = bytes.fromhex("042918767e5101007b1c16")
        program = bytes.fromhex("767e") * 20 + b"\x51"
        tx = make_p2mr_transaction(program, leaf_version=0xda)
        for item in (published[:-1], published + b"\0", published[:-1] + b"\0",
                     b"\x05" + published[1:], b"\x04" + bytes(8), b"\x04\xfd\x29\0" + published[2:],
                     b"\x04" + compact_size(LIMIT + 1) + bytes(1500), b"\x04\x27" + published[2:]):
            with self.subTest(item=item.hex()), self.assertRaises(ScriptFailure):
                resolve_program(item, tx.control_block, tx.context, 2000)
            with self.assertRaises(ScriptFailure):
                decode_program(item, LIMIT)
        valid_but_different = encode_program(program[:-1] + b"\x52")
        with self.assertRaisesRegex(ScriptFailure, "commitment mismatch"):
            resolve_program(valid_but_different, tx.control_block, tx.context, 1000)
        for control in (b"\xdb" + bytes(32), b""):
            with self.assertRaises(ScriptFailure):
                resolve_program(published, control, tx.context, 1000)

    def test_expansion_and_capacity(self):
        for length in (16 * 128, WHOLE_LIMIT, LIMIT):
            item = encode_program(b"A" * length)
            minimum = length // 16
            self.assertEqual(decoded_size(item, minimum), length)
            self.assertEqual(decode_program(item, minimum), b"A" * length)
            for physical in (minimum - 1, len(item) - 1, LIMIT + 1):
                with self.assertRaises(ScriptFailure):
                    decoded_size(item, physical)
        tx = make_p2mr_transaction(b"\x61" * 31 + b"\x51", leaf_version=0xce, sibling_hash=None)
        self.assertEqual(tx.output_program.hex(), "05a17d3e6249552271eaba1c5246badefe478f9b0552b219087e930ecb978df3")
        for raw in (b"", bytes(range(128)), bytes(LIMIT + 1)):
            self.assertIsNone(encode_program(raw))

    def test_p2_boundary_and_raw_authentication(self):
        small = b"A" * WHOLE_LIMIT
        self.assertEqual(encode_program(small), bytes.fromhex("04fe0000020008410100fcff391002"))
        program = small + b"Z"
        self.assertEqual(encode_program(program), BOUNDARY)
        tx = make_p2mr_transaction(program, leaf_version=0xc0, sibling_hash=None)
        self.assertEqual(tx.output_program.hex(), "f2c0d97ad970e891201098ca29ef1257a89fc010b5fd893e023cd70c42ecd462")
        with self.assertRaisesRegex(ScriptFailure, "raw P2MR commitment"):
            resolve_program(BOUNDARY, tx.control_block, tx.context, 8193)
        tx = make_p2mr_transaction(program, leaf_version=0xce, sibling_hash=None)
        self.assertEqual(resolve_program(BOUNDARY, tx.control_block, tx.context, 8193), program)
        with self.assertRaisesRegex(ScriptFailure, "expansion limit"):
            resolve_program(BOUNDARY, tx.control_block, tx.context, 8192)
        # A complete tagged item can itself be the committed raw program.
        raw = make_p2mr_transaction(BOUNDARY, leaf_version=0xda)
        result = resolve_program(BOUNDARY, raw.control_block, raw.context, 8193)
        self.assertEqual(result, BOUNDARY)
        self.assertIsNone(execution_schedule(BOUNDARY, result))

    def test_p2_match_and_noncanonical_choices(self):
        program = b"AB" * 65541
        draft = (Path(__file__).resolve().parents[1] / "p2mr-program-compression.md").read_text()
        example = draft.split("### Scheduled item\n", 1)[1]
        canonical = bytes.fromhex(example.split("```text\n", 1)[1].split("```", 1)[0])
        self.assertEqual(encode_program(program), canonical)
        tx = make_p2mr_transaction(program, leaf_version=0xda, sibling_hash=None)
        self.assertIn(tx.output_program.hex(), example)
        for item in (canonical, canonical[:6] + b"\x3e" + canonical[7:]):
            self.assertEqual(resolve_program(item, tx.control_block, tx.context, 8193), program)
        # The final match requires page 63 after the first eviction.
        stale = canonical[:6] + b"\x3f" + canonical[7:]
        with self.assertRaisesRegex(ScriptFailure, "invalid compact Zstd stream"):
            resolve_program(stale, tx.control_block, tx.context, 8193)

    def test_p2_rejections(self):
        for item in (BOUNDARY[:6], BOUNDARY[:6] + BOUNDARY[7:],
                     BOUNDARY[:6] + b"\x40" + BOUNDARY[7:],
                     BOUNDARY[:7] + b"\x05" + BOUNDARY[8:],
                     BOUNDARY[:7] + b"\x46" + BOUNDARY[8:],
                     BOUNDARY[:-1], BOUNDARY + b"\0"):
            with self.subTest(item=item.hex()), self.assertRaises(ScriptFailure):
                decode_program(item, LIMIT)

    def test_p2_relay_uses_execution_plan(self):
        program = b"A" * WHOLE_LIMIT + b"Z"
        plan = PagePlan(len(program))
        plan.touch(WHOLE_LIMIT)
        plan.touch(0)
        # Retaining page 0 changes the first eligible slot to 1.
        planned = BOUNDARY[:6] + b"\x01" + BOUNDARY[7:]
        for size, selected in ((8193, planned), (8192, program)):
            self.assertEqual(relay_programs(((0xda, program),), lambda i, x: size, lambda items: True,
                                            plans={0: plan}), (selected,))
        for offset in range(PAGE_BYTES, WHOLE_LIMIT, PAGE_BYTES):
            plan.touch(offset)
        self.assertIsNone(encode_program(program, plan=plan))
        self.assertEqual(relay_programs(((0xda, program),), lambda i, x: 8193, lambda items: True,
                                        plans={0: plan}), (program,))

    def test_transaction_relay(self):
        programs = (b"A" * 511, b"B" * 511, b"C" * 511)
        leaves = ((0xda, programs[0]), (0xda, programs[1]), (0xc0, programs[2]))
        encoded = tuple(encode_program(p) for p in programs)
        def physical(index, item):
            return witness_size([bytes(100), item, b"\xc1"])
        with self.assertRaisesRegex(ScriptFailure, "unknown P2MR leaf version"):
            relay_programs(((0xce, programs[0]),), physical, lambda items: True)
        compact = encoded[:2] + programs[2:]
        self.assertEqual(relay_programs(leaves, physical, lambda items: True), compact)
        tried = []
        def raw_only(items):
            tried.append(items)
            return items == programs
        self.assertEqual(relay_programs(leaves, physical, raw_only), programs)
        self.assertEqual(tried, [compact, programs])
        with self.assertRaisesRegex(ScriptFailure, "no standard"):
            relay_programs(leaves, physical, lambda items: False)
        # Input zero's short physical witness cannot fund 511 decoded bytes.
        result = relay_programs(leaves, lambda i, item: len(item) + 4 if i == 0 else physical(i, item),
                                lambda items: True)
        self.assertEqual(result, (programs[0], encoded[1], programs[2]))


if __name__ == "__main__":
    unittest.main()
