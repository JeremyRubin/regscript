"""Common P2MR transport and the standalone native 4HALF decoder."""
import ctypes as C
from pathlib import Path
import shlex
import os
import subprocess
import unittest
from tempfile import TemporaryDirectory

from fips205_spend import make_p2mr_transaction
from page_schedule import PAGE_BYTES, PagePlan
from p2mr_transport import (
    FOUR_H, FOUR_H_P2, WHOLE_LIMIT, decode_program, decoded_size,
    encode_program, execution_schedule, parse, relay_programs, resolve_program, wire,
)
from script_vm import ScriptFailure, witness_size


ROOT = Path(__file__).resolve().parents[1]
# The first byte above 128 KiB requires one six-bit slot choice.
BOUNDARY = bytes.fromhex("05 010002 00 04 010082030100000000416c6becef9a5ec144ffefff3f")


def native_decoder(directory):
    so = Path(directory) / "four_h.so"
    subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++17", "-O2",
                    "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                    ROOT / "p2mr-program-compression/four_h.cpp", "-o", so], check=True)
    lib = C.CDLL(str(so))
    lib.p2mr_4h_size.argtypes = [C.c_void_p, C.c_size_t, C.c_size_t, C.POINTER(C.c_size_t)]
    lib.p2mr_4h_size.restype = C.c_bool
    lib.p2mr_4h_decode.argtypes = [C.c_void_p, C.c_size_t, C.c_size_t, C.c_void_p, C.c_size_t]
    lib.p2mr_4h_decode.restype = C.c_bool
    return lib


class TransportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = TemporaryDirectory(prefix="p2mr-4h-test-")
        cls.addClassCleanup(temp.cleanup)
        cls.parser = parse.build_parser(temp.name)
        lib = native_decoder(temp.name)
        cls.size = lib.p2mr_4h_size
        cls.decode = lib.p2mr_4h_decode

    def check_stream(self, item, physical, expected):
        self.assertEqual(decoded_size(item, physical), len(expected))
        self.assertEqual(wire.decode(memoryview(item)[1:]), expected)
        size = C.c_size_t()
        self.assertTrue(self.size(item, len(item), physical, C.byref(size)))
        self.assertEqual(size.value, len(expected))
        out = C.create_string_buffer(len(expected))
        self.assertTrue(self.decode(item, len(item), physical, out, size))
        self.assertEqual(out.raw, expected)
        self.assertFalse(self.decode(item, len(item), physical, out, size.value + 1))

    def test_wire_and_commitments(self):
        for program, item in (
            (bytes.fromhex("767e") * 20 + b"\x51", bytes.fromhex("04290080630100000000618cc974e68f18d606630f")),
            (b"\x61" * 31 + b"\x51", bytes.fromhex("04200080030100000000418c23ec6f1769c1ec00")),
            (b"", bytes.fromhex("0400008003010000000020fcff7f1303")),
        ):
            with self.subTest(program_bytes=len(program)):
                self.assertEqual(encode_program(program, self.parser), item)
                for sibling in (None, bytes(range(32))):
                    tx = make_p2mr_transaction(program, leaf_version=0xc0, sibling_hash=sibling)
                    for presentation in (program, item):
                        physical = witness_size([presentation, tx.control_block])
                        self.assertEqual(resolve_program(presentation, tx.control_block, tx.context, physical), program)
                    self.check_stream(item, physical, program)
        tx = make_p2mr_transaction(b"\x61" * 31 + b"\x51", leaf_version=0xc0, sibling_hash=None)
        self.assertEqual(tx.output_program.hex(), "93479595b5c48351c9bb1d9aa446c427cfb7024400e4de5aa25f3075519b1d1a")
        for raw in (b"\x04", b"\x01", item):
            tx = make_p2mr_transaction(raw, leaf_version=0xc0)
            self.assertEqual(resolve_program(raw, tx.control_block, tx.context,
                                             witness_size([raw, tx.control_block])), raw)

    def test_reject_streams_before_dispatch(self):
        published = bytes.fromhex("04290080630100000000618cc974e68f18d606630f")
        program = bytes.fromhex("767e") * 20 + b"\x51"
        tx = make_p2mr_transaction(program, leaf_version=0xda)
        for item in (published[:-1], published + b"\0", published[:-1] + b"\x8f\0",
                     b"\x01" + published[1:], b"\x04" + bytes(8),
                     b"\x04" + (4_000_001).to_bytes(3, "little"),
                     b"\x04\x27" + published[2:]):
            with self.subTest(item=item.hex()), self.assertRaises(ScriptFailure):
                resolve_program(item, tx.control_block, tx.context, 1000)
            self.assertFalse(self.decode(item, len(item), 1000, C.create_string_buffer(41), 41))
        valid_but_different = FOUR_H + wire.encode_tokens(41, [*program[:-1], 0x52])
        self.check_stream(valid_but_different, 1000, program[:-1] + b"\x52")
        with self.assertRaisesRegex(ScriptFailure, "commitment mismatch"):
            resolve_program(valid_but_different, tx.control_block, tx.context, 1000)
        with self.assertRaises(ScriptFailure):
            resolve_program(published, b"\xdb" + bytes(32), tx.context, 1000)
        with self.assertRaises(ScriptFailure):
            resolve_program(published, b"", tx.context, 1000)

    def test_expansion_and_capacity(self):
        for length in (16 * 128, 4_000_000):
            tokens = [65]
            left = length - 1
            while left > wire.MAX_MATCH:
                tokens.append((wire.MAX_MATCH, 1))
                left -= wire.MAX_MATCH
            tokens.extend([65] * left if left < 3 else [(left, 1)])
            item = FOUR_H + wire.encode_tokens(length, tokens)
            minimum = max(len(item), (length + 15) // 16)
            self.check_stream(item, minimum, b"A" * length)
            for physical in (minimum - 1, len(item) - 1, 4_000_001):
                with self.assertRaises(ScriptFailure):
                    decoded_size(item, physical)
                self.assertFalse(self.decode(item, len(item), physical, None, length))
                self.assertFalse(self.size(item, len(item), physical, C.byref(C.c_size_t())))
        empty = encode_program(b"", self.parser)
        self.assertTrue(self.decode(empty, len(empty), len(empty) + 4, None, 0))
        self.assertFalse(self.size(None, 0, 1000, C.byref(C.c_size_t())))

    def test_recent_and_long_distance(self):
        duplicate = bytes.fromhex("040a0080030100000000419aef2f32f0300583c101")
        self.check_stream(duplicate, len(duplicate) + 4, b"XYYYYXYXYX")
        tokens = [97, 98, 99, (65538, 3), (3, 65540)]
        item = FOUR_H + wire.encode_tokens(65544, tokens)
        expected = b"abc" * 21847 + b"bca"
        self.check_stream(item, (len(expected) + 15) // 16, expected)

    def test_p2_boundary_and_raw_authentication(self):
        small = b"A" * WHOLE_LIMIT
        tagged = encode_program(small, self.parser)
        self.check_stream(tagged, 8192, small)
        self.assertEqual(decode_program(tagged, 8192), small)
        program = small + b"Z"
        self.assertEqual(encode_program(program, self.parser), BOUNDARY)
        self.check_stream(BOUNDARY[5:], 8193, program)
        tx = make_p2mr_transaction(program, leaf_version=0xc0, sibling_hash=None)
        self.assertEqual(tx.output_program.hex(), "f2c0d97ad970e891201098ca29ef1257a89fc010b5fd893e023cd70c42ecd462")
        self.assertEqual(resolve_program(BOUNDARY, tx.control_block, tx.context, 8193), program)
        with self.assertRaisesRegex(ScriptFailure, "expansion limit"):
            resolve_program(BOUNDARY, tx.control_block, tx.context, 8192)
        # A complete tagged item can itself be the committed raw program.
        raw = make_p2mr_transaction(BOUNDARY, leaf_version=0xda)
        result = resolve_program(BOUNDARY, raw.control_block, raw.context, 8193)
        self.assertEqual(result, BOUNDARY)
        self.assertIsNone(execution_schedule(BOUNDARY, result))

    def test_p2_match_crossing_and_noncanonical_choices(self):
        program = b"A" * 131074
        canonical = bytes.fromhex("05 020002 00 04 020082030100000000206dfec3ed1123ffffff1f")
        self.assertEqual(encode_program(program, self.parser), canonical)
        # The alternate stream ends with a match copying bytes 0, 1, 2.
        # Its second byte needs page 0 after entering page 64.
        alternate = bytes.fromhex("05 020002 01 04 020082630100000080416cf3979a5d7a997485ff8fff7fff7f")
        self.check_stream(alternate[5:], 8193, program)
        tx = make_p2mr_transaction(program, leaf_version=0xda, sibling_hash=None)
        self.assertEqual(tx.output_program.hex(), "842c39449ba8c75cb68fc7460441aad50c3e49fbe9a0a100ed10a7f6d9490f0f")
        for item in (canonical, alternate, alternate[:4] + b"\x02" + alternate[5:]):
            self.assertEqual(resolve_program(item, tx.control_block, tx.context, 8193), program)
        stale = alternate[:4] + b"\0" + alternate[5:]
        with self.assertRaisesRegex(ScriptFailure, "overwritten page"):
            resolve_program(stale, tx.control_block, tx.context, 8193)
        with self.assertRaisesRegex(ScriptFailure, "overwritten page"):
            decode_program(stale, 8193, lambda stream: wire.decode(stream))

    def test_p2_rejections(self):
        small = encode_program(b"A" * WHOLE_LIMIT, self.parser)
        for item in (BOUNDARY[5:], bytes.fromhex("05 000002") + small,
                     bytes.fromhex("05 010042") + BOUNDARY[4:],
                     BOUNDARY[:4], BOUNDARY[:4] + BOUNDARY[5:],
                     BOUNDARY[:4] + b"\x40" + BOUNDARY[5:],
                     BOUNDARY[:5] + FOUR_H_P2 + BOUNDARY[6:],
                     BOUNDARY[:5] + small, BOUNDARY[:-1], BOUNDARY + b"\0"):
            with self.subTest(item=item.hex()), self.assertRaises(ScriptFailure):
                decode_program(item, wire.MAX_OUTPUT)

    def test_p2_maximum(self):
        # A distance-one run needs the last byte of the previous page.
        # Alternate slots 0 and 1 for all 1,890 replacements.
        tokens = [65, (62_499, 1)] + [(62_500, 1)] * 63
        tape = bytes.fromhex("400004") * 472 + bytes.fromhex("4000")
        inner = FOUR_H + wire.encode_tokens(4_000_000, tokens)
        item = FOUR_H_P2 + (4_000_000).to_bytes(3, "little") + tape + inner
        self.assertEqual(decode_program(item, 250_000), b"A" * 4_000_000)
        with self.assertRaisesRegex(ScriptFailure, "expansion limit"):
            decode_program(item, 249_999)
        with self.assertRaisesRegex(ScriptFailure, "expansion limit"):
            decode_program(FOUR_H_P2 + (4_000_001).to_bytes(3, "little") + item[4:], 250_001)

    def test_p2_relay_uses_execution_plan(self):
        program = b"A" * WHOLE_LIMIT + b"Z"
        plan = PagePlan(len(program))
        plan.touch(WHOLE_LIMIT)
        plan.touch(0)
        # Retaining page 0 changes the first eligible slot to 1.
        planned = BOUNDARY[:4] + b"\x01" + BOUNDARY[5:]
        for size, selected in ((8193, planned), (8192, program)):
            self.assertEqual(relay_programs((program,), lambda i, x: size, lambda items: True,
                                            self.parser, plans={0: plan}), (selected,))
        for offset in range(PAGE_BYTES, WHOLE_LIMIT, PAGE_BYTES):
            plan.touch(offset)
        self.assertIsNone(encode_program(program, self.parser, plan=plan))
        self.assertEqual(relay_programs((program,), lambda i, x: 8193, lambda items: True,
                                        self.parser, plans={0: plan}), (program,))

    def test_transaction_relay(self):
        programs = (b"A" * 511, b"B" * 511, b"\x51")
        encoded = tuple(encode_program(p, self.parser) for p in programs)
        def physical(index, item):
            return witness_size([bytes(100), item, b"\xc1"])
        compact = encoded[:2] + programs[2:]
        self.assertEqual(relay_programs(programs, physical, lambda items: True, self.parser), compact)
        tried = []
        def raw_only(items):
            tried.append(items)
            return items == programs
        self.assertEqual(relay_programs(programs, physical, raw_only, self.parser), programs)
        self.assertEqual(tried, [compact, programs])
        with self.assertRaisesRegex(ScriptFailure, "no standard"):
            relay_programs(programs, physical, lambda items: False, self.parser)
        # Input zero's short physical witness cannot fund 511 decoded bytes.
        result = relay_programs(programs, lambda i, item: len(item) + 4 if i == 0 else physical(i, item),
                                lambda items: True, self.parser)
        self.assertEqual(result, (programs[0], encoded[1], programs[2]))


if __name__ == "__main__":
    unittest.main()
