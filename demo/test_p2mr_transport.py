"""Common P2MR transport and the standalone native ForHALF decoder."""
import ctypes as C
from pathlib import Path
import shlex
import os
import subprocess
import unittest
from tempfile import TemporaryDirectory

from fips205_spend import make_p2mr_transaction
from p2mr_transport import FOUR_H, decoded_size, encode_program, parse, relay_programs, resolve_program, wire
from script_vm import ScriptFailure, witness_size


ROOT = Path(__file__).resolve().parents[1]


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
