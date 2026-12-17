"""Round-trip the standalone encoder through the native P2MR decoder."""

from random import Random
import unittest

from basic_zstd import encode_program
from p2mr_transport import LIMIT, WHOLE_LIMIT, decode_program, execution_schedule
from page_schedule import PAGE_BYTES, SLOTS, PagePlan


class BasicZstdTests(unittest.TestCase):
    def round_trip(self, program, plan=None):
        item = encode_program(program, plan=plan)
        self.assertIsNotNone(item)
        self.assertLess(len(item), len(program))
        witness_bytes = max(len(item), (len(program) + 15) // 16)
        self.assertEqual(decode_program(item, witness_bytes), program)
        return item

    def test_resident(self):
        # Published overlap vector with a trailing literal.
        item = self.round_trip(bytes.fromhex("767e") * 20 + b"\x51")
        self.assertEqual(item.hex(), "042918767e5101007b1c16")
        for length in (31, 32, 4095, 4096, WHOLE_LIMIT):
            with self.subTest(length=length):
                self.round_trip(b"A" * length)

    def test_long_sequences(self):
        # Exercise two-byte sequence counts and an explicit long distance
        # in one resident block with more than 4 KiB of raw literals.
        prefix = Random(0).randbytes(65536)
        repeated = b"".join(i.to_bytes(2, "little") + b"repeat" * 2 for i in range(1000))
        self.round_trip(prefix + prefix[:32768] + repeated)

    def test_page_schedule(self):
        # Page 64 can evict page 63 even when a matching string spans them.
        program = b"AB" * ((WHOLE_LIMIT + PAGE_BYTES) // 2)
        plan = PagePlan(len(program))
        reads = [WHOLE_LIMIT] + [i * PAGE_BYTES for i in range(SLOTS - 1)]
        for offset in reads:
            plan.touch(offset)
        schedule = execution_schedule(self.round_trip(program, plan), program)
        for offset in reads:
            schedule.touch(offset)
        plan.touch(WHOLE_LIMIT - 1)
        self.assertIsNone(encode_program(program, plan=plan))

    def test_scheduled_sizes(self):
        self.round_trip(b"A" * WHOLE_LIMIT + b"Z")  # final raw block
        self.round_trip(b"A" * LIMIT)

    def test_raw_fallback(self):
        for program in (b"", b"A" * 5, bytes(range(128)), Random(0).randbytes(WHOLE_LIMIT + 1),
                        bytes(LIMIT + 1)):
            self.assertIsNone(encode_program(program))
        with self.assertRaises(ValueError):
            encode_program(b"A" * 30, plan=PagePlan(31))
