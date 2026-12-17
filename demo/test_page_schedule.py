"""Page replacement choices for one forward 4HALF stream."""

import unittest

from page_schedule import PAGE_BYTES, PagePlan, PageSchedule, schedule_size
from p2mr_transport import wire
from script_vm import ScriptFailure


class PageScheduleTests(unittest.TestCase):
    def test_length_and_padding(self):
        self.assertEqual(schedule_size(131072), 0)
        self.assertEqual(schedule_size(131073), 1)
        self.assertEqual(schedule_size(4000000), 1418)
        for tape in (b"", b"\x40", b"\x80", b"\x00\x00"):
            with self.assertRaises(ScriptFailure):
                PageSchedule(131073, tape)

    def test_replacement_order(self):
        # Keep 0 and all four incoming pages. The lowest eligible slots
        # for arrivals 64 through 67 are 1, 2, 3 and 4, in that order.
        size = 68 * PAGE_BYTES
        plan = PagePlan(size)
        for page in (67, 0, 64, 65, 66):
            plan.touch(page * PAGE_BYTES)
        self.assertEqual(plan.encode(), bytes.fromhex("813010"))
        schedule = PageSchedule(size, plan.encode())
        for page in (63, 1, 64, 2, 65, 3, 66, 4, 67, 0, 64, 65, 66):
            schedule.touch(page * PAGE_BYTES)
        for page in (1, 2, 3, 4):
            with self.assertRaises(ScriptFailure):
                schedule.touch(page * PAGE_BYTES)

    def test_repeated_slot_and_full_pool(self):
        schedule = PageSchedule(66 * PAGE_BYTES, b"\0\0")
        schedule.touch(65 * PAGE_BYTES)
        with self.assertRaises(ScriptFailure):
            schedule.touch(64 * PAGE_BYTES)

        plan = PagePlan(131073)
        plan.touch(131072)
        for page in range(63):
            plan.touch(page * PAGE_BYTES)
        self.assertEqual(plan.encode(), b"\x3f")
        plan.touch(63 * PAGE_BYTES)
        self.assertIsNone(plan.encode())

    def test_destination_crosses_replacement_boundary(self):
        # A three-byte match copies source bytes 0,1,2. Replacing page 0
        # makes byte 1 unavailable just as the decoder enters page 64.
        stream = wire.encode_tokens(131074, [65, (65535, 1), (65535, 1), (3, 131071)])
        plan = PagePlan(131074)
        self.assertEqual(wire.decode(stream, check_match=plan.check_match), b"A" * 131074)
        self.assertEqual(plan.encode(), b"\x01")
        bad = PageSchedule(131074, b"\0")
        with self.assertRaises(ScriptFailure):
            wire.decode(stream, check_match=bad.check_match)
        good = PageSchedule(131074, plan.encode())
        self.assertEqual(wire.decode(stream, check_match=good.check_match), b"A" * 131074)
        # Authentication leaves execution at the start of the program.
        good.touch(PAGE_BYTES)
        good.touch(131072)
        with self.assertRaises(ScriptFailure):
            good.touch(PAGE_BYTES)

    def test_source_crosses_page_boundary(self):
        schedule = PageSchedule(131075, b"\x01")
        # The first source byte is live. The next two are in evicted page 1.
        with self.assertRaises(ScriptFailure):
            schedule.check_match(131072, 3, 63 * PAGE_BYTES + 1)
        # When both boundaries are crossed together, the last source
        # byte in page 0 is copied before the slot is replaced.
        PageSchedule(131074, b"\0").check_match(131071, 3, 63 * PAGE_BYTES)

    def test_overlapping_match_needs_its_newly_produced_bytes(self):
        stream = wire.encode_tokens(131074, [65, (65535, 1), (65535, 1), (3, 1)])
        # A decoder that repeats only the initial pattern could miss this
        # logical read of the last byte produced in page 63.
        with self.assertRaises(ScriptFailure):
            wire.decode(stream, check_match=PageSchedule(131074, b"\x3f").check_match)


if __name__ == "__main__":
    unittest.main()
