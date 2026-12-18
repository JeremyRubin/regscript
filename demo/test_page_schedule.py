"""Page replacement choices for one forward stream."""

import unittest

from page_schedule import PAGE_BYTES, PagePlan, PageSchedule, fifo_schedule, schedule_size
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

    def test_fifo_wraparound(self):
        size = 4_000_000
        schedule = PageSchedule(size, fifo_schedule(size))
        last = (size - 1) // PAGE_BYTES
        self.assertEqual(schedule.expiry, [min(i + 63, last) for i in range(last + 1)])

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
        # With pages 0..55 needed by execution, page 56 would be next.
        # Its second byte is still needed after entering page 64.
        plan = PagePlan(131074)
        plan.touch(131072)
        for page in range(56):
            plan.touch(page * PAGE_BYTES)
        plan.check_match(131071, 3, 16383)
        self.assertEqual(plan.encode(), bytes([57]))
        bad = PageSchedule(131074, bytes([56]))
        with self.assertRaises(ScriptFailure):
            bad.check_match(131071, 3, 16383)
        good = PageSchedule(131074, plan.encode())
        good.check_match(131071, 3, 16383)
        # Authentication leaves execution at the start of the program.
        good.touch(57 * PAGE_BYTES)
        good.touch(131072)
        with self.assertRaises(ScriptFailure):
            good.touch(57 * PAGE_BYTES)

    def test_source_crosses_page_boundary(self):
        schedule = PageSchedule(131075, bytes([58]))
        # The first source byte is live. The next two are in evicted page 58.
        with self.assertRaises(ScriptFailure):
            schedule.check_match(131072, 3, 6 * PAGE_BYTES + 1)
        # When both boundaries are crossed together, the last source
        # byte in page 57 is copied before the slot is replaced.
        PageSchedule(131074, bytes([57])).check_match(131071, 3, 6 * PAGE_BYTES)

    def test_overlapping_match_needs_its_newly_produced_bytes(self):
        # A decoder that repeats only the initial pattern could miss this
        # logical read of the last byte produced in page 63.
        with self.assertRaises(ScriptFailure):
            PageSchedule(131074, b"\x3f").check_match(131071, 3, 1)


if __name__ == "__main__":
    unittest.main()
