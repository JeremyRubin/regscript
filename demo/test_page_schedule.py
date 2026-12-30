"""Page replacement choices for one forward stream."""

import random
import unittest

from fips205_spend import make_p2mr_transaction
from page_schedule import PAGE_BYTES, PagePlan, PageSchedule, fifo_schedule, schedule_size
from program_alternatives import analyze_for_alternative
from program_schedule import analyze_schedule, analyze_zstd, explain_stock
from register_deque import BLOCK_COMPUTE_LIMIT, Routine, batch, call_routine, deque_program
from register_encoding import branch, constant, program_slice, trim_all, verify_equal
from register_validation import RegisterInput, verify_register_transaction
from register_vm import DEQUE_LEAF_VERSION, PolicyOp, policy_arg, policy_op
from schedule_report import report as schedule_report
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


# The reserved routine and 12 directory bytes put main exactly at page 64.
_PADDING = constant(0, bytes(508)) * 255 + constant(0, bytes(496))
_CONDITION = policy_arg(0) + policy_op(PolicyOp.SIZE, 1, 0)


def _large(main):
    return deque_program([(1, 1)] * 4, main, routines=[Routine(_PADDING)])


def _spend(program, stream=b""):
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    return RegisterInput(tx.context, (stream, program, tx.control_block))


def _trace(entry):
    plans = {}
    verify_register_transaction((entry,), BLOCK_COMPUTE_LIMIT, plans=plans)
    return plans[0]


class ProgramScheduleTests(unittest.TestCase):
    def assert_covers(self, program, expected, *streams):
        result = analyze_schedule(program)
        self.assertEqual((result.answer, result.tape), ("yes", expected))
        expiry = PageSchedule(len(program), result.tape).expiry
        for stream in streams or (b"",):
            trace = _trace(_spend(program, stream))
            self.assertTrue(all(a >= b for a, b in zip(expiry, trace.expiry, strict=True)))

    def test_resident_and_structural_success(self):
        self.assertEqual(analyze_schedule(_large(b"")).tape, b"")
        # The success marker in an uncalled routine bypasses all VM reads.
        code = deque_program([(1, 1)] * 4, call_routine(0), routines=[Routine(_PADDING), Routine(b"\xf0")])
        self.assert_covers(code, b"\0")
        self.assertEqual(analyze_schedule(code).scope, "execution only")
        match = PagePlan(len(code))
        match.expiry[0] = 64
        result = analyze_schedule(code, match_expiry=match.expiry)
        self.assertEqual((result.scope, result.tape), ("execution and matches", b"\x01"))
        self.assertEqual(match.expiry[1], 1)
        with self.assertRaises(ValueError):
            analyze_schedule(code, match_expiry=match.expiry[:-1])

    def test_extension_before_page_zero_read(self):
        code = _large(trim_all(0) + program_slice(0, 0, 1))
        self.assertEqual(analyze_schedule(code).tape, b"\x00")
        self.assertEqual(analyze_schedule(code, extensions=True).tape, b"\x01")
        self.assertEqual(explain_stock(code, 64, extensions=True)[0].execution_until, 64)
        # Calling the entire 64-page routine from page 64 needs all
        # occupied slots. The offline assembler report must see that call.
        blocked = _large(trim_all(0) + call_routine(0))
        self.assertEqual(schedule_report(blocked, "check")["arrival"], 64)

    def test_zstd_size_and_capacity_are_independent(self):
        from p2mr_transport import decode_program, execution_schedule

        # A one-byte program has no compact candidate, but needs no tape.
        tiny = analyze_zstd(b"\x00")
        self.assertEqual((tiny.schedule.answer, tiny.schedule.tape), ("yes", b""))
        self.assertIsNone(tiny.encoded_size)
        self.assertIsNone(tiny.item)

        # The selector, length, tape and block headers make this larger.
        noisy = b"\x00\xf0" + random.Random(0).randbytes(131071)
        large = analyze_zstd(noisy)
        self.assertEqual(large.schedule.answer, "yes")
        self.assertGreater(large.encoded_size, len(noisy))
        self.assertIsNone(large.item)

        code = _large(_CONDITION + branch(1, call_routine(0)))
        blocked = analyze_zstd(code, examples=(_spend(code, b"\x01x"),))
        self.assertLess(blocked.encoded_size, len(code))
        self.assertIs(blocked.schedule.program, code)
        self.assertEqual(blocked.schedule.answer, "no")
        self.assertIsNone(blocked.item)
        with self.assertRaisesRegex(ValueError, "no shared tape"):
            blocked.schedule.checked_item(b"")

        # The default forward-only tape evicts page zero at page 64.
        code = _large(program_slice(0, 0, 1))
        good = analyze_zstd(code)
        self.assertEqual(good.schedule.scope, "execution and matches")
        self.assertIs(good.schedule.program, code)
        self.assertEqual(good.encoded_size, len(good.item))
        self.assertEqual(decode_program(good.item, len(code)), code)
        self.assertGreaterEqual(execution_schedule(good.item, code).expiry[0], 64)

    def test_size_program_needs_no_older_page(self):
        # Main begins on page 64. SIZE reads the decoded length, even
        # when the routine on pages 0..63 is no longer resident.
        code = _large(policy_op(PolicyOp.SIZE, 0, 15))
        self.assertEqual(_trace(_spend(code)).expiry, list(range(65)))
        self.assertEqual(analyze_schedule(code).tape, b"\0")

    def test_if_arms_share_the_incoming_frontier(self):
        # The true arm jumps forward to page 64. The false arm starts in
        # page zero and streams forward. Neither path needs a backward read.
        code = deque_program([], _CONDITION + branch(1, program_slice(0, 131072, 1), _PADDING + constant(0, b"") * 8))
        self.assert_covers(code, b"\0", b"\0", b"\x01x")
        # Literal zero skips a call which would exhaust the pool.
        self.assert_covers(_large(branch(0x10, call_routine(0))), b"\0")

    def test_forward_read_and_batch_return_order(self):
        # Place the call at the end of page zero. Only BATCH reads another
        # byte there (the terminator) after the callee reaches page 64.
        fn = Routine(program_slice(0, 131072, 1))
        for call, tape in ((call_routine(0), b"\0"), (batch([(0, [])]), b"\x02")):
            pad = PAGE_BYTES - len(deque_program([], call, routines=[fn]))
            prefix = constant(0, b"x") if pad % 2 else b""
            prefix += constant(0, b"") * ((pad - len(prefix)) // 2)
            main = prefix + call + branch(0x10, _PADDING)
            self.assert_covers(deque_program([], main, routines=[fn]), tape)

    def test_repeated_alias_inherits_ordinal(self):
        # The callee's indexed short slice first touches page one on visit
        # nine. Its alias has its own argument record. A long PROGRAM read
        # straddles pages two and three.
        routines = [Routine(program_slice(0, 0, 255, indexed=True)), Routine(b"", arity=1),
                    Routine(_PADDING)]
        call = call_routine(1, [b"x"], restore=True)
        main = bytes([0x50, 8, len(call)]) + call + program_slice(0, PAGE_BYTES * 3 - 1, 2)
        self.assert_covers(deque_program([], main, routines=routines), b"\x04")

    def test_only_a_successful_execution_proves_overflow(self):
        code = _large(_CONDITION + branch(1, call_routine(0)))
        skipped = _spend(code, b"\0")
        failed = _spend(code, b"\x01x!")  # leftover witness after the call
        result = analyze_schedule(code, examples=(skipped, failed))
        self.assertEqual(result.answer, "uncertain")
        self.assertIsNone(result.tape)
        result = analyze_schedule(code, examples=(_spend(code, b"\x01x"),))
        self.assertEqual((result.answer, result.arrival, result.older), ("no", 64, tuple(range(64))))

    def test_individually_schedulable_paths_without_common_tape(self):
        def read(first):
            return b"".join(program_slice(0, i * PAGE_BYTES, 1) for i in range(first, first + 32))
        code = _large(_CONDITION + branch(1, read(0), read(32)))
        examples = (_spend(code, b"\x01x"), _spend(code, b"\0"))
        for entry in examples:
            self.assertIsNotNone(_trace(entry).encode())
            self.assertEqual(analyze_schedule(code, examples=(entry,)).answer, "uncertain")
        self.assertEqual(analyze_schedule(code, examples=examples).answer, "no")

    def test_one_successful_execution_per_old_page(self):
        # Six input words choose one of 64 source pages. Every trace needs
        # precisely one older page, so it takes all 64 to disprove a common tape.
        def select(bit, page):
            if bit == 6:
                return program_slice(0, page * PAGE_BYTES, 1)
            return branch(bit, select(bit + 1, page | (1 << bit)), select(bit + 1, page))

        words = b"".join(policy_op(PolicyOp.LOAD32, i) for i in range(6))
        code = _large(words + select(0, 0))
        examples = tuple(_spend(code, b"".join(((i >> j) & 1).to_bytes(4, "little") for j in range(6)))
                         for i in range(64))
        self.assertEqual(analyze_schedule(code, examples=examples[:-1]).answer, "uncertain")
        result = analyze_schedule(code, examples=examples)
        self.assertEqual((result.answer, result.arrival, result.older), ("no", 64, tuple(range(64))))
        with self.assertRaises(ValueError):
            analyze_schedule(code, examples=examples + examples[:1])

    def test_fixed_match_can_block_the_only_free_slot(self):
        main = b"".join(program_slice(0, i * PAGE_BYTES, 1) for i in range(63))
        code = _large(main)
        self.assert_covers(code, b"\x3f")
        report = explain_stock(code, 64)
        self.assertEqual(report[0].read.offset, 0)
        self.assertEqual(report[0].read.slice_at, 64 * PAGE_BYTES + 3)
        match = PagePlan(len(code))
        match.check_match(64 * PAGE_BYTES, 4, PAGE_BYTES)
        result = analyze_schedule(code, match_expiry=match.expiry, examples=(_spend(code),))
        self.assertEqual((result.answer, result.scope), ("no", "execution and matches"))
        self.assertEqual((result.arrival, result.older), (64, tuple(range(64))))

    def test_routine_and_stock_match_pages_share_the_pool(self):
        import basic_zstd
        import compact_zstd

        for routine_pages, match_pages in ((55, 8), (56, 8), (59, 4), (60, 3), (60, 4)):
            with self.subTest(routine_pages=routine_pages, match_pages=match_pages):
                # The seven directory bytes and first literal fill 512 bytes.
                # Only the first routine executes. The second provides distinct
                # strings for stock Zstd matches in main on page 64.
                hot = constant(0, bytes(501)) + constant(0, bytes(508)) * (4 * routine_pages - 1)
                rng = random.Random(0)
                cold = b"".join(constant(0, rng.randbytes(508)) for _ in range(4 * (64 - routine_pages)))
                tail = cold[-match_pages * PAGE_BYTES:]
                copied = b"".join(tail[i+600:i+640] for i in range(0, len(tail), PAGE_BYTES))
                main = call_routine(0) + constant(0, copied)
                code = deque_program([], main, routines=[Routine(hot), Routine(cold)])
                self.assertEqual(len(code) - len(main), 64 * PAGE_BYTES)

                raw = _spend(code)
                trace = _trace(raw)
                self.assertEqual([i for i in range(64) if trace.expiry[i] == 64],
                                 list(range(routine_pages)))
                plan = PagePlan(len(code))
                self.assertIsNotNone(compact_zstd.encode(code, plan))
                self.assertEqual([i for i in range(64) if plan.expiry[i] == 64],
                                 list(range(64 - match_pages, 64)))
                report = explain_stock(code, 64)
                self.assertEqual([p.page for p in report if p.match_until == 64],
                                 list(range(64 - match_pages, 64)))
                self.assertEqual([p.page for p in report if p.execution_until == 64],
                                 list(range(routine_pages)))
                self.assertEqual(report[0].read.call_at, 64 * PAGE_BYTES + 1)

                result = analyze_zstd(code, examples=(raw,))
                if routine_pages + match_pages == 63:
                    self.assertEqual(result.schedule.tape, bytes([routine_pages]))
                    # The returned item must actually spend with its new tape.
                    _trace(RegisterInput(raw.context, (b"", result.item, raw.witness[2])))
                else:
                    self.assertEqual((result.schedule.answer, result.schedule.arrival), ("no", 64))
                    self.assertEqual(result.schedule.older, tuple(range(64)))
                    # The same spend fits with independent-page matches.
                    item = basic_zstd.encode_program(code, plan=trace)
                    self.assertIsNotNone(item)
                    alternative = analyze_for_alternative(result.schedule)
                    self.assertIs(alternative.schedule.program, code)
                    self.assertEqual(alternative.item, item)
                    _trace(RegisterInput(raw.context, (b"", alternative.item, raw.witness[2])))

    def test_repeat_retains_one_extra_page_across_tiny_calls(self):
        # Each two-byte routine starts on its own page. Skip the intervening
        # filler routines and make all 63 calls in a single 126-byte body.
        pair = constant(0, b"")
        routines = [Routine(pair), Routine(pair * (PAGE_BYTES // 2 - 1))] * 63
        calls = b"".join(call_routine(2 * i) for i in range(63))
        prefix = deque_program([], b"", routines=routines)
        # Put the first call header in the last byte of page 63, its ID on
        # page 64. Only a second iteration needs to reread that header.
        prefix += pair * ((64 * PAGE_BYTES - 4 - len(prefix)) // 2)
        self.assertEqual(len(prefix) + 4, 64 * PAGE_BYTES)
        self.assert_covers(prefix + bytes([0x50, 0, len(calls)]) + calls, b"\x3f")
        twice = prefix + bytes([0x50, 1, len(calls)]) + calls
        result = analyze_schedule(twice, examples=(_spend(twice),))
        self.assertEqual((result.answer, result.arrival, result.older), ("no", 64, tuple(range(64))))

    def test_forward_program_sweep_and_late_backward_reads(self):
        from hashlib import sha256
        from register_encoding import hash_segments

        # Chain 256 consecutive 512-byte slices, ending on page 64.
        # The loop and digest check stay in the first 512 bytes, outside
        # the hashed interval and on the only page that must stay live.
        body = program_slice(0, 512, 512, indexed=True) + hash_segments(1, 32, 1, 0)
        sweep = constant(1, bytes(32)) + bytes([0x50, 255, len(body)]) + body
        data = branch(0x10, _PADDING + constant(0, bytes(508)))
        digest = bytes(32)
        template = deque_program([], sweep + verify_equal(1, digest) + data)
        for start in range(512, 257 * 512, 512):
            digest = sha256(digest + template[start:start + 512]).digest()
        code = deque_program([], sweep + verify_equal(1, digest) + data)
        self.assertEqual(_trace(_spend(code)).expiry, [64, *range(1, 65)])
        self.assertEqual(analyze_schedule(code).tape, b"\x01")

        # A single byte per page, read at the end, needs every old page.
        code += b"".join(program_slice(0, i * PAGE_BYTES, 1) for i in reversed(range(64)))
        result = analyze_schedule(code, examples=(_spend(code),))
        self.assertEqual((result.answer, result.arrival, result.older), ("no", 64, tuple(range(64))))

    def test_pinned_routines_after_event_limit(self):
        # The skipped batch exhausts the event budget. The live batch
        # starts on page 63 and calls a routine on pages 0..62 from 64.
        hot = constant(0, bytes(508)) * (62 * 4)
        prefix = deque_program([], b"", routines=[Routine(hot)])
        prefix += constant(0, b"") * ((64 * PAGE_BYTES - 4 - len(prefix)) // 2)
        body = batch([(0, [])])
        skipped = branch(0x10, batch([(0, [])] * 100_001))
        once = prefix + bytes([0x50, 0, len(body)]) + body + skipped
        result = analyze_schedule(once)
        self.assertEqual(result.answer, "yes")
        self.assertEqual(PageSchedule(len(once), result.tape).expiry[63], 63)

        # A second iteration also needs the batch header on page 63.
        twice = prefix + bytes([0x50, 1, len(body)]) + body + skipped
        result = analyze_schedule(twice, examples=(_spend(twice),))
        self.assertEqual((result.answer, result.arrival), ("no", 64))

    def test_summary_reuse_and_work_limits(self):
        # Do not expand the 2**100 call tree or 256**4 loop visits.
        body = program_slice(0, 0, 1)
        for _ in range(4):
            body = bytes([0x50, 255, len(body)]) + body
        routines = [Routine(body)] + [Routine(call_routine(i) * 2) for i in range(100)]
        code = deque_program([], call_routine(100), routines=routines + [Routine(_PADDING)])
        self.assertEqual(analyze_schedule(code).answer, "yes")
        code = deque_program([], call_routine(0) * 100_001, routines=[Routine(body)])
        result = analyze_schedule(code)
        self.assertEqual(result.answer, "uncertain")
        self.assertIn("events", result.reason)


class AlternativeTests(unittest.TestCase):
    @staticmethod
    def batch_program(*, split=False, watch=False):
        # The two-record batch ends on page 63. Its second call advances
        # to page 64 and reads pages 0..62. Only ff pins the caller.
        rng = random.Random(12)
        first = constant(0, b"")
        second = program_slice(0, 64 * PAGE_BYTES, 1)
        second += b"".join(constant(0, rng.randbytes(508) if i < 32 else bytes(508)) for i in range(251))
        second += constant(0, bytes(495))
        calls = call_routine(0) + call_routine(1) if split else batch([(0, []), (1, [])])
        prefix = b""
        if watch:
            # Only the second iteration reads the batch header. Both
            # reads happen before the frontier reaches page 64.
            body = program_slice(1, 64 * PAGE_BYTES - 5, 1, indexed=True)
            prefix = bytes([0x50, 1, len(body)]) + body + verify_equal(1, b"\x5d")
        main = constant(0, bytes(508)) * 3 + constant(0, bytes(504 - len(prefix))) + prefix + calls + first
        return deque_program([], main, routines=[Routine(first), Routine(second)])

    def test_verdict_and_alternative_are_independent(self):
        program = self.batch_program()
        pending = explain_stock(program, 64)
        self.assertEqual(pending[-1].read.offset, 64 * PAGE_BYTES - 1)
        self.assertIsNone(pending[-1].read.call_at)
        raw = _spend(program)
        expected = self.batch_program(split=True)
        for examples, answer in [((), "uncertain"), ((raw,), "no")]:
            original = analyze_zstd(program, examples=examples)
            alternative = analyze_for_alternative(original.schedule)
            self.assertEqual(original.schedule.answer, answer)
            self.assertEqual(original.schedule.older, tuple(range(64)))
            self.assertIsNone(original.item)
            self.assertEqual(alternative.schedule.answer, "yes")
            self.assertEqual(alternative.schedule.program, expected)
            self.assertEqual(alternative.schedule.tape, b"\x3f")
            rebuilt = _spend(expected)
            _trace(RegisterInput(rebuilt.context, (b"", alternative.item, rebuilt.witness[2])))

    def test_no_rewrite_for_observable_batch_or_no_candidate(self):
        program = self.batch_program(watch=True)
        # Splitting gives a different byte to an indexed PROGRAM slice.
        _trace(_spend(program))
        changed = self.batch_program(split=True, watch=True)
        self.assertIsNotNone(analyze_zstd(changed).item)
        with self.assertRaisesRegex(ScriptFailure, "equality"):
            _trace(_spend(changed))
        self.assertIsNone(analyze_for_alternative(analyze_zstd(program).schedule))
        program = _large(call_routine(0))
        for examples in [(), (_spend(program),)]:
            result = analyze_schedule(program, examples=examples)
            self.assertIsNone(analyze_for_alternative(result))
        self.assertIsNone(analyze_for_alternative(analyze_schedule(b"\0")))

    def test_move_independent_routine_and_retarget_call(self):
        # A three-byte check straddles the boundary between pages 62
        # and 63. The first routine already needs every preceding page.
        rng = random.Random(12)
        hot = b"".join(constant(0, rng.randbytes(508) if i < 32 else bytes(508)) for i in range(247))
        hot += constant(0, bytes(497))
        a = constant(0, bytes(508)) * 3
        routines = [Routine(hot), Routine(a + constant(0, bytes(507))),
                    Routine(verify_equal(1, b"X")), Routine(a + constant(0, bytes(506)))]
        main = b"\x01\x01" + call_routine(0) + call_routine(2)
        program = deque_program([], main, routines=routines)
        result = analyze_schedule(program, examples=(_spend(program, b"X"),))
        self.assertEqual(result.answer, "no")
        hints = schedule_report(program, "suggest", explain=True)["hints"]
        self.assertEqual(len(hints), 1)
        hint = hints[0]
        self.assertEqual((hint["page"], hint["length"]), (62, 3))
        self.assertEqual(sorted(map(abs, hint["shifts"])), [1, 2])
        for delta in hint["shifts"]:
            start = hint["start"] + delta
            self.assertEqual(start // PAGE_BYTES, (start + 2) // PAGE_BYTES)

        alternative = analyze_for_alternative(result)
        expected = deque_program([], b"\x01\x01" + call_routine(2) + call_routine(3),
                                 routines=[routines[i] for i in (1, 3, 0, 2)])
        self.assertEqual(alternative.schedule.program, expected)
        rebuilt = _spend(expected, b"X")
        _trace(RegisterInput(rebuilt.context, (b"X", alternative.item, rebuilt.witness[2])))
        with self.assertRaisesRegex(ScriptFailure, "equality"):
            _trace(RegisterInput(rebuilt.context, (b"Y", alternative.item, rebuilt.witness[2])))


if __name__ == "__main__":
    unittest.main()
