"""Check the proposed finite codes and compare decoded ALU operations."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys
import unittest

from packing import OPS, SCALARS, canonical, full_layout, solve
from study import count_sites, ordered, projected, sites, wide

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))
from register_deque import DequeBank
from register_policy import PolicyOp, word
from script_vm import ScriptFailure
from test_register_packed import run_packed


def evaluate(vm, op, a, b):
    before = vm.budget
    value = vm.alu_value(PolicyOp[op], a, b, 3)
    return value, before - vm.budget


class PackingTests(unittest.TestCase):
    def test_entire_binary_domain(self):
        vm = run_packed(b"\x00", budget=100_000_000)
        vm.registers[:15] = [word(-i) for i in range(15)]
        vm.banks = [DequeBank(8, 6, variable=False) for _ in range(8)]
        for i, bank in enumerate(vm.banks):
            for j in range(6):
                bank.push(word(6 * i + j))
        self.assertEqual(len(SCALARS), 112)
        self.assertEqual(len(set(OPS)), 10)
        for truth, expected in [(False, 65488), (True, 59668)]:
            used = 0
            for form in full_layout(pair=True, words=True, truth=truth, share=True):
                ranks = set()
                for op, a, b in product(form.ops, SCALARS, SCALARS):
                    x = canonical(op, a, truth=truth)
                    y = canonical(op, b, truth=truth)
                    rank = form.encode(op, x, y)
                    ranks.add(rank)
                    decoded = form.decode(rank)
                    self.assertEqual(form.encode(*decoded), rank)
                    self.assertEqual(evaluate(vm, *decoded), evaluate(vm, op, a, b))
                    # Do not infer ordering from one VM state.
                    if op in ("SUB", "LT"):
                        self.assertEqual(decoded, (op, x, y))
                    else:
                        name = {"OR": "AND", "BOOLOR": "BOOLAND"}.get(op, op) if x == y else op
                        self.assertEqual(decoded[0], name)
                        self.assertEqual(sorted(decoded[1:]), sorted((x, y)))
                self.assertEqual(ranks, set(range(form.size)))
                with self.assertRaises(ValueError):
                    form.decode(form.size)
                used += form.size
            self.assertEqual(used, expected)

    def test_shared_diagonals_still_read_banks(self):
        vm = run_packed(b"\x00")
        for form in full_layout(pair=True, words=True, share=True):
            if form.shared:
                for op in form.ops:
                    decoded = form.decode(form.encode(op, 0x40, 0x40))
                    with self.assertRaises(ScriptFailure):
                        evaluate(vm, *decoded)

    def test_capacity(self):
        # The best 256-code choice is not part of the best 450-code choice.
        hits = Counter({("ADD", 1, 2): 4, ("NUMEQUAL", 2, 1): 3,
                        ("LT", 1, 2): 6, ("SUB", 2, 1): 5})
        self.assertEqual(solve(hits, 224), (0, ()))
        self.assertEqual(solve(hits, 256)[0], 7)
        self.assertEqual(solve(hits, 450)[0], 11)
        self.assertEqual(solve(hits, 465)[0], 13)
        self.assertEqual(solve(hits, 690)[0], 18)

    def test_container_sizes(self):
        # Two longer operations expand a routine past the ULEB boundary.
        # The IF and REPEAT in main also need their body lengths rewritten.
        code = bytes.fromhex("08 60 82 00 01 83 01 20"
                             " 53 11 09 00 50 01 06 84 02 43 85 03 62")
        maps = list(sites([code]))
        larger, = projected([code], maps, encode=wide)
        self.assertEqual(larger, bytes.fromhex("08 8001 b2 04 00 01 b3 05 01 00"
                                               " 53 11 0b 00 50 01 08 b4 06 02 03 b5 07 03 02"))
        new, = projected([code], maps, arithmetic=True)
        self.assertEqual(new, bytes.fromhex("08 60 82 00 01 83 81 00"
                                            " 53 11 09 00 50 01 06 84 02 83 85 83 82"))
        paired, = projected([code], maps, pair=True)
        # ADD r2 r0 r1 and NUMEQUAL r4 r2 r3 have local ranks 1 and
        # 4 * 96 + 2. Both appear before any other range.
        self.assertEqual(paired[2:5], bytes.fromhex("82 00 01"))
        self.assertEqual(paired[-6:-3], bytes.fromhex("84 01 82"))

    def test_physical_sites_and_ordering(self):
        # A fake ADD in CONST, a repeated ADD, SUB, literal and scalar REDUCE.
        code = bytes.fromhex("00 20 03 80 02 01 50 03 03 80 02 01"
                             " 80 02 21 a0 82 08 a0 02 01 80")
        instructions, = sites([code])
        demand, hits = count_sites(instructions)
        self.assertEqual(hits["L1 literal under 32"], 1)
        self.assertEqual(demand, {("ADD", 2, 1): 1, ("SUB", 2, 1): 1})
        self.assertEqual(ordered(code, instructions, False),
                         bytes.fromhex("00 20 03 80 02 01 50 03 03 80 01 02"
                                       " 80 02 21 a0 82 08 a0 01 02 80"))
        with self.assertRaisesRegex(ValueError, "SUCCESS"):
            list(sites([b"\0\xf0"]))
