"""Check the register and stack boundaries of a multi-output field routine."""
from itertools import combinations, count
from random import Random
import unittest

from .outline import Calls, P, PRIME, PRIME_BYTES, emit_region, outline
from .reference import evaluate
from register_policy import word
from stwo import Step, Value, encode_script_num, policy_const


class OutlineTest(unittest.TestCase):
    def test_spilled_products_and_overlapping_returns(self):
        ids = count()
        inputs = [Value(next(ids), "num", P - 1) for _ in range(8)]
        prime = Value(next(ids), "literal", len(PRIME_BYTES), PRIME_BYTES)
        trace = []

        def operation(op, left, right, limit):
            result = Value(next(ids), "num", limit)
            trace.append(Step(op, (left, right), (result,), trace=1))
            return result

        # Delay every sum until all 28 products exist. This forces spills
        # with deep stack depths, followed by returns to registers 8..11.
        lanes = [[] for _ in range(4)]
        pairs = list(combinations(range(8), 2))
        for i, (a, b) in enumerate(pairs):
            prod = operation("mul", inputs[a], inputs[b], (P - 1) ** 2)
            lanes[i % 4].append(operation("mod", prod, prime, P - 1))
        outputs = []
        for lane in lanes:
            acc = prime
            for v in lane:
                acc = operation("add", acc, v, 8 * P)
            bounded = operation("sub", acc, prime, 7 * P)
            outputs.append(operation("mod", bounded, prime, P - 1))

        scheduled, _ = outline(trace, outputs)
        self.assertEqual([s.op for s in scheduled], ["field_routine"])
        reads = [Step("read_num", (), (v,), 4) for v in inputs]
        random = Random(0)
        cases = [[0] * 8, [P - 1] * 8, [0, 1, P - 1, 128] * 2]
        cases += [[random.randrange(P) for _ in inputs] for _ in range(8)]
        for values in cases:
            with self.subTest(values=values):
                builder = Calls()
                builder.call(policy_const(PRIME, word(P, builder.word_order)), (), ())
                emit_region(builder, [*reads, *scheduled], outputs)
                products = [values[a] * values[b] for a, b in pairs]
                checks = []
                for i, v in enumerate(outputs):
                    literal = encode_script_num(sum(products[i::4]) % P)
                    expected = Value(next(ids), "literal", len(literal), literal)
                    checks.append(Step("num_equal", (v, expected), ()))
                builder.steps(checks)
                evaluate(builder.serialize(), b"".join(n.to_bytes(4, "little") for n in values))
