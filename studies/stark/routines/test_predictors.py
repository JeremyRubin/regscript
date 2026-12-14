import unittest

from .predictors import decode_schedule, encode_schedule, specialize


class PredictorTest(unittest.TestCase):
    def test_split_predictors_across_literals_and_loop(self):
        definitions = [(1, 1, bytes.fromhex("b1 15 00"))]
        prefix = [(2, (b'a',))] * 5
        calls = [(2, (1,)), (2, (4,)), (2, (b'',)), (2, (5,)), (2, (2,))] * 2
        schedule = prefix + calls + [(0, (2,)), (1, (1, 3))] + calls
        program = encode_schedule(definitions, schedule)
        encoded = specialize(program, threshold=2, limit=1)
        actual_defs, actual = decode_schedule(encoded)
        self.assertEqual(actual_defs, definitions * 2)
        expected = [(3 if t == 2 and v in ((4,), (5,)) else t, v) for t, v in schedule]
        self.assertEqual(actual, expected)
        self.assertEqual(specialize(program, limit=0), program)

    def test_definition_limit(self):
        definitions = [(1, 1, bytes.fromhex("b1 15 00"))] * 255
        schedule = [(2, (b'',))] * 6 + [(2, (1,)), (2, (4,))] * 5
        program = encode_schedule(definitions, schedule)
        self.assertEqual(specialize(program, threshold=2), program)
