"""Script-level checks of the compact verifier's three proposed operations."""

from hashlib import sha256
import unittest

from script_vm import ScriptFailure, encode_script, execute


def run(ops, stack, *, annex=b""):
    script = encode_script(ops)
    return execute(script, stack, witness_items=[*stack, script, b"\xc3", annex],
                   require_cleanstack=False)


class IndexedScriptTests(unittest.TestCase):
    def test_bitslice_right_alignment_and_bounds(self):
        self.assertEqual(run([4, 9, 4, "BITSLICE"], [bytes.fromhex("fabc")]).stack,
                         (bytes.fromhex("00000157"),))
        self.assertEqual(run([16, 0, 2, "BITSLICE"], [b"ab"]).stack, (bytes(2),))
        for offset, width, size in ((1, 16, 2), (0, 9, 1), (-1, 0, 1)):
            with self.assertRaises(ScriptFailure):
                run([offset, width, size, "BITSLICE"], [b"ab"])

    def test_chain_lanes_start_and_stop_independently(self):
        stack = [b"a", b"b", b"", b"\x02", b"p"]
        result = run([2, 2, 1, 1, 1, "SHA256V_CHAINS"], stack)
        a = sha256(b"p\x00\x00a").digest()[:1]
        a = sha256(b"p\x00\x01" + a).digest()[:1]
        self.assertEqual(result.stack, (a, b"b"))
        self.assertEqual(result.hash_calls, 2)
        with self.assertRaises(ScriptFailure):
            run([2, 2, 1, 1, 1, "SHA256V_CHAINS"], [b"a", b"bb", *stack[2:]])
        with self.assertRaisesRegex(ScriptFailure, "budget exhausted"):
            run([1, 256, 1, 1, 0, "SHA256V_CHAINS"], [b"a", b""])

    def test_scalar_chain_uses_only_the_supplied_counter(self):
        state = b"v"
        stack = [state, b"\x02", b"one", b"prefix"]
        result = run([4, 1, 1, 2, "SHA256V_CHAIN"], stack)
        expected = sha256(b"oneprefix\x02" + state).digest()[:1]
        expected = sha256(b"oneprefix\x03" + expected).digest()[:1]
        self.assertEqual(result.stack, (expected,))
        self.assertEqual(run([2, 1, 1, 2, "SHA256V_CHAIN"], stack).stack, (state,))
        with self.assertRaises(ScriptFailure):
            run([257, 1, 1, 2, "SHA256V_CHAIN"], stack)

    def test_path_uses_absolute_index_and_exact_sibling_order(self):
        def h(height, index, children):
            return sha256(b"prefix" + bytes((height, index)) + children).digest()[:1]
        leaf = h(0, 5, b"s")
        parent = h(1, 2, b"a" + leaf)
        root = h(2, 1, parent + b"b")
        result = run([5, 2, 1, 1, 1, 1, "SHA256V_PATH"],
                     [b"b", b"a", b"s", b"prefix"])
        self.assertEqual(result.stack, (root,))
        self.assertEqual(result.hash_calls, 3)
        with self.assertRaises(ScriptFailure):
            run([256, 0, 1, 1, 0, 0, "SHA256V_PATH"], [b"s"])
