"""Exercise authenticated routine leaves through the ordinary verification entry point."""
import unittest

from fips205_spend import make_p2mr_transaction
from register_vm import ROUTINE_LEAF_VERSION, STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure


def uint(value):
    result = bytearray()
    while value >= 128:
        result.append(128 | (value & 127))
        value >>= 7
    result.append(value)
    return result


def program(definitions, calls):
    return bytes(uint(len(definitions))) + b"".join(
        bytes([arity, returns]) + uint(len(body)) + body
        for arity, returns, body in definitions
    ) + bytes(calls)


def run(code, witness=b"", version=ROUTINE_LEAF_VERSION):
    tx = make_p2mr_transaction(code, leaf_version=version, sibling_hash=None)
    return execute_register(code, [witness], tx.control_block, sighash_context=tx.context)


def repeated(code, count=1):
    return bytes([0x50, count - 1, len(code)]) + code


class RegisterRoutinesTest(unittest.TestCase):
    def test_outer_ordinal_after_inner_repeat(self):
        # Each read must match the innermost ordinal at that point.
        check = bytes.fromhex("00 01 c0 30")
        code = program([(0, 0, repeated(check, 2) + check)], [0, 2, 2])
        run(code, bytes([0, 1, 0, 0, 1, 1]))
        with self.assertRaises(ScriptFailure):
            run(code, bytes([0, 1, 0, 0, 1, 0]))

    def test_composed_repeat_depth_and_structural_scan(self):
        # MOVE r0, 1, inside four loops. The alternate IF arm is skipped
        # by execution but still contributes to the body's maximum depth.
        body = bytes.fromhex("b0 15 11")
        three = repeated(repeated(repeated(body)))
        four = repeated(three)
        run(program([(0, 0, three)], [0, 1, 2]))
        run(program([(0, 0, four)], [2]))
        conditional = bytes([0xb0, 0x14, 0x11, len(body), len(four)]) + body + four
        run(program([(0, 0, conditional)], [2]))
        for invalid in [
            program([(0, 0, conditional)], [0, 1, 2]),
            program([(0, 0, repeated(four))], []),
            program([(0, 0, b"\xf0")], []),
            program([(0, 0, bytes.fromhex("b0 1b ff"))], []),
            bytes.fromhex("81 00 00 00 03 b0 15 11"),
        ]:
            with self.subTest(invalid=invalid.hex()), self.assertRaises(ScriptFailure):
                run(invalid)

    def test_scoped_results_and_shared_stack(self):
        # The prefix returns A and B, then every iteration copies its
        # selected prefix value and a later call reads that new result.
        identity = bytes.fromhex("b1 15 00")
        compare = bytes.fromhex("01 01 c0 01")
        push = bytes.fromhex("bf 15 00")
        pop = bytes.fromhex("b0 18 10")
        code = program([(1, 1, identity), (1, 0, compare), (1, 0, push), (0, 1, pop)],
                       [4, 0, 1, 65, 5, 2, 0, 1, 66, 0, 2, 1, 2, 1, 3, 3])
        run(code, b"AB")
        with self.assertRaises(ScriptFailure):
            run(code, b"BA")
        for invalid in ([4, 0, 1, 65], [3, 3], [0, 2, 1, 1, 0]):
            with self.subTest(invalid=invalid), self.assertRaises(ScriptFailure):
                run(program([(1, 1, identity), (1, 0, compare), (1, 0, push)], invalid))

    def test_multi_result_cells(self):
        # Five external register reads total 1,275 bytes. Each copy to
        # the result tape ends the lifetime of its borrowed fetch buffer.
        values = [bytes([i]) * 255 for i in range(5)]
        read = b"".join(bytes([i, 255]) for i in range(5))
        verify = b"".join(bytes([0xc0 + i, 255, len(v)]) + v for i, v in enumerate(values))
        code = program([(0, 5, read), (5, 0, verify)], [2, 3, 11, 9, 7, 5, 3])
        run(code, b"".join(values))

    def test_sighash_binds_entire_routine_program(self):
        # The body hashes this input then compares it to a witness digest.
        code = program([(0, 0, bytes.fromhex("d0 00 01 20 c0 01"))], [2])
        tx = make_p2mr_transaction(code, leaf_version=ROUTINE_LEAF_VERSION, sibling_hash=None)
        digest = tx.context.digest(code, 0xffffffff, 0)
        run(code, digest)
        ordinary = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=None)
        with self.assertRaises(ScriptFailure):
            execute_register(code, [digest], ordinary.control_block, sighash_context=tx.context)
        with self.assertRaises(ScriptFailure):
            execute_register(code + b"\x02", [digest], tx.control_block, sighash_context=tx.context)
