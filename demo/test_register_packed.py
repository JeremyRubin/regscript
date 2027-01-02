"""Conformance checks for the current RegScript BIP byte layouts."""

from pathlib import Path
import re
import unittest

from register_deque import Routine, batch, deque_program
from register_vm import scan_program
from script_vm import ScriptFailure


def examples():
    text = (Path(__file__).resolve().parents[1] / "register-script.md").read_text()
    current = text.split("### Scan vectors for the revised encoding", 1)[1]
    current = current.split("### Reference interpreter", 1)[0]
    for index, section in enumerate(current.split("### ")):
        for raw, result in re.findall(r"^\| `([0-9a-f ]+)` \| (.*?) \|$", section, re.M):
            code = bytes.fromhex(raw)
            yield code if index else bytes(1) + code, result


class PackedScanTests(unittest.TestCase):
    def test_bip_examples(self):
        rows = list(examples())
        self.assertEqual(len(rows), 126)
        for code, result in rows:
            with self.subTest(program=code.hex()):
                if result.startswith(("Reject", "Fail during the scan", "Fail at")):
                    with self.assertRaises(ScriptFailure):
                        scan_program(code)
                else:
                    _, _, marker = scan_program(code)
                    self.assertEqual(marker, result.startswith(("Succeed at", "Succeed. The false arm")))

    def test_published_secp256k1_program(self):
        from curves.run import deque_spend, inputs

        draft = (Path(__file__).resolve().parents[1] / "register-script.md").read_text()
        table = draft.split("| Program bytes (hex) | Assembly or directory field |", 1)[1].split("\n\n", 1)[0]
        fields = re.findall(r"^\| `([^`]+)` \|", table, re.M)
        profile = "named-secp256k1"
        _, key, _, _, _ = inputs(profile, packed=True)
        program = bytes.fromhex(" ".join(fields).replace("<32-byte key>", key.hex()))
        self.assertFalse(scan_program(program)[2])
        self.assertEqual(program, deque_spend(profile)[0])

    def test_unassigned_control_headers(self):
        for header in (0x5a, 0x5b):
            code = bytes([0, header])
            self.assertTrue(scan_program(code)[2])
            self.assertEqual(run_packed(code + b"\x52", b"unread").dispatched, 0)

    def test_unary_headers(self):
        for tag in range(256):
            with self.subTest(tag=tag):
                code = bytes([0, 0xd0, tag])
                if tag in range(0x46, 0x4d) or tag in range(0x5f, 0x100, 16):
                    with self.assertRaises(ScriptFailure):
                        scan_program(code)
                    code += b"\x10"
                self.assertEqual(scan_program(code)[2], tag in (0x37, 0x3f, 0x4f))

    def test_every_secondary_header(self):
        reserved = {*range(2, 12), *range(13, 22), *range(24, 36), *range(0x25, 0x2a), *range(0x2c, 0x32), *range(0x33, 64),
                    *range(167, 176), *range(192, 256)}
        self.assertEqual(len(reserved), 128)
        for op in range(256):
            with self.subTest(op=op):
                code = bytes([0, 0xb0, op])
                if op in reserved:
                    self.assertTrue(scan_program(code)[2])
                elif op in (1, 42, 43) or 0x50 <= op <= 0x9f:
                    self.assertFalse(scan_program(code)[2])
                else:
                    with self.assertRaises(ScriptFailure):
                        scan_program(code)

    def test_batch_high_ids(self):
        main = batch([(254, [])])
        code = deque_program([], main, routines=[Routine(b"\x52\x11")] + [Routine(b"")] * 254)
        self.assertFalse(scan_program(code)[2])
        with self.assertRaises(ScriptFailure):
            scan_program(code[:-1])

    def test_depth_and_alias(self):
        body = b"\x52\x11"
        for _ in range(32):
            body = bytes([0x53, 0x11, len(body), 0]) + body
        _, routines, marker = scan_program(deque_program([], b"", routines=[Routine(body), Routine(b"")]))
        self.assertFalse(marker)
        self.assertEqual([r.if_depth for r in routines], [32, 32])
        with self.assertRaises(ScriptFailure):
            scan_program(deque_program([], bytes([0x53, 0x11, len(body), 0]) + body))


def run_packed(code, payload=b"", budget=680):
    from fips205_spend import make_p2mr_transaction
    from register_auth import TxInput
    from register_vm import DEQUE_LEAF_VERSION, PackedMachine

    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    leaf = tx.context.authenticate_leaf(code, tx.control_block)
    vm = PackedMachine([payload], tx.context, leaf, None, budget, research=False)
    inputs = (TxInput.selected(tx.context, leaf, tx.control_block),)
    vm.execute(code, tx_inputs=inputs)
    return vm


class PackedExecutionTests(unittest.TestCase):
    def test_examples(self):
        for code, result in examples():
            with self.subTest(program=code.hex()):
                budget = 4096 if code.startswith(bytes.fromhex("80 80 08")) else 680
                if result.startswith(("Fail", "Reject")):
                    with self.assertRaises(ScriptFailure):
                        run_packed(code, budget=budget)
                else:
                    vm = run_packed(code, budget=budget)
                    if result.startswith("Succeed at") or "false arm contains" in result:
                        self.assertEqual(vm.dispatched, 0)

    def test_program_size_transition(self):
        from inline_repeat import compact_size
        for n in range(240, 245):
            code = bytes.fromhex("08 30 d0 ef 0f 22") + bytes([n]) + bytes(n) + bytes.fromhex("5c 00 d1 b0")
            self.assertEqual(run_packed(code).registers[1], compact_size(n + 11))

    def test_wide_program_slice(self):
        body = bytes(range(256)) * 2 + bytes(8)
        code = bytes.fromhex("00 20 fd 08 02") + body + bytes.fromhex("50 01 06 b1 17 00 00 15 04")
        self.assertEqual(run_packed(code).registers[1], body[260:])

    def test_reduction_limits(self):
        for mode, maximum in enumerate((132600, 520, 33813000, 255, 33813000, 4160)):
            data = bytes([255 if mode == 4 else 0]) * 520
            code = bytes.fromhex("00 20 fd 08 02") + data + bytes([0xa1, 0, 255, 8 * mode + 3])
            self.assertEqual(run_packed(code).registers[1], maximum.to_bytes(4, "little"))

    def test_inline_price(self):
        code = bytes.fromhex("00 2f 01 11 a0 40 40 00")
        self.assertEqual(run_packed(code, budget=4).budget, 0)
        with self.assertRaises(ScriptFailure):
            run_packed(code, budget=3)


class PackedEncodingTests(unittest.TestCase):
    def test_execution_only_rejections(self):
        from register_encoding import branch
        # Skipping a nonminimal or invalid operand still has to locate the next instruction.
        for raw in (
            "d0 04", "d0 0c", "d0 1f", "d0 2f", "d0 5f 0e", "d0 ff 00",
            "54 ff 12", "54 f0 f2", "54 f0 1f", "bf 24 00 01 02",
            "30 0f f0", "30 4f 01", "30 7f 09", "30 30 00 01", "30 40 00 30",
            "90 00 00 00", "a0 00 1f 07", "70 80 f0 00 00", "70 00 01 00 00 ff",
            "e0 f0 10 00 00 00", "e0 00 10 00 00 00", "e0 ff 10 00 00 00",
        ):
            with self.subTest(raw=raw):
                body = bytes.fromhex(raw)
                skipped = bytes(1) + branch(0x10, body) + b"\x52\x11"
                self.assertEqual(run_packed(skipped).dispatched, 2)
                with self.assertRaises(ScriptFailure):
                    run_packed(bytes(1) + body)

    def test_chain_count_boundary(self):
        from register_encoding import CHAIN_WITNESS, chain, constant
        for count in (0, 6, 7, 62):
            for state in (14, CHAIN_WITNESS):
                code = chain(1, state, 0x10, 0, 0, *([0x11] * count))
                self.assertEqual(len(code), (5 if count <= 6 else 6) + count)
                payload = b"X" if state == CHAIN_WITNESS else b""
                vm = run_packed(bytes(1) + constant(14, b"X") + code, payload)
                self.assertEqual(vm.registers[1], b"X")

    def test_join_bit_widths(self):
        from register_encoding import join_bits
        for width in range(1, 9):
            body = join_bits(0, 0x11, 0x12, 3, width)
            self.assertEqual(len(body), 4)
            self.assertEqual(run_packed(bytes(1) + body).registers[0], (10).to_bytes(width, "big"))

    def test_constants_and_equality(self):
        from register_encoding import constant, verify_equal, zeros
        for size in (0, 1, 126, 127, 252, 253, 255):
            value = bytes([0xf0]) * size
            run_packed(bytes(1) + constant(1, value) + verify_equal(1, value))
        for size in (0, 1, *range(2, 9), 12, 16, 24, 32, 48, 64, 128, 256):
            run_packed(bytes(1) + constant(1, bytes(size)) + verify_equal(1, zeros(size)))

    def test_hash_counts(self):
        from hashlib import sha256
        from register_encoding import hash_segments
        for count in (0, 1, 7, 8, 64):
            code = bytes(1) + hash_segments(0, 23, *([0x11] * count))
            self.assertEqual(run_packed(code).registers[0], sha256(bytes([1]) * count).digest()[:23])

    def test_slices(self):
        from register_encoding import program_slice, slice_value
        self.assertEqual(program_slice(0, 0, 5), bytes.fromhex("30 8f 00 05"))
        self.assertEqual(program_slice(0, 256, 520), bytes.fromhex("b0 16 00 04 02 08"))
        for width, expected in ((1, 4), (2, 4), (3, 6), (4, 4), (8, 4), (9, 6)):
            body = slice_value(1, 0, 0, 0, width)
            self.assertEqual(len(body), expected)
            self.assertEqual(run_packed(bytes(1) + body).registers[1], bytes(width))

    def test_short_slice_boundaries(self):
        from register_encoding import constant, slice_value
        source = bytes([0xff]) * 64
        load = bytes(1) + constant(14, source)
        for start, length, size in ((63, 1, 3), (64, 1, 4), (0, 56, 3), (0, 57, 4)):
            code = slice_value(0, 14, start, length, 8)
            self.assertEqual(len(code), size)
            self.assertEqual(run_packed(load + code).registers[0], ((1 << length) - 1).to_bytes(8, "big"))
        for byte_units in (False, True):
            for length in (1, 48, 49):
                code = slice_value(0, 14, 0, length, indexed=True, byte_units=byte_units)
                self.assertEqual(len(code), 3 if length <= 48 else 4)
                vm = run_packed(load + bytes([0x50, 0, len(code)]) + code)
                bits = length * (8 if byte_units else 1)
                self.assertEqual(int.from_bytes(vm.registers[0], "big"), (1 << bits) - 1)

    def test_digits_and_reduction(self):
        from register_encoding import Reduction, digits, reduce_bytes
        body = digits(12, 13, 0, 4, 32) + reduce_bytes(Reduction.L1, 0, 12, 15, 2, broadcast=True)
        self.assertEqual(body, bytes.fromhex("9c 7c fb a0 8c 79"))
        self.assertEqual(run_packed(bytes.fromhex("00 0d 10") + body, bytes(16)).registers[0], b"\xe0\x01")


class PackedReceiptTests(unittest.TestCase):
    """Use the public entry point so native conformance also checks the receipt."""

    @staticmethod
    def spend(code, ticks=None):
        from fips205_spend import make_p2mr_transaction
        from register_vm import DEQUE_LEAF_VERSION, execute_register

        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        return execute_register(code, [b""], tx.control_block, sighash_context=tx.context,
                                compute_ticks=ticks)

    def test_entry_and_directory_charged_before_body_scan(self):
        # One tick each for entry, the region and the malformed routine.
        code = deque_program([(1, 1)], b"", routines=[Routine(b"\xb0")])
        with self.assertRaisesRegex(ScriptFailure, "work budget exhausted"):
            self.spend(code, 2)
        with self.assertRaisesRegex(ScriptFailure, "missing operand"):
            self.spend(code, 3)

    def test_oversized_literals_in_skipped_code(self):
        from register_encoding import branch

        # CONST uses CompactSize. A literal CALL argument uses ULEB128.
        payload = bytes(521)
        const = bytes.fromhex("20 fd 09 02") + payload
        call = bytes.fromhex("5c 00 00 89 04") + payload
        self.assertEqual(self.spend(deque_program([], branch(0x10, const))).decoded_positions, 1)
        with self.assertRaisesRegex(ScriptFailure, "oversized register constant"):
            self.spend(deque_program([], branch(0x11, const)))
        skipped = deque_program([], branch(0x10, call), routines=[Routine(b"\x52\x11", 1)])
        with self.assertRaisesRegex(ScriptFailure, "oversize call literal"):
            self.spend(skipped)

    def test_specstr_table(self):
        from hashlib import sha256
        from register_encoding import verify_equal

        text = (Path(__file__).resolve().parents[1] / "register-script.md").read_text()
        rows = re.findall(r"^\| (\d+) \| `([\w/]+)` \| `([0-9a-f]{64})` \|$", text, re.M)
        names = ["TapLeaf", "TapBranch", "TapSighash", "TapTweak", "BIP0340/challenge",
                 "RegisterScript/BIP340SCHNORR/expand", "SLH128sPurePrefix"]
        self.assertEqual([(int(i), name) for i, name, _ in rows], list(enumerate(names)))
        for index, name, value in rows:
            with self.subTest(name=name):
                expected = (b"\x00\x1eBitcoin/P2MR/SLH-DSA-SHA2-128s" if name == "SLH128sPurePrefix"
                            else sha256(name.encode("ascii")).digest())
                self.assertEqual(expected.hex(), value)
                load = bytes([0, 0xdb, 0x30 + int(index)])
                code = load + verify_equal(11, expected)
                # Decode the leaf, dispatch twice and copy and compare 32 bytes.
                ticks = (len(code) + 7) // 8 + 2 + 4 + 4
                receipt = self.spend(code, ticks)
                self.assertEqual((receipt.budget_remaining, receipt.decoded_positions,
                                  receipt.hash_calls, receipt.hash_compression_blocks), (0, 2, 0, 0))
                with self.assertRaises(ScriptFailure):
                    self.spend(code, ticks - 1)
                with self.assertRaises(ScriptFailure):
                    self.spend(load + verify_equal(11, expected[::-1]))

    def test_specstr_markers(self):
        # Unknown tags and the retired CONST escape bypass even a failing VERIFY.
        for field in ("d0 37", "d0 3f", "20 ff", "20 ff fd"):
            with self.subTest(field=field):
                self.assertEqual(self.spend(bytes.fromhex("00 52 10 " + field)).decoded_positions, 0)
        # A marker in an uncalled routine stops scanning before malformed main.
        code = deque_program([], b"\x20", routines=[Routine(bytes.fromhex("d0 37"))])
        self.assertEqual(self.spend(code).decoded_positions, 0)

    def test_program_in_routine(self):
        from register_encoding import program_slice, verify_equal

        # The routine reads the directory and its own first opcode.
        routine = program_slice(2, 0, 3)
        code = deque_program([], bytes.fromhex("5c 00") + verify_equal(2, bytes.fromhex("08 40 32")),
                             routines=[Routine(routine)])
        self.assertEqual(self.spend(code).decoded_positions, 3)
        with self.assertRaises(ScriptFailure):
            self.spend(deque_program([], bytes.fromhex("5c 00"), routines=[Routine(program_slice(2, 0, 9))]))

    def test_long_program_reads(self):
        from register_encoding import constant, program_slice, verify_equal

        data = bytes(range(256)) * 2 + bytes(8)
        load = bytes(1) + constant(0, data)
        self.assertEqual(self.spend(load + program_slice(1, 5, 520) + verify_equal(1, 0)).decoded_positions, 3)
        # The second iteration reads bytes 265 through 524 of the leaf.
        body = program_slice(1, 5, 260, indexed=True)
        repeat = bytes([0x50, 1, len(body)]) + body
        code = load + repeat + constant(2, data[260:]) + verify_equal(1, 2)
        self.assertEqual(self.spend(code).decoded_positions, 6)
        with self.assertRaises(ScriptFailure):
            self.spend(load + program_slice(1, 12, 520))

    def test_muladd_write_order(self):
        from register_encoding import constant, verify_equal

        maximum = (1 << 64) - 1
        load = b"\x00" + constant(0, maximum.to_bytes(8, "little"))
        for high, c, d, addends in ((1, 0, 0, 2 * maximum), (1, 0x11, 0x12, 3), (0, 0x11, 0x12, 3)):
            with self.subTest(high=high, c=c, d=d):
                total = maximum ** 2 + addends
                upper, lower = divmod(total, 1 << 64)
                code = load + bytes([0xb0, 12, high, 0, 0, c, d])
                code += verify_equal(0, lower.to_bytes(8, "little"))
                if high:
                    code += verify_equal(1, upper.to_bytes(8, "little"))
                self.assertEqual(self.spend(code).decoded_positions, 3 + bool(high))
        with self.assertRaises(ScriptFailure):
            self.spend(load + bytes.fromhex("b0 0c 10 00 00 00 00"))


class PackedSpendTests(unittest.TestCase):
    def test_slh_spend(self):
        from fips205_adapter import generate_keypair, has_slh_dsa, sign, verify
        from fips205_spend import make_p2mr_transaction
        from register_fips205 import declared_verifier, deque_verifier
        from register_stream import FIPS_MAX_WORK
        from register_vm import DEQUE_LEAF_VERSION, PackedMachine, register_work_budget
        from script_vm import witness_size

        if not has_slh_dsa():
            self.skipTest("OpenSSL SLH-DSA-SHA2-128s required")
        private, public = generate_keypair()
        for opening in ("default", "embedded", "reconstructed"):
            with self.subTest(opening=opening):
                code = deque_verifier(public) if opening == "default" else declared_verifier(public, opening=opening)
                tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
                message = tx.context.digest(code, 0xffffffff)
                signature = sign(private, message)
                self.assertTrue(verify(public, message, signature))
                size = witness_size((signature, code, tx.control_block))
                if opening == "default":
                    self.assertEqual((len(code), size), (157, 8020))
                leaf = tx.context.authenticate_leaf(code, tx.control_block)
                budget = register_work_budget(size)
                vm = PackedMachine([signature], tx.context, leaf, None, budget, research=False)
                vm.execute(code)
                if opening == "default":
                    self.assertLessEqual(budget - vm.budget, FIPS_MAX_WORK)
                    other = sign(private, message, context=b"bitcoin-tx")
                    self.assertTrue(verify(public, message, other, context=b"bitcoin-tx"))
                    with self.assertRaisesRegex(ScriptFailure, "equality"):
                        PackedMachine([other], tx.context, leaf, None, budget, research=False).execute(code)
                altered = signature[:-1] + bytes([signature[-1] ^ 1])
                with self.assertRaisesRegex(ScriptFailure, "equality"):
                    PackedMachine([altered], tx.context, leaf, None, budget, research=False).execute(code)
