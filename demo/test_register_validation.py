"""Authenticate real P2MR witness presentations before admitting each input."""

from dataclasses import replace
from hashlib import sha256
import unittest

from curves.fixture_signer import bip340
from fips205_spend import make_p2mr_transaction
from fixtures import VECTOR_DIR, load_vector
from inline_repeat import read_compact_size
from p2mr_transport import WHOLE_LIMIT, ZSTD, decode_program, encode_program, relay_programs
from register_deque import Routine, batch, call_routine, deque_program
from register_encoding import branch, constant, load_builtin_curve, verify
from register_fips205 import emit
from register_validation import RegisterInput, verify_register_transaction
from register_vm import (
    BLOCK_COMPUTE_LIMIT, DEQUE_LEAF_VERSION, Op, PolicyOp,
    policy_arg, policy_op,
)
from script_vm import ScriptFailure, serialize_witness, witness_size


def spending_input(code, *, index=0, stream=b"", item=None):
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    context = replace(tx.context, input_index=index)
    return RegisterInput(context, (stream, code if item is None else item, tx.control_block))


class TransactionValidationTests(unittest.TestCase):
    def test_success_still_checks_the_entire_stream(self):
        # Main stops at SUCCESS. A match in the unexecuted suffix
        # reads page 63 while decoding page 64.
        code = deque_program([], b"\xf0" + b"AB" * 65540)
        item = encode_program(code)
        entry = spending_input(code, stream=bytes(8192), item=item)
        _, (receipt,) = verify_register_transaction([entry], BLOCK_COMPUTE_LIMIT)
        self.assertEqual(receipt.decoded_positions, 0)
        stale = item[:6] + b"\x3f" + item[7:]
        with self.assertRaisesRegex(ScriptFailure, "invalid compact Zstd stream"):
            verify_register_transaction([spending_input(code, stream=bytes(8192), item=stale)],
                                        BLOCK_COMPUTE_LIMIT)

    def test_raw_directory_shares_zstd_prefix(self):
        code = deque_program([(1, 1)] * 4, constant(0, b"x"))
        self.assertEqual(code[:1], ZSTD)
        _, (receipt,) = verify_register_transaction([spending_input(code)], BLOCK_COMPUTE_LIMIT)
        self.assertEqual(receipt.decoded_positions, 1)

    def test_page_lifetime_depends_on_executed_arm(self):
        # The 12-byte directory and
        # routine exactly fill pages 0..63. Main first touches page 64.
        routine = constant(0, bytes(508)) * 255 + constant(0, bytes(496))
        for invoke in (call_routine(0), batch([(0, [])]), call_routine(0, restore=True)):
            main = policy_arg(0) + policy_op(PolicyOp.SIZE, 1, 0) + branch(1, invoke) + emit(Op.SIGHASH, 1, 0x40)
            code = deque_program([(1, 1)] * 4, main, routines=[Routine(routine)])
            self.assertEqual(len(code), WHOLE_LIMIT + len(main))
            annex = b"\x50" + bytes(8192)
            tx = make_p2mr_transaction(code, annex, leaf_version=DEQUE_LEAF_VERSION)

            def check(stream, item, plans=None):
                entry = RegisterInput(tx.context, (stream, item, tx.control_block, annex))
                _, (receipt,) = verify_register_transaction([entry], BLOCK_COMPUTE_LIMIT, plans=plans)
                return receipt

            skip, call = b"\x00", b"\x01\x01"
            plans = {}
            raw = check(skip, code, plans)
            item = encode_program(code, plan=plans[0])
            self.assertEqual(item[:1], ZSTD)
            self.assertEqual(check(skip, item).budget_spent, raw.budget_spent)
            # The same valid Zstd matches and commitment now need
            # all 64 old pages while page 64 is in a slot.
            with self.assertRaisesRegex(ScriptFailure, "overwritten page"):
                check(call, item)
            plans = {}
            check(call, code, plans)
            self.assertIsNone(plans[0].encode())
            self.assertEqual(relay_programs(((DEQUE_LEAF_VERSION, code),),
                                            lambda i, x: 9000, lambda xs: xs == (code,),
                                            plans=plans), (code,))

    def test_same_signature_raw_and_zstd(self):
        for profile, ticks in (("wct", 2958), ("wct-radix64", 2092), ("wct5", 2602),
                               ("wct-fast", 2852), ("wct-cold", 4381)):
            vector = load_vector(f"deque/{profile}.json")
            code = bytes.fromhex(vector["program"])
            stream = bytes.fromhex(vector["stream"])
            tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION,
                                       sibling_hash=bytes.fromhex(vector["sibling"]), output_scriptpubkey=None)
            for item in (code, encode_program(code)):
                with self.subTest(profile=profile, item_bytes=len(item)):
                    entry = RegisterInput(tx.context, (stream, item, tx.control_block))
                    cu = 164 + witness_size(entry.witness)
                    left, (receipt,) = verify_register_transaction((entry,), cu)
                    self.assertEqual((left, receipt.budget_spent, receipt.budget_remaining),
                                     (0, ticks, 4 * cu - ticks))
                    with self.assertRaisesRegex(ScriptFailure, "block weight"):
                        verify_register_transaction((entry,), cu - 1)
                    changed = bytes([stream[0] ^ 1]) + stream[1:]
                    with self.assertRaises(ScriptFailure):
                        verify_register_transaction((replace(entry, witness=(changed, *entry.witness[1:])),), cu)

    def test_funded_finney_zstd_transaction(self):
        raw = (VECTOR_DIR / "finney_zstd.tx").read_bytes()
        # The fixture spends one native input (empty scriptSig) back to its P2MR key.
        input_bytes = 36 + 1 + 4
        output_script_length = 6 + 1 + input_bytes + 1 + 8
        size, pos = read_compact_size(raw, output_script_length, len(raw))
        payment = raw[pos:pos + size]
        count, pos = read_compact_size(raw, pos + size, len(raw))
        self.assertEqual(count, 3)
        witness = []
        for _ in range(count):
            size, pos = read_compact_size(raw, pos, len(raw))
            witness.append(raw[pos:pos + size])
            pos += size
        proof, item, control = witness
        self.assertEqual((item[:1], len(item), witness_size(witness)), (ZSTD, 2352, 46333))
        code = decode_program(item, witness_size(witness))
        self.assertEqual(encode_program(code), item)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION,
                                   sibling_hash=control[1:], output_scriptpubkey=payment)
        self.assertEqual(tx.context.input_scriptpubkey, payment)
        self.assertEqual(tx.serialize(serialize_witness(witness)), raw)

        entry = RegisterInput(tx.context, tuple(witness))
        left, (receipt,) = verify_register_transaction((entry,), 62000)
        self.assertEqual((left, receipt.budget_spent, receipt.budget_remaining), (0, 167409, 80591))
        self.assertEqual((receipt.decoded_positions, receipt.hash_calls), (82527, 827))
        changed = bytearray(proof)
        changed[95] ^= 1  # Low byte of the signature scalar.
        with self.assertRaisesRegex(ScriptFailure, "register equality failed"):
            verify_register_transaction((replace(entry, witness=(bytes(changed), item, control)),), 62000)

    def test_no_borrowing_from_any_sibling(self):
        zero = spending_input(deque_program([], b"", contribution=0))
        one = spending_input(deque_program([], b"", contribution=1), index=1)
        for siblings in ((), (one,), (witness_size(()),), (1_000_000,)):
            with self.assertRaisesRegex(ScriptFailure, "work budget"):
                verify_register_transaction((zero, *siblings), BLOCK_COMPUTE_LIMIT)
        self.assertEqual(verify_register_transaction((1, 71), 10), (10, []))

    def test_charge_the_greater_of_weight_and_allowance_per_input(self):
        small = spending_input(deque_program([], b"", contribution=1))
        large = spending_input(deque_program([], b"", contribution=1000), index=2)
        weight = 164 + witness_size(small.witness) + 1000
        for other in (1, 20_000):
            left, receipts = verify_register_transaction((small, other, large), weight)
            self.assertEqual((left, [r.budget_remaining for r in receipts]), (0, [3, 3999]))
            with self.assertRaisesRegex(ScriptFailure, "block weight"):
                verify_register_transaction((small, other, large), weight - 1)

    def test_signature_commits_to_both_inputs(self):
        secret = (1).to_bytes(32, "big")
        body = (load_builtin_curve(0) + constant(0, bip340.pubkey_gen(secret))
                + emit(Op.READ, 1, 64) + emit(Op.SIGHASH, 2, 0)
                + policy_op(PolicyOp.BIP340SCHNORR, 3, 0, 1, 2) + verify(3))
        first = spending_input(deque_program([], body, contribution=64))
        second = spending_input(deque_program([], b"", contribution=64), index=1)
        contexts = [first.context, second.context]
        prevouts = [c.input_outpoint[:32] + i.to_bytes(4, "little") for i, c in enumerate(contexts)]
        shared = dict(sha_prevouts=sha256(b"".join(prevouts)).digest(),
                      sha_amounts=sha256(b"".join(c.input_amount.to_bytes(8, "little") for c in contexts)).digest(),
                      sha_sequences=sha256(b"".join(c.input_sequence for c in contexts)).digest(),
                      sha_scriptpubkeys=sha256(b"".join(b"\x22" + c.input_scriptpubkey for c in contexts)).digest())
        first = replace(first, context=replace(first.context, input_outpoint=prevouts[0], **shared))
        second = replace(second, context=replace(second.context, input_outpoint=prevouts[1],
                                                sha_single_output=None, **shared))
        digest = first.context.digest(first.witness[1], 0xffffffff)
        signature = bip340.schnorr_sign(digest, secret, bytes(32))
        first = replace(first, witness=(signature, *first.witness[1:]))
        weight = sum(164 + witness_size(e.witness) for e in (first, second))
        left, (signed, other) = verify_register_transaction((first, second), weight)
        self.assertEqual((left, signed.budget_remaining, other.budget_remaining),
                         (0, 256 - signed.budget_spent, 255))
        changed = sha256(prevouts[0] + bytes(36)).digest()
        with self.assertRaises(ScriptFailure):
            verify_register_transaction(tuple(replace(e, context=replace(e.context, sha_prevouts=changed))
                                              for e in (first, second)), weight)

    def test_headers_must_authenticate_before_admission(self):
        zero = spending_input(deque_program([], b"", contribution=0))
        one = spending_input(deque_program([], b"", contribution=1), index=1)
        _, code, control = one.witness
        with self.assertRaises(ScriptFailure):
            verify_register_transaction((zero, replace(one, witness=(b"", code, control[:-1]))), BLOCK_COMPUTE_LIMIT)
        oversized = spending_input(deque_program([], b"", contribution=BLOCK_COMPUTE_LIMIT))
        with self.assertRaisesRegex(ScriptFailure, "block weight"):
            verify_register_transaction((oversized, one), BLOCK_COMPUTE_LIMIT)
        with self.assertRaisesRegex(ScriptFailure, "different input index"):
            verify_register_transaction((one,), 1)


if __name__ == "__main__":
    unittest.main()
