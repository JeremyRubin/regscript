"""Authenticate real P2MR witness presentations before pooling their compute."""

from dataclasses import replace
from hashlib import sha256
from tempfile import TemporaryDirectory
import unittest

from curves.fixture_signer import bip340
from fips205_spend import make_p2mr_transaction
from fixtures import VECTOR_DIR, load_vector
from inline_repeat import read_compact_size
from p2mr_transport import FOUR_H, FOUR_H_P2, WHOLE_LIMIT, encode_program, parse, relay_programs, wire
from register_deque import batch, call_routine, deque_program
from register_fips205 import emit
from register_stream import witness_stream
from register_validation import RegisterInput, verify_register_transaction
from register_vm import (
    BLOCK_COMPUTE_LIMIT, DEQUE_LEAF_VERSION, Op, PolicyOp,
    policy_arg, policy_const, policy_if, policy_op,
)
from script_vm import ScriptFailure, serialize_witness, witness_size


def spending_input(code, *, index=0, stream=b"", item=None):
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    context = replace(tx.context, input_index=index)
    return RegisterInput(context, (stream, code if item is None else item, tx.control_block))


class TransactionValidationTests(unittest.TestCase):
    def test_success_still_checks_the_entire_stream(self):
        # Main stops at SUCCESS. A match in the unexecuted suffix
        # crosses into page 64 and still needs bytes from page 0.
        code = deque_program([], b"\xf0" + bytes(WHOLE_LIMIT - 1))
        stream = wire.encode_tokens(len(code), [0, 0, 0xf0, 0, (65534, 1), (65533, 1), (3, 131068)])
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)

        def check(tape):
            item = FOUR_H_P2 + len(code).to_bytes(3, "little") + tape + FOUR_H + stream
            entry = RegisterInput(tx.context, (bytes(8192), item, tx.control_block))
            _, (result,) = verify_register_transaction([entry], BLOCK_COMPUTE_LIMIT)
            return result.decoded_positions

        self.assertEqual(check(b"\x01"), 0)
        with self.assertRaisesRegex(ScriptFailure, "overwritten page"):
            check(b"\x00")

    def test_page_lifetime_depends_on_executed_arm(self):
        # This raw program starts with 05. Its 15-byte directory and
        # routine exactly fill pages 0..63. Main first touches page 64.
        routine = policy_const(0, bytes(507)) * 255 + policy_const(0, bytes(492))
        for invoke in (call_routine(0), batch(1, [0], [], [(0, [])])):
            # Even a skipped invocation occupies index 2. Neither the
            # routine body nor a batch record adds an index to main.
            main = (policy_arg(0) + policy_if(0, invoke) + policy_op(PolicyOp.SIGSITE, 0, 0xfe, 1)
                    + emit(Op.VERIFY_EQUAL, 1, 0xff, 4) + (3).to_bytes(4, "big"))
            code = deque_program([(1, 1)] * 5, main, routines=[routine])
            self.assertEqual(code[:1], FOUR_H_P2)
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
            with TemporaryDirectory() as tmp:
                parser = parse.build_parser(tmp)
                item = encode_program(code, parser, plan=plans[0])
                self.assertEqual(item[:1], FOUR_H_P2)
                self.assertEqual(check(skip, item).budget_spent, raw.budget_spent)
                # The same valid 4HALF matches and commitment now need
                # all 64 old pages while page 64 is in a slot.
                with self.assertRaisesRegex(ScriptFailure, "overwritten page"):
                    check(call, item)
                plans = {}
                check(call, code, plans)
                self.assertIsNone(plans[0].encode())
                self.assertEqual(relay_programs((code,), lambda i, x: 9000, lambda xs: xs == (code,),
                                                parser, plans=plans), (code,))

    def test_same_signature_raw_and_four_h(self):
        vector = load_vector("fips205_deque_spend.json")
        code = bytes.fromhex(vector["program_hex"])
        sample = vector["unpadded"]
        stream = witness_stream(bytes.fromhex(vector["public_key_hex"]), bytes.fromhex(sample["signature_hex"]))
        with TemporaryDirectory() as tmp:
            encoded = encode_program(code, parse.build_parser(tmp))
        for item in (code, encoded):
            with self.subTest(item_bytes=len(item)):
                entry = spending_input(code, stream=stream, item=item)
                self.assertEqual(entry.context.digest(code, 0xffffffff).hex(), sample["sighash_hex"])
                cu = 164 + witness_size(entry.witness)
                left, (receipt,) = verify_register_transaction((entry,), cu)
                self.assertEqual((left, receipt.budget_spent, receipt.budget_remaining),
                                 (0, 8731, 4 * cu - 8731))
                with self.assertRaisesRegex(ScriptFailure, "block compute"):
                    verify_register_transaction((entry,), cu - 1)
                changed = bytes([stream[0] ^ 1]) + stream[1:]
                with self.assertRaises(ScriptFailure):
                    verify_register_transaction((replace(entry, witness=(changed, *entry.witness[1:])),), cu)

    def test_funded_finney_four_h_transaction(self):
        raw = (VECTOR_DIR / "finney_4h.tx").read_bytes()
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
        self.assertEqual((item[:1], len(item), witness_size(witness)), (FOUR_H, 2489, 46470))
        code = wire.decode(item[1:])
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION,
                                   sibling_hash=control[1:], output_scriptpubkey=payment)
        self.assertEqual(tx.context.input_scriptpubkey, payment)
        self.assertEqual(tx.serialize(serialize_witness(witness)), raw)

        entry = RegisterInput(tx.context, tuple(witness))
        left, (receipt,) = verify_register_transaction((entry,), 62000)
        self.assertEqual((left, receipt.budget_spent, receipt.budget_remaining), (0, 244706, 3294))
        changed = bytearray(proof)
        changed[95] ^= 1  # Low byte of the signature scalar.
        with self.assertRaisesRegex(ScriptFailure, "register equality failed"):
            verify_register_transaction((replace(entry, witness=(bytes(changed), item, control)),), 62000)

    def test_sibling_pays_and_unused_ticks_stay_in_transaction(self):
        zero = spending_input(deque_program([], b"", contribution=0))
        one = spending_input(deque_program([], b"", contribution=1), index=1)
        with self.assertRaises(ScriptFailure):
            verify_register_transaction((zero,), 1)
        left, receipts = verify_register_transaction((zero, one), 1)
        self.assertEqual((left, [r.budget_remaining for r in receipts]), (0, [3, 2]))
        left, (receipt,) = verify_register_transaction((zero, witness_size(())), 165)
        self.assertEqual((left, receipt.budget_remaining), (0, 659))
        self.assertEqual(verify_register_transaction((1, 71), 10), (10, []))

    def test_signature_commits_to_both_inputs(self):
        secret = (1).to_bytes(32, "big")
        body = (policy_op(PolicyOp.LOADCURVE, 0, 0, 0) + policy_const(0, bip340.pubkey_gen(secret))
                + emit(Op.READ, 1, 64) + emit(Op.SIGHASH, 2, 0)
                + policy_op(PolicyOp.BIP340SCHNORR, 3, 0, 1, 2) + policy_op(PolicyOp.VERIFY, 0, 3))
        first = spending_input(deque_program([], body, contribution=0))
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
        left, (signed, payer) = verify_register_transaction((first, second), 64)
        self.assertEqual((left, payer.budget_remaining), (0, 256 - signed.budget_spent - 1))
        changed = sha256(prevouts[0] + bytes(36)).digest()
        with self.assertRaises(ScriptFailure):
            verify_register_transaction(tuple(replace(e, context=replace(e.context, sha_prevouts=changed))
                                              for e in (first, second)), 64)

    def test_headers_must_authenticate_before_admission(self):
        zero = spending_input(deque_program([], b"", contribution=0))
        one = spending_input(deque_program([], b"", contribution=1), index=1)
        _, code, control = one.witness
        with self.assertRaises(ScriptFailure):
            verify_register_transaction((zero, replace(one, witness=(b"", code, control[:-1]))), 1)
        oversized = spending_input(deque_program([], b"", contribution=BLOCK_COMPUTE_LIMIT))
        with self.assertRaisesRegex(ScriptFailure, "block limit"):
            verify_register_transaction((oversized, one), BLOCK_COMPUTE_LIMIT)
        with self.assertRaisesRegex(ScriptFailure, "different input index"):
            verify_register_transaction((one,), 1)


if __name__ == "__main__":
    unittest.main()
