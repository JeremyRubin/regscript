"""Signed spends combining PQ and ordinary spending conditions in one register program."""

from dataclasses import replace
from hashlib import new as new_hash, sha256
import unittest

import compact_wots as wots
from compare_fips205 import funding_annex
from curves.curve_registry import SECP256K1
from curves.fixture_signer import bip340
import fips205_adapter
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from register_fips205 import LITERAL, byte, emit, stack_program, static_repeat, zeros
from register_policy import TimelockMode
from register_stream import FIPS_MAX_WORK, witness_stream as fips_stream
from register_vm import (
    register_witness_for_work, Op, PolicyOp, STACK_DEST, STACK_LEAF_VERSION, execute_register,
    policy_arg, policy_const, policy_if, policy_op, timelock,
)
from script_vm import ScriptFailure, encode_script_num, witness_size
from witness_stream import pack_stream


LOAD_SECP256K1 = policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1)


def argument(value):
    return compact_size(len(value)) + value


def signing_context(code, annex, lock_time):
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
    return replace(tx.context, lock_time=lock_time), tx.control_block


def threshold_2_of_3(public_keys):
    signature, key, valid, total, digest, omitted = range(6)
    check_supplied = b"".join((
        policy_op(PolicyOp.BIP340SCHNORR, valid, key, signature, digest),
        policy_op(PolicyOp.VERIFY, 0, valid),
        policy_op(PolicyOp.ADD, total, total, byte(1)),
    ))
    return b"".join((
        LOAD_SECP256K1,
        emit(Op.SIGHASH, digest, 0),
        policy_op(PolicyOp.MOVE, total, zeros(8)),
        *(policy_const(STACK_DEST, public) for public in reversed(public_keys)),
        static_repeat(3,
            policy_op(PolicyOp.TAKE, key, byte(0)),
            policy_arg(signature),
            policy_op(PolicyOp.EQUAL, omitted, signature, zeros(0)),
            policy_if(omitted, b"", check_supplied),
        ),
        policy_op(PolicyOp.NUMEQUAL, valid, total, byte(2)),
        policy_op(PolicyOp.VERIFY, 0, valid),
    ))


class RegisterPolicyTest(unittest.TestCase):
    def test_timelock_wire_modes_with_witness_amount(self):
        for mode, wire, amount, lock_time, sequence in (
            (TimelockMode.ABS_HEIGHT, "b01100", 1, 1, 0xfffffffe),
            (TimelockMode.ABS_TIME, "b01c00", 0xffffffff, 0xffffffff, 0xfffffffe),
            (TimelockMode.REL_BLOCKS, "b01200", 1, 0, 1),
            (TimelockMode.REL_TIME512, "b01d00", 1, 0, (1 << 22) | 1),
        ):
            with self.subTest(mode=mode):
                instruction = timelock(mode, 0)
                self.assertEqual(instruction, bytes.fromhex(wire))
                code = policy_arg(0) + instruction
                ctx, control = signing_context(code, None, lock_time)
                sequence_bytes = sequence.to_bytes(4, "little")
                ctx = replace(ctx, input_sequence=sequence_bytes, sha_sequences=sha256(sequence_bytes).digest())
                encoded = encode_script_num(amount)
                execute_register(code, [argument(encoded)], control, sighash_context=ctx)
                with self.assertRaises(ScriptFailure):
                    execute_register(code, [argument(encoded + b"\x00")], control, sighash_context=ctx)

    def test_standard_fips_with_absolute_lock(self):
        if not fips205_adapter.has_slh_dsa():
            self.skipTest("OpenSSL with SLH-DSA-SHA2-128s is required")
        private, public = fips205_adapter.generate_keypair()
        verifier = stack_program(public, indexed_digits=False)
        timestamp = 1_700_000_000
        height_lock = timelock(TimelockMode.ABS_HEIGHT, byte(1))
        time_lock = policy_const(0, encode_script_num(timestamp)) + timelock(TimelockMode.ABS_TIME, 0)
        # TIMELOCK costs one dispatch. Loading the four timestamp bytes costs two more units.
        for prefix, threshold, prefix_work, code_bytes, witness_bytes in (
            (height_lock, 1, 1, 202, 8225),
            (time_lock, timestamp, 3, 209, 8232),
        ):
            with self.subTest(threshold=threshold):
                code = prefix + verifier
                self.assertEqual(len(code), code_bytes)
                ctx, control = signing_context(code, None, threshold)
                items = pack_stream(fips_stream(public, bytes(fips205_adapter.SIG_BYTES)))
                minimum_witness = register_witness_for_work(FIPS_MAX_WORK + prefix_work)
                self.assertIsNone(funding_annex([*items, code, control], minimum_witness))
                for lock_time in (threshold, threshold - 1):
                    context = replace(ctx, lock_time=lock_time)
                    digest = context.digest(code, 0xffffffff)
                    signature = fips205_adapter.sign(private, digest)
                    self.assertTrue(fips205_adapter.verify(public, digest, signature))
                    items = pack_stream(fips_stream(public, signature))
                    if lock_time == threshold:
                        execute_register(code, items, control, sighash_context=context)
                        self.assertEqual(witness_size([*items, code, control]), witness_bytes)
                    else:
                        with self.assertRaisesRegex(ScriptFailure, "timelock"):
                            execute_register(code, items, control, sighash_context=context)

    def test_timelocked_wots_with_two_schnorr_cosigners(self):
        key = wots.CompactKey(wots.P2MR_PROFILE)
        secrets = [n.to_bytes(32, "big") for n in (1, 2, 3)]
        cosigners = threshold_2_of_3([bip340.pubkey_gen(secret) for secret in secrets])
        code = timelock(TimelockMode.ABS_HEIGHT, byte(1)) + wots.program(key.profile, key.commitment) + cosigners
        self.assertEqual(len(code), 246)
        ctx, control = signing_context(code, None, lock_time=1)
        digest = ctx.digest(code, 0xffffffff)
        proof = key.public_seed + key.sign_once(digest)
        signatures = [bip340.schnorr_sign(digest, secret, bytes(32)) for secret in secrets]

        def spend(pq_proof, slots):
            items = pack_stream(pq_proof + b"".join(argument(sig) for sig in slots))
            execute_register(code, items, control, sighash_context=ctx)
            return witness_size([*items, code, control])

        for present in ((0, 1), (0, 2), (1, 2)):
            with self.subTest(present=present):
                slots = [sig if i in present else b"" for i, sig in enumerate(signatures)]
                self.assertEqual(spend(proof, slots), 864)
        a, b, c = signatures
        for slots in ((b"", b"", b""), (b"", b, b""), (a, b, c),
                      (a, b, bytes(64)), (a, b, a), (a, b, b"\x00")):
            with self.subTest(slots=slots), self.assertRaises(ScriptFailure):
                spend(proof, slots)
        with self.assertRaises(ScriptFailure):
            spend(bytes([proof[0] ^ 1]) + proof[1:], (a, b, b""))

    def test_conditional_wots_or_delayed_schnorr_with_hashlock(self):
        for mode, sequence_type in ((TimelockMode.REL_BLOCKS, 0), (TimelockMode.REL_TIME512, 1 << 22)):
            with self.subTest(mode=mode):
                self.check_recovery_policy(mode, sequence_type)

    def check_recovery_policy(self, mode, sequence_type):
        key = wots.CompactKey(wots.P2MR_PROFILE)
        secret = (3).to_bytes(32, "big")
        signer = bip340.pubkey_gen(secret)
        signer_hash = new_hash("ripemd160", sha256(signer).digest()).digest()
        preimage = bytes(range(32))
        expected = sha256(preimage).digest()
        selector, value, signature, public_key, valid = range(5)
        schnorr_with_hashlock = b"".join((
            timelock(mode, byte(2)),
            emit(Op.READ, value, 32),
            emit(Op.HASH, value, 32, 1, value),
            emit(Op.VERIFY_EQUAL, value, LITERAL, 32) + expected,
            emit(Op.READ, public_key, 32),
            policy_op(PolicyOp.HASH160, value, public_key),
            emit(Op.VERIFY_EQUAL, value, LITERAL, 20) + signer_hash,
            emit(Op.READ, signature, 64),
            LOAD_SECP256K1,
            emit(Op.SIGHASH, value, 0),
            policy_op(PolicyOp.BIP340SCHNORR, valid, public_key, signature, value),
            policy_op(PolicyOp.VERIFY, 0, valid),
        ))
        immediate_wots = wots.program(key.profile, key.commitment)
        code = policy_arg(selector) + policy_if(selector, immediate_wots, schnorr_with_hashlock)
        self.assertEqual(len(code), 188)
        ctx, control = signing_context(code, None, lock_time=0)

        def with_sequence(number):
            sequence = (sequence_type | number).to_bytes(4, "little")
            return replace(ctx, input_sequence=sequence, sha_sequences=sha256(sequence).digest())

        def spend(context, payload):
            items = pack_stream(payload)
            execute_register(code, items, control, sighash_context=context)
            return witness_size([*items, code, control])

        early = with_sequence(1)
        mature = with_sequence(2)
        proof = key.public_seed + key.sign_once(early.digest(code, 0xffffffff))
        with self.assertRaisesRegex(ValueError, "retired"):
            key.sign_once(mature.digest(code, 0xffffffff))
        early_sig = bip340.schnorr_sign(early.digest(code, 0xffffffff), secret, bytes(32))
        sig = bip340.schnorr_sign(mature.digest(code, 0xffffffff), secret, bytes(32))

        # The WOTS branch reads no recovery fields and imposes no delay.
        self.assertEqual(spend(early, argument(b"\x01") + proof), 677)
        self.assertEqual(spend(mature, argument(b"") + preimage + signer + sig), 354)
        with self.assertRaisesRegex(ScriptFailure, "timelock"):
            spend(early, argument(b"") + preimage + signer + early_sig)
        with self.assertRaises(ScriptFailure):
            spend(mature, argument(b"") + bytes(32) + signer + sig)
        with self.assertRaises(ScriptFailure):
            spend(mature, argument(b"") + preimage + signer)
        with self.assertRaises(ScriptFailure):
            spend(mature, argument(b"") + preimage + signer + early_sig)
        other_secret = (4).to_bytes(32, "big")
        other_sig = bip340.schnorr_sign(mature.digest(code, 0xffffffff), other_secret, bytes(32))
        with self.assertRaises(ScriptFailure):
            spend(mature, argument(b"") + preimage + bip340.pubkey_gen(other_secret) + other_sig)
        with self.assertRaises(ScriptFailure):
            spend(early, argument(b"\x01") + proof + argument(sig))
