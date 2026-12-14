"""Signed spends combining PQ and ordinary spending conditions in one register program."""

from dataclasses import replace
from hashlib import sha256
import unittest

import compact_wots as wots
from compare_fips205 import funding_annex
from curves.fixture_signer import bip340
import fips205_adapter
from fips205_spend import make_p2mr_transaction
from register_fips205 import byte, stack_program
from policy_spends import argument, recovery_program, threshold_program
from register_deque import deque_program
from register_policy import TimelockMode
from register_stream import FIPS_MAX_WORK, witness_stream as fips_stream
from register_vm import (
    register_witness_for_work, DEQUE_LEAF_VERSION, execute_register,
    policy_arg, policy_const, timelock,
)
from script_vm import ScriptFailure, encode_script_num, witness_size
from witness_stream import pack_stream


def signing_context(code, annex, lock_time):
    tx = make_p2mr_transaction(code, annex, leaf_version=DEQUE_LEAF_VERSION)
    return replace(tx.context, lock_time=lock_time), tx.control_block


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
                code = deque_program([], policy_arg(0) + instruction)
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
            (height_lock, 1, 1, 206, 8229),
            (time_lock, timestamp, 3, 213, 8236),
        ):
            with self.subTest(threshold=threshold):
                code = deque_program([(16, 35)], prefix + verifier)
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
        code = threshold_program(key, [bip340.pubkey_gen(secret) for secret in secrets])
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
        preimage = bytes(range(32))
        code = recovery_program(key, signer, preimage, mode)
        self.assertEqual(len(code), 192)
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
        self.assertEqual(spend(early, argument(b"\x01") + proof), 681)
        self.assertEqual(spend(mature, argument(b"") + preimage + signer + sig), 358)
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
